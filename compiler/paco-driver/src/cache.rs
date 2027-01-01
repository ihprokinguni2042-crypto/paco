//! The build cache behind `paco run`: binaries keyed by every input that can
//! change them, like Go's `GOCACHE`.
//!
//! `index/<index key>` is the manifest of the last build of one entry file
//! (the files it read with their hashes, and the name of its binary); the binary
//! is `bin/<name>`. Writes go to `tmp/` first and are renamed into place.
//!
//! `index/<index key>` can also be a report: everything `paco check` said about
//! an entry file, or `paco build` when it succeeded, with the files it read.
//!
//! `objects/<key>.o` is the code of a group of functions, whichever programs
//! have it, and `objects/<key>.info` is what a build needs to know about it.

use std::ffi::OsString;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use twox_hash::xxhash3_128::Hasher;

/// When entries are touched and pruned.
#[derive(Clone, Copy, Debug)]
pub struct Policy {
    pub max_age: Duration,
    pub max_size: u64,
    pub prune_interval: Duration,
    pub touch_interval: Duration,
}

impl Default for Policy {
    fn default() -> Self {
        Self {
            max_age: Duration::from_secs(30 * 24 * 60 * 60),
            max_size: 1 << 30,
            prune_interval: Duration::from_secs(24 * 60 * 60),
            touch_interval: Duration::from_secs(60 * 60),
        }
    }
}

/// How long a new binary stays whatever the cache holds: a process that just
/// published it, or found it, is about to run it.
const IN_USE: Duration = Duration::from_secs(60);

pub struct Cache {
    root: PathBuf,
    /// A directory made for this process because the cache could not be
    /// used; removed when the cache is dropped.
    temporary: bool,
    policy: Policy,
}

/// The directory the cache lives in: `PACO_CACHE`, else
/// `$XDG_CACHE_HOME/paco`, else `$HOME/.cache/paco`.
pub fn cache_dir(env: impl Fn(&str) -> Option<OsString>) -> Option<PathBuf> {
    let set = |name: &str| env(name).filter(|value| !value.is_empty()).map(PathBuf::from);
    set("PACO_CACHE")
        .or_else(|| set("XDG_CACHE_HOME").map(|dir| dir.join("paco")))
        .or_else(|| set("HOME").map(|dir| dir.join(".cache").join("paco")))
}

fn unique(prefix: &str) -> String {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let nanos = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).map_or(0, |elapsed| elapsed.as_nanos());
    let count = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    format!("{prefix}-{}-{nanos}-{count}", std::process::id())
}

fn hex(value: u128) -> String {
    format!("{value:032x}")
}

/// The files next to the entry file that decide which sources a build reads.
const PROJECT_FILES: [&str; 2] = ["paco.mod", "paco.lock"];

/// A file a build read, or a directory whose listing it read.
#[derive(Clone, Debug)]
pub struct Input {
    pub path: PathBuf,
    pub directory: bool,
    pub hash: u128,
}

impl Input {
    pub fn file(path: PathBuf, contents: &[u8]) -> Self {
        Self { path, directory: false, hash: Hasher::oneshot(contents) }
    }

    /// The file at `path`, which may not be there.
    pub fn optional_file(path: PathBuf) -> Self {
        let hash = fs::read(&path).map_or(ABSENT, |contents| Hasher::oneshot(&contents));
        Self { path, directory: false, hash }
    }

    /// The names of the `.paco` and project files directly in `path`.
    pub fn directory(path: PathBuf) -> Self {
        let hash = listing_hash(&path).unwrap_or(0);
        Self { path, directory: true, hash }
    }

    fn current_hash(&self) -> Option<u128> {
        if self.directory {
            listing_hash(&self.path)
        } else {
            match fs::read(&self.path) {
                Ok(bytes) => Some(Hasher::oneshot(&bytes)),
                Err(error) => (error.kind() == std::io::ErrorKind::NotFound).then_some(ABSENT),
            }
        }
    }
}

/// The hash of a file that isn't there.
const ABSENT: u128 = 0;

/// The project files of a source in `dir`: each place where one was looked
/// for, up to the directory that has a `paco.mod`.
pub fn project_inputs(dir: &Path) -> Vec<Input> {
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    let dir = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
    let mut inputs = Vec::new();
    for dir in dir.ancestors() {
        let [manifest, lock] = PROJECT_FILES.map(|name| Input::optional_file(dir.join(name)));
        let is_root = manifest.hash != ABSENT;
        inputs.push(manifest);
        if is_root {
            inputs.push(lock);
            break;
        }
    }
    inputs
}

fn listing_hash(path: &Path) -> Option<u128> {
    let mut names: Vec<String> = fs::read_dir(path)
        .ok()?
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .filter(|name| name.ends_with(".paco") || PROJECT_FILES.contains(&name.as_str()))
        .collect();
    names.sort();
    Some(Hasher::oneshot(names.join("\n").as_bytes()))
}

fn encode(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn decode(text: &str) -> Option<Vec<u8>> {
    (0..text.len()).step_by(2).map(|index| u8::from_str_radix(text.get(index..index + 2)?, 16).ok()).collect()
}

/// The inputs a cached build depends on besides the files it read.
#[derive(Clone)]
pub struct Key {
    pub compiler: String,
    pub settings: Vec<String>,
}

impl Key {
    fn index(&self, entry: &Path) -> String {
        let mut hasher = Hasher::new();
        let canonical = fs::canonicalize(entry).unwrap_or_else(|_| entry.to_path_buf());
        for part in [self.compiler.as_str(), &canonical.to_string_lossy(), &entry.to_string_lossy()]
            .into_iter()
            .chain(self.settings.iter().map(String::as_str))
        {
            hasher.write(part.as_bytes());
            hasher.write(&[0]);
        }
        hex(hasher.finish_128())
    }
}

/// A binary in the cache and what its build printed at compile time.
pub struct Entry {
    pub binary: PathBuf,
    pub stdout: String,
    pub stderr: String,
}

/// The code of a group of functions.
pub struct Object {
    pub path: PathBuf,
    pub bytes: Vec<u8>,
    pub info: Vec<u8>,
}

fn object_hash(bytes: &[u8], info: &[u8]) -> u128 {
    let mut hasher = Hasher::new();
    hasher.write(&(bytes.len() as u64).to_le_bytes());
    hasher.write(bytes);
    hasher.write(info);
    hasher.finish_128()
}

/// What a command said, to say it again while its inputs are the same.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Report {
    /// Whether the command succeeded.
    pub ok: bool,
    pub stdout: String,
    /// The warnings and compile-time output, or the errors of one that failed.
    pub stderr: String,
    /// The lines of `--json`, with their count of errors and warnings.
    pub lines: Vec<String>,
    pub errors: usize,
    pub warnings: usize,
}

impl Report {
    fn render(&self) -> String {
        let Self { ok, stdout, stderr, lines, errors, warnings } = self;
        serde_json::json!([ok, stdout, stderr, lines, errors, warnings]).to_string()
    }

    fn parse(text: &str) -> Option<Self> {
        let value: serde_json::Value = serde_json::from_str(text).ok()?;
        let [ok, stdout, stderr, lines, errors, warnings] = value.as_array()?.as_slice() else { return None };
        let text = |value: &serde_json::Value| value.as_str().map(str::to_string);
        let count = |value: &serde_json::Value| usize::try_from(value.as_u64()?).ok();
        Some(Self {
            ok: ok.as_bool()?,
            stdout: text(stdout)?,
            stderr: text(stderr)?,
            lines: lines.as_array()?.iter().map(text).collect::<Option<_>>()?,
            errors: count(errors)?,
            warnings: count(warnings)?,
        })
    }
}

/// The first line of a report, which is no [`Manifest`].
const REPORT: &str = "paco-report 1";

fn render_inputs(inputs: &[Input]) -> String {
    let render = |input: &Input| {
        let kind = if input.directory { "dir" } else { "file" };
        format!("{kind} {} {}\n", hex(input.hash), input.path.display())
    };
    inputs.iter().map(render).collect()
}

fn parse_input(line: &str) -> Option<Input> {
    let (kind, rest) = line.split_once(' ')?;
    let (hash, path) = rest.split_once(' ')?;
    let directory = match kind {
        "dir" => true,
        "file" => false,
        _ => return None,
    };
    Some(Input { path: PathBuf::from(path), directory, hash: u128::from_str_radix(hash, 16).ok()? })
}

struct Manifest {
    output: String,
    inputs: Vec<Input>,
    stdout: String,
    stderr: String,
}

impl Manifest {
    fn render(&self) -> String {
        let mut text = format!("paco-cache 1\noutput {}\n", self.output);
        text.push_str(&render_inputs(&self.inputs));
        text.push_str(&format!(
            "stdout {}\nstderr {}\n",
            encode(self.stdout.as_bytes()),
            encode(self.stderr.as_bytes())
        ));
        text
    }

    fn parse(text: &str) -> Option<Self> {
        let mut lines = text.lines();
        (lines.next()? == "paco-cache 1").then_some(())?;
        let output = lines.next()?.strip_prefix("output ")?.to_string();
        let mut manifest = Manifest { output, inputs: Vec::new(), stdout: String::new(), stderr: String::new() };
        for line in lines {
            let (kind, rest) = line.split_once(' ').unwrap_or((line, ""));
            match kind {
                "file" | "dir" => manifest.inputs.push(parse_input(line)?),
                "stdout" => manifest.stdout = String::from_utf8(decode(rest)?).ok()?,
                "stderr" => manifest.stderr = String::from_utf8(decode(rest)?).ok()?,
                _ => return None,
            }
        }
        Some(manifest)
    }
}

fn failure(step: &str, path: &Path, error: std::io::Error) -> String {
    format!("failed to write the build cache ({step} `{}`): {error}", path.display())
}

/// A program in its place in the cache that no manifest names yet. Its
/// manifest is written once the program is on the disk: what a power failure
/// cuts is never found.
pub struct Unlisted {
    binary: PathBuf,
    manifest: String,
    staged: PathBuf,
    index: PathBuf,
}

impl Unlisted {
    /// The files to put on the disk, in order, before the manifest gets its name.
    fn stage(&self) -> std::io::Result<Vec<fs::File>> {
        let mut files = Vec::new();
        // Opening a just-linked executable can be denied for a long time on
        // Windows.
        if !cfg!(windows) {
            files.push(fs::File::open(&self.binary)?);
        }
        let mut manifest = Cache::retrying(|| fs::File::create(&self.staged))?;
        manifest.write_all(self.manifest.as_bytes())?;
        files.push(manifest);
        Ok(files)
    }

    pub fn list(&self) -> Result<(), String> {
        self.stage()
            .and_then(|files| files.iter().try_for_each(fs::File::sync_all))
            .map_err(|error| failure("write", &self.staged, error))?;
        Cache::rename_retrying(&self.staged, &self.index).map_err(|error| failure("rename", &self.index, error))
    }

    /// Like [`Self::list`], in a process that nobody waits for: this one can
    /// become the program, which doesn't get a child or an open pipe from it.
    #[cfg(unix)]
    pub fn list_apart(&self) -> std::io::Result<()> {
        use std::ffi::CString;
        use std::os::fd::AsRawFd;
        use std::os::unix::ffi::OsStrExt;

        let files = self.stage()?;
        let staged = CString::new(self.staged.as_os_str().as_bytes())?;
        let index = CString::new(self.index.as_os_str().as_bytes())?;
        let null = fs::File::options().read(true).write(true).open("/dev/null")?;
        // SAFETY: a new process has only the thread that called `fork`, and
        // another one may have held a lock. So it makes only system calls, with
        // what was made before, and ends without going back to the caller.
        unsafe {
            let first = libc::fork();
            if first == -1 {
                return Err(std::io::Error::last_os_error());
            }
            if first > 0 {
                while libc::waitpid(first, std::ptr::null_mut(), 0) == -1
                    && std::io::Error::last_os_error().kind() == std::io::ErrorKind::Interrupted
                {}
                return Ok(());
            }
            // Out of the reach of Ctrl-C, and no child of the program.
            if libc::setsid() == -1 || libc::fork() != 0 {
                libc::_exit(0);
            }
            for standard in 0..3 {
                libc::dup2(null.as_raw_fd(), standard);
            }
            if files.iter().any(|file| file.sync_all().is_err()) || libc::rename(staged.as_ptr(), index.as_ptr()) != 0 {
                libc::unlink(staged.as_ptr());
            }
            libc::_exit(0);
        }
    }
}

impl Cache {
    /// The cache at `root`, or, when it cannot be created, a temporary
    /// directory for this build with a warning on stderr.
    pub fn open(root: Option<PathBuf>, policy: Policy) -> Self {
        let created = root.as_ref().map(|root| (root, fs::create_dir_all(root.join("tmp"))));
        if let Some((root, Ok(()))) = created {
            return Self { root: root.clone(), temporary: false, policy };
        }
        let temporary = std::env::temp_dir().join(unique("paco-build"));
        let _ = fs::create_dir_all(temporary.join("tmp"));
        match created {
            Some((root, Err(error))) => eprintln!(
                "warning: cannot use the build cache at {}: {error}; building in {}",
                root.display(),
                temporary.display()
            ),
            _ => eprintln!("warning: no build cache directory (set PACO_CACHE); building in {}", temporary.display()),
        }
        Self { root: temporary, temporary: true, policy }
    }

    /// The cache at `root`, or `None` when it cannot be used, for a build that
    /// only goes faster with one.
    pub fn open_existing(root: Option<PathBuf>, policy: Policy) -> Option<Self> {
        let root = root?;
        fs::create_dir_all(root.join("tmp")).and_then(|()| fs::create_dir_all(root.join("objects"))).ok()?;
        Some(Self { root, temporary: false, policy })
    }

    fn object_paths(&self, key: u128) -> (PathBuf, PathBuf) {
        let path = self.root.join("objects").join(hex(key));
        (path.with_extension("o"), path.with_extension("info"))
    }

    /// The object stored under `key`, with its path and its information. One
    /// that is damaged or not all there is no object.
    pub fn object(&self, key: u128) -> Option<Object> {
        let (path, info_path) = self.object_paths(key);
        let info = fs::read(&info_path).ok()?;
        let (hash, info) = info.split_first_chunk::<16>()?;
        let bytes = fs::read(&path).ok()?;
        if u128::from_le_bytes(*hash) != object_hash(&bytes, info) {
            return None;
        }
        self.touch(&path);
        Some(Object { path, bytes, info: info.to_vec() })
    }

    /// Stores an object under `key` and returns its path.
    pub fn store_object(&self, key: u128, bytes: &[u8], info: &[u8]) -> std::io::Result<PathBuf> {
        let (path, info_path) = self.object_paths(key);
        let hash = object_hash(bytes, info).to_le_bytes();
        for (path, contents) in [(&path, bytes), (&info_path, &[&hash, info].concat())] {
            let staged = self.root.join("tmp").join(unique("object"));
            Self::retrying(|| fs::write(&staged, contents))?;
            Self::rename_retrying(&staged, path)?;
        }
        Ok(path)
    }

    /// What the command of `key` said about `entry`, when every file it read,
    /// and every file it wrote, is as it left it.
    pub fn report(&self, entry: &Path, key: &Key) -> Option<Report> {
        let path = self.manifest_path(&key.index(entry));
        let text = fs::read_to_string(&path).ok()?;
        let (inputs, report) = text.strip_prefix(REPORT)?.strip_prefix('\n')?.rsplit_once('\n')?;
        for line in inputs.lines() {
            let input = parse_input(line)?;
            if input.current_hash() != Some(input.hash) {
                return None;
            }
        }
        let report = Report::parse(report)?;
        self.touch(&path);
        Some(report)
    }

    /// Where the hashes of the bodies of `entry` are (`bodies.rs`).
    pub fn bodies_path(&self, entry: &Path, key: &Key) -> PathBuf {
        self.manifest_path(&key.index(entry))
    }

    pub fn store_bodies(&self, path: &Path, contents: &[u8]) -> std::io::Result<()> {
        fs::create_dir_all(self.root.join("index"))?;
        let staged = self.root.join("tmp").join(unique("bodies"));
        Self::retrying(|| fs::write(&staged, contents))?;
        Self::rename_retrying(&staged, path)
    }

    pub fn store_report(&self, entry: &Path, key: &Key, inputs: &[Input], report: &Report) -> std::io::Result<()> {
        let text = format!("{REPORT}\n{}{}", render_inputs(inputs), report.render());
        fs::create_dir_all(self.root.join("index"))?;
        let staged = self.root.join("tmp").join(unique("report"));
        Self::retrying(|| fs::write(&staged, &text))?;
        Self::rename_retrying(&staged, &self.manifest_path(&key.index(entry)))
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn is_temporary(&self) -> bool {
        self.temporary
    }

    fn binary(&self, output: &str) -> PathBuf {
        self.root.join("bin").join(format!("{output}{}", std::env::consts::EXE_SUFFIX))
    }

    fn manifest_path(&self, index: &str) -> PathBuf {
        self.root.join("index").join(index)
    }

    /// The cached binary for `entry`, when every file its last build read
    /// is unchanged.
    pub fn lookup(&self, entry: &Path, key: &Key) -> Option<Entry> {
        let path = self.manifest_path(&key.index(entry));
        let manifest = Manifest::parse(&fs::read_to_string(&path).ok()?)?;
        if manifest.inputs.iter().any(|input| input.current_hash() != Some(input.hash)) {
            return None;
        }
        let binary = self.binary(&manifest.output);
        if !binary.is_file() {
            return None;
        }
        self.touch(&path);
        Some(Entry { binary, stdout: manifest.stdout, stderr: manifest.stderr })
    }

    fn touch(&self, path: &Path) {
        let stale = fs::metadata(path)
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| modified.elapsed().ok())
            .is_none_or(|age| age >= self.policy.touch_interval.min(IN_USE / 2));
        if stale && let Ok(file) = fs::File::options().append(true).open(path) {
            let _ = file.set_modified(SystemTime::now());
        }
    }

    /// A fresh directory under `tmp/` to build in.
    pub fn scratch(&self) -> Result<PathBuf, String> {
        let dir = self.root.join("tmp").join(unique("build"));
        fs::create_dir_all(&dir).map_err(|error| format!("failed to create `{}`: {error}", dir.display()))?;
        Ok(dir)
    }

    /// Retries a filesystem operation briefly on Windows, where a
    /// just-created file can be transiently locked by antivirus scanning or
    /// another handle and an operation reports access-denied/sharing-
    /// violation instead of waiting for the lock to clear.
    fn retrying<T>(mut op: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
        let attempts = if cfg!(windows) { 30 } else { 1 };
        let mut error = None;
        let mut delay = Duration::from_millis(10);
        for attempt in 0..attempts {
            match op() {
                Ok(value) => return Ok(value),
                Err(err)
                    if matches!(
                        err.kind(),
                        std::io::ErrorKind::PermissionDenied | std::io::ErrorKind::AlreadyExists
                    ) =>
                {
                    error = Some(err)
                }
                Err(err) => return Err(err),
            }
            if attempt + 1 < attempts {
                std::thread::sleep(delay);
                delay = (delay * 2).min(Duration::from_millis(500));
            }
        }
        Err(error.expect("looped at least once"))
    }

    fn rename_retrying(from: &Path, to: &Path) -> std::io::Result<()> {
        Self::retrying(|| fs::rename(from, to))
    }

    /// Moves the freshly built `binary` into the cache for `entry`. No other
    /// command finds it there until [`Unlisted::list`] or
    /// [`Unlisted::list_apart`] writes the manifest, with the `inputs` it was
    /// built from.
    pub fn place(
        &self,
        entry: &Path,
        key: &Key,
        binary: &Path,
        inputs: Vec<Input>,
        stdout: &str,
        stderr: &str,
    ) -> Result<(Entry, Unlisted), String> {
        for dir in ["bin", "index"] {
            let dir = self.root.join(dir);
            Self::retrying(|| fs::create_dir_all(&dir)).map_err(|error| failure("create_dir_all", &dir, error))?;
        }
        // A name of its own, so no manifest gets to name this program but the
        // one that waits for it to be on the disk.
        let output = unique("program");
        let cached = self.binary(&output);
        Self::rename_retrying(binary, &cached).map_err(|error| failure("rename", &cached, error))?;
        if debug_file(binary).is_file() {
            Self::rename_retrying(&debug_file(binary), &debug_file(&cached))
                .map_err(|error| failure("rename", &debug_file(&cached), error))?;
        }
        // The manifest of the build before, which something made out of date, would
        // keep its program when this prunes.
        let index = self.manifest_path(&key.index(entry));
        let _ = fs::remove_file(&index);
        self.count_stored(&cached);
        self.prune_if_due();
        let manifest = Manifest { output, inputs, stdout: stdout.to_string(), stderr: stderr.to_string() };
        let unlisted = Unlisted {
            binary: cached.clone(),
            manifest: manifest.render(),
            staged: self.root.join("tmp").join(unique("manifest")),
            index,
        };
        Ok((Entry { binary: cached, stdout: stdout.to_string(), stderr: stderr.to_string() }, unlisted))
    }

    /// The file whose length says how many KiB of binaries were published
    /// since the last prune: appending to it needs no lock, and reading it
    /// costs a build one `stat`.
    fn stored(&self) -> PathBuf {
        self.root.join("stored")
    }

    fn count_stored(&self, binary: &Path) {
        let size = |path: &Path| fs::metadata(path).map_or(0, |metadata| metadata.len());
        let kib = (size(binary) + size(&debug_file(binary))).div_ceil(1024);
        // Without the count, the cache is still pruned once per interval.
        let _ = fs::File::options()
            .create(true)
            .append(true)
            .open(self.stored())
            .and_then(|mut file| file.write_all(&vec![0; kib as usize]));
    }

    /// Prunes once per interval, and sooner when the binaries published since
    /// the last time take a quarter of what the cache may hold.
    pub fn prune_if_due(&self) {
        let marker = self.root.join("last-prune");
        let stored = fs::metadata(self.stored()).map_or(0, |metadata| metadata.len() * 1024);
        let due = fs::metadata(&marker)
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| modified.elapsed().ok())
            .is_none_or(|age| age >= self.policy.prune_interval);
        if due || stored >= self.policy.max_size / 4 {
            let _ = fs::write(&marker, b"");
            let _ = fs::remove_file(self.stored());
            self.prune();
        }
    }

    /// Removes entries unused for longer than the age limit, then the least
    /// recently used until the cache fits its size limit.
    pub fn prune(&self) {
        let entries =
            |dir: &str| fs::read_dir(self.root.join(dir)).into_iter().flatten().flatten().map(|entry| entry.path());
        let size = |path: &Path| fs::metadata(path).map_or(0, |metadata| metadata.len());
        let age = |path: &Path| {
            fs::metadata(path).and_then(|metadata| metadata.modified()).ok().and_then(|time| time.elapsed().ok())
        };
        let mut manifests: Vec<(Duration, PathBuf, String)> = entries("index")
            .filter_map(|path| {
                let output = Manifest::parse(&fs::read_to_string(&path).ok()?)?.output;
                Some((age(&path).unwrap_or_default(), path, output))
            })
            .collect();
        manifests.sort_by_key(|entry| std::cmp::Reverse(entry.0));
        let mut references: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
        for (_, _, output) in &manifests {
            *references.entry(output.clone()).or_default() += 1;
        }
        for binary in entries("bin") {
            let name = binary.file_name().map(|name| name.to_string_lossy().into_owned()).unwrap_or_default();
            let name = name.strip_suffix(".dwarf").unwrap_or(&name);
            let name = name.strip_suffix(std::env::consts::EXE_SUFFIX).unwrap_or(name);
            if !references.contains_key(name) && age(&binary).is_some_and(|age| age >= IN_USE) {
                let _ = fs::remove_file(&binary);
            }
        }
        let binaries: std::collections::HashSet<&PathBuf> = manifests.iter().map(|(_, path, _)| path).collect();
        let mut reports: Vec<(Duration, PathBuf)> = entries("index")
            .filter(|path| !binaries.contains(path))
            .map(|path| (age(&path).unwrap_or_default(), path))
            .collect();
        reports.sort_by_key(|entry| std::cmp::Reverse(entry.0));
        let mut total: u64 =
            entries("index").chain(entries("bin")).chain(entries("objects")).map(|path| size(&path)).sum();
        self.prune_objects(&mut total);
        for (age, report) in reports {
            if age > self.policy.max_age || total > self.policy.max_size {
                total = total.saturating_sub(size(&report));
                let _ = fs::remove_file(&report);
            }
        }
        for (age, manifest, output) in manifests {
            if age <= self.policy.max_age && total <= self.policy.max_size || age < IN_USE {
                continue;
            }
            total = total.saturating_sub(size(&manifest));
            let _ = fs::remove_file(&manifest);
            let count = references.get_mut(&output).expect("counted above");
            *count -= 1;
            if *count == 0 {
                let binary = self.binary(&output);
                total = total.saturating_sub(size(&binary) + size(&debug_file(&binary)));
                let _ = fs::remove_file(&binary);
                let _ = fs::remove_file(debug_file(&binary));
            }
        }
    }

    /// Removes the objects that `prune` would, and takes them from `total`.
    /// One used a moment ago stays, since a build may be about to link it.
    fn prune_objects(&self, total: &mut u64) {
        let mut objects: Vec<(Duration, PathBuf, u64)> = fs::read_dir(self.root.join("objects"))
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|entry| {
                let metadata = entry.metadata().ok()?;
                let age = metadata.modified().ok()?.elapsed().unwrap_or_default();
                Some((age, entry.path(), metadata.len()))
            })
            .collect();
        objects.sort_by_key(|entry| std::cmp::Reverse(entry.0));
        // An object's use is only marked once per interval.
        let in_use = self.policy.touch_interval * 2;
        for (age, path, size) in objects {
            if age < in_use || (age <= self.policy.max_age && *total <= self.policy.max_size) {
                continue;
            }
            // Its other half stays until it is as old, and is a miss without it.
            if fs::remove_file(&path).is_ok() {
                *total = total.saturating_sub(size);
            }
        }
    }

    /// Removes everything in the cache.
    pub fn clear(&self) -> Result<(), String> {
        for entry in
            fs::read_dir(&self.root).map_err(|error| format!("failed to read `{}`: {error}", self.root.display()))?
        {
            let path = entry.map_err(|error| error.to_string())?.path();
            let removed =
                Self::retrying(|| if path.is_dir() { fs::remove_dir_all(&path) } else { fs::remove_file(&path) });
            removed.map_err(|error| format!("failed to remove `{}`: {error}", path.display()))?;
        }
        Ok(())
    }
}

impl Drop for Cache {
    fn drop(&mut self) {
        if self.temporary {
            let _ = fs::remove_dir_all(&self.root);
        }
    }
}

/// The line tables macOS links collect beside `binary` for panic traces.
pub fn debug_file(binary: &Path) -> PathBuf {
    PathBuf::from(format!("{}.dwarf", binary.display()))
}
