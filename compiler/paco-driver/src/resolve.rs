//! Chooses the version of every module a project needs, for `paco get`: what
//! its `paco.mod` lists, and what the `paco.mod` of each of those lists, down
//! to the last one.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use semver::Version;

use crate::manifest::{DependencySource, LockedPackage, Manifest};

/// A module at the source `paco get` reads it from.
pub struct Fetched {
    /// `None` for a `path` source, which `paco.lock` doesn't record.
    pub commit: Option<String>,
    pub manifest: Option<Manifest>,
}

/// A version of the project's own `paco.mod` that a dependency's higher one replaces.
#[derive(Debug, PartialEq)]
pub struct Raised {
    pub path: String,
    pub from: String,
    pub to: String,
    /// The module whose `paco.mod` asks for `to`.
    pub by: String,
}

#[derive(Debug, Default, PartialEq)]
pub struct Resolution {
    /// Sorted by path.
    pub packages: Vec<LockedPackage>,
    pub raised: Vec<Raised>,
}

/// The tags that can replace one another: the same major version, or the same
/// minor one while the major is 0. A tag that isn't a version only replaces itself.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Compatible {
    Major(u64),
    Minor(u64),
    Exact(String),
}

fn version(tag: &str) -> Option<Version> {
    Version::parse(tag.strip_prefix('v').unwrap_or(tag)).ok()
}

fn compatible(tag: &str) -> Compatible {
    match version(tag) {
        Some(version) if version.major == 0 => Compatible::Minor(version.minor),
        Some(version) => Compatible::Major(version.major),
        None => Compatible::Exact(tag.to_string()),
    }
}

/// Whether a project that has `tag` also has what a request for `wanted` needs.
pub fn satisfies(tag: &str, wanted: &str) -> bool {
    compatible(tag) == compatible(wanted) && version(tag) >= version(wanted)
}

struct Selected {
    tag: String,
    /// The module that asks for it, or `None` for the project.
    by: Option<String>,
}

/// Resolves `project`, reading each module with `fetch`.
///
/// The highest version asked for wins among the compatible ones, so the same
/// `paco.mod` files give the same answer on any day. Only the project's own
/// `branch`, `rev` and `path` count, and each replaces every other request for
/// its module.
pub fn resolve(
    project: &Manifest,
    mut fetch: impl FnMut(&str, &DependencySource) -> Result<Fetched, String>,
) -> Result<Resolution, String> {
    let mut fetched: HashMap<(String, DependencySource), Fetched> = HashMap::new();
    let mut selected: HashMap<(String, Compatible), Selected> = HashMap::new();
    let mut pending: VecDeque<(String, DependencySource)> = VecDeque::new();
    for (path, source) in &project.dependencies {
        if let DependencySource::Tag(tag) = source {
            selected.insert((path.clone(), compatible(tag)), Selected { tag: tag.clone(), by: None });
        }
        pending.push_back((path.clone(), source.clone()));
    }

    while let Some((path, source)) = pending.pop_front() {
        if let DependencySource::Tag(tag) = &source
            && selected[&(path.clone(), compatible(tag))].tag != *tag
        {
            continue;
        }
        let module = fetch(&path, &source)?;
        for (dependency, wanted) in module.manifest.iter().flat_map(|manifest| &manifest.dependencies) {
            let DependencySource::Tag(tag) = wanted else { continue };
            if *dependency == project.module || replaced_by_project(project, dependency) {
                continue;
            }
            let key = (dependency.clone(), compatible(tag));
            if selected.get(&key).is_some_and(|current| satisfies(&current.tag, tag)) {
                continue;
            }
            selected.insert(key, Selected { tag: tag.clone(), by: Some(path.clone()) });
            pending.push_back((dependency.clone(), wanted.clone()));
        }
        fetched.insert((path, source), module);
    }

    reachable(project, &selected, &fetched)
}

/// Whether the project gives `path` a `branch`, a `rev` or a `path`.
fn replaced_by_project(project: &Manifest, path: &str) -> bool {
    project.dependencies.iter().any(|(own, source)| own == path && !matches!(source, DependencySource::Tag(_)))
}

/// Walks from the project through the selected versions. A version that only an
/// older version of some module asked for is never reached.
fn reachable(
    project: &Manifest,
    selected: &HashMap<(String, Compatible), Selected>,
    fetched: &HashMap<(String, DependencySource), Fetched>,
) -> Result<Resolution, String> {
    struct Request<'a> {
        path: &'a str,
        source: &'a DependencySource,
        /// The modules that lead to it, from the project's `paco.mod`.
        chain: Vec<&'a str>,
    }
    let mut found: BTreeMap<&str, LockedPackage> = BTreeMap::new();
    let mut first: HashMap<&str, (&DependencySource, Vec<&str>)> = HashMap::new();
    let mut raised = Vec::new();
    let mut read: HashSet<&str> = HashSet::new();
    let mut pending: VecDeque<Request<'_>> =
        project.dependencies.iter().map(|(path, source)| Request { path, source, chain: vec!["paco.mod"] }).collect();

    while let Some(Request { path, source, chain }) = pending.pop_front() {
        let from_project = chain.len() == 1;
        if path == project.module || (!from_project && replaced_by_project(project, path)) {
            continue;
        }
        let DependencySource::Tag(tag) = source else {
            if from_project {
                read_module(path, source, &chain, fetched, &mut read, |path, source, chain| {
                    pending.push_back(Request { path, source, chain });
                });
                if let Some(commit) = &fetched[&(path.to_string(), source.clone())].commit {
                    found.insert(path, locked(path, source, commit));
                }
                continue;
            }
            if project.dependencies.iter().any(|(own, _)| own == path) {
                continue;
            }
            let by = chain.last().expect("a chain is never empty");
            return Err(format!(
                "`{by}` asks for `{path}` by `branch`, `rev` or `path`, which only the project's own `paco.mod` may do: \
                 add `{path}` to `[dependencies]` in `paco.mod` to choose its version"
            ));
        };
        match first.get(path) {
            Some((DependencySource::Tag(other), other_chain)) if compatible(other) != compatible(tag) => {
                return Err(format!(
                    "two versions of `{path}` are needed, and a program can only have one:\n  \
                     {other} by {}\n  {tag} by {}",
                    other_chain.join(" -> "),
                    chain.join(" -> ")
                ));
            }
            Some(_) => {}
            None => {
                first.insert(path, (source, chain.clone()));
            }
        }
        let choice = &selected[&(path.to_string(), compatible(tag))];
        let source = DependencySource::Tag(choice.tag.clone());
        let Some(((_, source), module)) = fetched.get_key_value(&(path.to_string(), source)) else {
            unreachable!("every selected version was fetched")
        };
        let package = found
            .entry(path)
            .or_insert_with(|| locked(path, source, module.commit.as_deref().expect("a tag always has a commit")));
        if from_project && choice.tag != *tag {
            package.requested = Some(tag.clone());
            raised.push(Raised {
                path: path.to_string(),
                from: tag.clone(),
                to: choice.tag.clone(),
                by: choice.by.clone().expect("the project asks for one tag only"),
            });
        }
        read_module(path, source, &chain, fetched, &mut read, |path, source, chain| {
            pending.push_back(Request { path, source, chain });
        });
    }
    Ok(Resolution { packages: found.into_values().collect(), raised })
}

/// Calls `request` for each dependency of `path`, the first time it is reached.
fn read_module<'a>(
    path: &'a str,
    source: &DependencySource,
    chain: &[&'a str],
    fetched: &'a HashMap<(String, DependencySource), Fetched>,
    read: &mut HashSet<&'a str>,
    mut request: impl FnMut(&'a str, &'a DependencySource, Vec<&'a str>),
) {
    if !read.insert(path) {
        return;
    }
    let mut chain = chain.to_vec();
    chain.push(path);
    let module = &fetched[&(path.to_string(), source.clone())];
    for (dependency, wanted) in module.manifest.iter().flat_map(|manifest| &manifest.dependencies) {
        request(dependency, wanted, chain.clone());
    }
}

fn locked(path: &str, source: &DependencySource, commit: &str) -> LockedPackage {
    let mut package = LockedPackage { path: path.to_string(), commit: commit.to_string(), ..Default::default() };
    match source.clone() {
        DependencySource::Tag(tag) => package.tag = Some(tag),
        DependencySource::Branch(branch) => package.branch = Some(branch),
        DependencySource::Rev(rev) => package.rev = Some(rev),
        DependencySource::Path(_) => unreachable!("a `path` dependency has no commit"),
    }
    package
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Resolves the project `app` with `own` as its dependencies. `modules` are
    /// `(path@tag, dependencies)`, and a dependency is `path@tag` or `path@{ .. }`.
    fn resolve_app(own: &[&str], modules: &[(&str, &[&str])]) -> Result<Resolution, String> {
        let manifest = |module: &str, dependencies: &[&str]| {
            let mut text = format!("module = \"{module}\"\n[dependencies]\n");
            for dependency in dependencies {
                let (path, source) = dependency.split_once('@').unwrap();
                let source = if source.starts_with('{') { source.to_string() } else { format!("\"{source}\"") };
                text.push_str(&format!("\"{path}\" = {source}\n"));
            }
            Manifest::parse(&text).unwrap()
        };
        resolve(&manifest("app", own), |path, source| {
            let key = match source {
                DependencySource::Path(dir) => format!("{path}@{dir}"),
                _ => format!("{path}@{}", source.cache_key().unwrap()),
            };
            let (_, dependencies) = modules.iter().find(|(name, _)| *name == key).ok_or_else(|| format!("no {key}"))?;
            let commit = source.cache_key().map(|_| format!("commit of {key}"));
            Ok(Fetched { commit, manifest: Some(manifest(path, dependencies)) })
        })
    }

    fn versions(resolution: &Resolution) -> Vec<String> {
        let key = |package: &LockedPackage| package.source().cache_key().unwrap().to_string();
        resolution.packages.iter().map(|package| format!("{}@{}", package.path, key(package))).collect()
    }

    #[test]
    fn a_chain_is_followed_to_the_end() {
        let resolution =
            resolve_app(&["a@v1.0.0"], &[("a@v1.0.0", &["b@v1.0.0"]), ("b@v1.0.0", &["c@v2.0.0"]), ("c@v2.0.0", &[])])
                .unwrap();
        assert_eq!(versions(&resolution), ["a@v1.0.0", "b@v1.0.0", "c@v2.0.0"]);
        assert_eq!(resolution.packages[2].commit, "commit of c@v2.0.0");
        assert!(resolution.raised.is_empty());
    }

    #[test]
    fn the_highest_compatible_request_wins() {
        for (low, high) in
            [("v1.2.0", "v1.10.0"), ("v0.1.0-rc.1", "v0.1.0"), ("v0.1.0-rc.2", "v0.1.0-rc.10"), ("1.0.0", "1.0.1")]
        {
            for (a, b) in [(low, high), (high, low)] {
                let (a, b) = (format!("c@{a}"), format!("c@{b}"));
                let resolution = resolve_app(
                    &["a@v1.0.0", "b@v1.0.0"],
                    &[
                        ("a@v1.0.0", &[&a]),
                        ("b@v1.0.0", &[&b]),
                        (&format!("c@{low}"), &[]),
                        (&format!("c@{high}"), &[]),
                    ],
                )
                .unwrap();
                assert_eq!(versions(&resolution)[2], format!("c@{high}"));
            }
        }
    }

    #[test]
    fn incompatible_requests_name_both_versions_and_who_asks() {
        for (one, other) in [("v1.0.0", "v2.0.0"), ("v0.1.0", "v0.2.0"), ("stable", "v1.0.0"), ("one", "two")] {
            let (one, other) = (format!("c@{one}"), format!("c@{other}"));
            let error = resolve_app(
                &["a@v1.0.0", "b@v1.0.0"],
                &[
                    ("a@v1.0.0", &[&one]),
                    ("b@v1.0.0", &["d@v1.0.0"]),
                    ("d@v1.0.0", &[&other]),
                    (&one, &[]),
                    (&other, &[]),
                ],
            )
            .unwrap_err();
            assert_eq!(
                error,
                format!(
                    "two versions of `c` are needed, and a program can only have one:\n  {} by paco.mod -> a\n  {} by paco.mod -> b -> d",
                    &one[2..],
                    &other[2..]
                )
            );
        }
    }

    #[test]
    fn a_request_of_a_version_that_lost_does_not_count() {
        let resolution = resolve_app(
            &["a@v1.0.0", "b@v1.0.0", "c@v1.0.0"],
            &[
                ("a@v1.0.0", &["c@v2.0.0"]),
                ("a@v1.1.0", &[]),
                ("b@v1.0.0", &["a@v1.1.0"]),
                ("c@v1.0.0", &[]),
                ("c@v2.0.0", &[]),
            ],
        )
        .unwrap();
        assert_eq!(versions(&resolution), ["a@v1.1.0", "b@v1.0.0", "c@v1.0.0"]);
    }

    #[test]
    fn the_projects_version_is_raised_but_never_lowered() {
        let modules: &[(&str, &[&str])] =
            &[("a@v1.0.0", &["b@v1.1.0"]), ("b@v1.0.0", &[]), ("b@v1.1.0", &[]), ("b@v1.2.0", &[])];
        let resolution = resolve_app(&["a@v1.0.0", "b@v1.0.0"], modules).unwrap();
        assert_eq!(versions(&resolution), ["a@v1.0.0", "b@v1.1.0"]);
        assert_eq!(resolution.packages[1].requested.as_deref(), Some("v1.0.0"));
        let raised = Raised { path: "b".into(), from: "v1.0.0".into(), to: "v1.1.0".into(), by: "a".into() };
        assert_eq!(resolution.raised, [raised]);

        let resolution = resolve_app(&["a@v1.0.0", "b@v1.2.0"], modules).unwrap();
        assert_eq!(versions(&resolution), ["a@v1.0.0", "b@v1.2.0"]);
        assert!(resolution.raised.is_empty());
        assert_eq!(resolution.packages[1].requested, None);
    }

    #[test]
    fn a_cycle_ends() {
        let resolution =
            resolve_app(&["a@v1.0.0"], &[("a@v1.0.0", &["b@v1.0.0", "app@v1.0.0"]), ("b@v1.0.0", &["a@v1.0.0"])])
                .unwrap();
        assert_eq!(versions(&resolution), ["a@v1.0.0", "b@v1.0.0"]);
    }

    #[test]
    fn only_the_project_chooses_a_source_that_is_not_a_tag() {
        for source in ["{ branch = \"main\" }", "{ rev = \"abc\" }", "{ path = \"../b\" }"] {
            let request = format!("b@{source}");
            let modules: &[(&str, &[&str])] = &[("a@v1.0.0", &[&request]), ("b@v1.0.0", &[])];
            let error = resolve_app(&["a@v1.0.0"], modules).unwrap_err();
            assert!(error.contains("`a` asks for `b` by `branch`, `rev` or `path`"), "{error}");
            let resolution = resolve_app(&["a@v1.0.0", "b@v1.0.0"], modules).unwrap();
            assert_eq!(versions(&resolution), ["a@v1.0.0", "b@v1.0.0"]);
        }
    }

    #[test]
    fn the_projects_own_source_replaces_every_request() {
        let resolution = resolve_app(
            &["a@v1.0.0", "b@{ branch = \"main\" }", "c@{ path = \"../c\" }"],
            &[("a@v1.0.0", &["b@v1.0.0", "c@v2.0.0"]), ("b@main", &[]), ("c@../c", &["d@v1.0.0"]), ("d@v1.0.0", &[])],
        )
        .unwrap();
        assert_eq!(versions(&resolution), ["a@v1.0.0", "b@main", "d@v1.0.0"]);
    }
}
