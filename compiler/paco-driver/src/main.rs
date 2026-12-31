use clap::Parser;
use paco_driver::{Cli, Commands, RUN_HAS_NO_JSON, deny_warnings, exec_program, run, run_json, usage_error};

/// The compiler makes many small values, and this is much faster at it than the
/// allocator of the C library.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    // A panic here is a compiler bug, never the user's program (that runs as its own process).
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if paco_driver::expects_panics() {
            return;
        }
        default_hook(info);
        eprintln!(
            "error: internal compiler error in paco {}: this is a bug in the compiler, not in your program\n\
             note: please report it with the input that triggered it: https://github.com/pacolang/paco/issues/new",
            env!("CARGO_PKG_VERSION")
        );
    }));

    let cli = Cli::try_parse().unwrap_or_else(|error| {
        if error.use_stderr() && asks_for_json() {
            print!("{}", usage_error(error.render().to_string().trim_start_matches("error: ")));
            std::process::exit(2);
        }
        error.exit()
    });
    if let Commands::Run { file, args, .. } = &cli.command {
        if cli.json {
            eprintln!("{RUN_HAS_NO_JSON}");
            std::process::exit(2);
        }
        let file = file.clone().unwrap_or_else(|| "main.paco".into());
        deny_warnings(cli.command.denies_warnings());
        std::process::exit(exec_program(&file, args));
    }
    if cli.json || cli.command.is_for_tools() {
        let (output, status) = run_json(cli);
        print!("{}", output.stdout);
        eprint!("{}", output.stderr);
        std::process::exit(status);
    }

    match run(cli) {
        Ok(output) => {
            print!("{}", output.stdout);
            eprint!("{}", output.stderr);
        }
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
    }
}

/// Whether arguments that don't parse asked for `--json`. `paco run` never
/// prints it: its stdout is the program's.
fn asks_for_json() -> bool {
    let args: Vec<_> = std::env::args().skip(1).take_while(|arg| arg != "--").collect();
    match args.iter().find(|arg| !arg.starts_with('-')).map(String::as_str) {
        Some("query" | "rename") => true,
        Some("run") => false,
        _ => args.iter().any(|arg| arg == "--json"),
    }
}
