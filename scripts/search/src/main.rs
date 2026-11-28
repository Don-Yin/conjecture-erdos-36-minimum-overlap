mod exact;
mod lean;
mod refine;
mod search;

use std::path::{Path, PathBuf};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let out = PathBuf::from(args.next().ok_or("usage: overlap-witness OUTPUT-DIR")?);
    if args.next().is_some() {
        return Err("usage: overlap-witness OUTPUT-DIR".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    search::run(&root, &out)
}
