mod exact;
mod lean;

use exact::{ensure, events, fraction, max_event, Fallible};
use serde_json::Value;
use std::{fs, io::Write, path::PathBuf};

fn main() -> Fallible<()> {
    let args: Vec<PathBuf> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    let [input, output] = args.as_slice() else {
        return Err("usage: overlap-witness CERTIFICATE.json NEW-DATA.lean".into());
    };
    let j: Value = serde_json::from_slice(&fs::read(input)?)?;
    let d = j["denominator"].as_u64().ok_or("invalid denominator")?;
    let q: Vec<u64> = serde_json::from_value(j["values"].clone())?;
    let n = q.len();
    ensure(
        j["N"].as_u64() == Some(n as u64) && n == 18816 && d == 1 << 24,
        || {
            format!(
                "{}: expected 18816 cells at D=2^24, got N={}, {} heights, D={d}",
                input.display(),
                j["N"],
                n
            )
        },
    )?;
    let t = events(&q, d)?;
    let (idx, peak) = max_event(&t);
    let (a, b) = fraction(peak, n, d);
    ensure(
        j["exact_upper_bound"]["numerator"] == a.to_string()
            && j["exact_upper_bound"]["denominator"] == b.to_string(),
        || {
            format!(
                "{}: direct integer bound {a}/{b} differs from {}",
                input.display(),
                j["exact_upper_bound"]
            )
        },
    )?;
    let ties = t.iter().filter(|&&v| v == peak).count();
    let lag = idx as isize + 1 - n as isize;
    let src = lean::source(&q, d, &t)?;
    fs::File::create_new(output)?.write_all(src.as_bytes())?;
    println!("{} signed lags checked directly; maximum {peak}, index {idx}, lag {lag}, ties {ties}\nU = {a}/{b}; Lean data {} bytes", t.len(), src.len());
    Ok(())
}
