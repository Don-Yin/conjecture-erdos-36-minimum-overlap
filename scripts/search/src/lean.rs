//! Encode only heights and the claimed endpoint. Lean reconstructs the signed-lag table.
use crate::exact::{fraction, max_event, Fallible};
use num_bigint::BigUint;
use std::fmt::Write;

fn nest(names: &[String]) -> String {
    match names {
        [x] => x.clone(),
        _ => {
            let (a, b) = names.split_at(names.len() / 2);
            format!("(node {} {})", nest(a), nest(b))
        }
    }
}

pub fn source(q: &[u64], d: u64, t: &[u128]) -> Fallible<String> {
    let mut s = String::from("-- Height-only certificate; all signed-lag scores are reconstructed by Lean.\nimport Overlap.Unpack\nnamespace Overlap\nopen Tree\n");
    let bits = d.ilog2() + 1;
    let mut blocks = Vec::new();
    for (idx, chunk) in q.chunks(128).enumerate() {
        let n = chunk.len();
        let name = format!("h{idx}");
        let fuel = n.next_power_of_two().ilog2();
        if n.is_power_of_two() && chunk.iter().all(|&v| v == chunk[0]) {
            writeln!(s, "def {name} := fill {} {fuel}", chunk[0])?;
        } else {
            let val = chunk
                .iter()
                .rev()
                .fold(BigUint::from(0u64), |a, &v| (a << bits) + v);
            writeln!(s, "def {name} := unpack {bits} {fuel} {n} 0x{val:x}")?;
        }
        blocks.push(name);
    }
    let (index, peak) = max_event(t);
    let (num, den) = fraction(peak, q.len(), d);
    let n = q.len();
    let event_bits = (n as u128 * n as u128 * u128::from(d).pow(2)).ilog2() + 1;
    let fuel = t.len().next_power_of_two().ilog2();
    writeln!(s, "def heights : Tree := {}", nest(&blocks))?;
    writeln!(s, "abbrev N : Nat := {n}\nabbrev D : Nat := {d}\nabbrev B : Nat := 2^{event_bits}\ndef events := unpack {event_bits} {fuel} (2*N-1) (heights.pack B * heights.other B D)\nabbrev peak : Nat := {peak}\nabbrev peakIndex : Nat := {index}\nabbrev peakLag : Int := {}\nabbrev upperNum : Nat := {num}\nabbrev upperDen : Nat := {den}\nend Overlap", index as isize + 1 - n as isize)?;
    Ok(s)
}
