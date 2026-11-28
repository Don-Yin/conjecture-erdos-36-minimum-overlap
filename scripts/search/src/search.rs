use crate::{
    exact::{self, ensure, fraction, max_event, Fallible},
    lean, refine,
};
use serde_json::{json, Value};
use std::{fs, path::Path};

pub fn run(root: &Path, dir: &Path) -> Fallible<()> {
    let baseline = root.join("data/pr429.json");
    let input: Value = serde_json::from_slice(&fs::read(&baseline)?)?;
    let n = input["N"].as_u64().ok_or("invalid N")? as usize;
    let d = input["denominator"].as_u64().ok_or("invalid D")?;
    let mut q: Vec<_> = input["values"]
        .as_array()
        .ok_or("invalid values")?
        .iter()
        .map(|v| v.as_u64().ok_or("non-integer or negative q"))
        .collect::<Result<_, _>>()?;
    ensure(
        q.len() == n && n == 37632 && d == 1_000_000_000_000_000,
        || {
            format!(
                "unexpected input {}: n={}, length={}, d={d}",
                baseline.display(),
                n,
                q.len()
            )
        },
    )?;
    let mut t = exact::events(&q, d)?;
    let (k0, base) = max_event(&t);
    let f0 = fraction(base, n, d);
    ensure(
        f0 == (
            477745309083403621075297261602751,
            1254400000000000000000000000000000,
        ),
        || format!("PR #429 mismatch: {f0:?}"),
    )?;
    eprintln!(
        "baseline n={n}, d={d}, signed lag={}, peak={base}, fraction={}/{}",
        k0 as isize - (n - 1) as isize,
        f0.0,
        f0.1
    );
    // Replay the *existing* 54-site refinement without trusting its printed bound.
    let pair: Value = serde_json::from_slice(&fs::read(root.join("data/pair-round.json"))?)?;
    for change in pair["changed_entries"]
        .as_array()
        .ok_or("missing pair-round changes")?
    {
        let i = change[0].as_u64().ok_or("bad pair-round index")? as usize;
        let before = change[1].as_u64().ok_or("bad original height")?;
        ensure(q.get(i) == Some(&before), || {
            format!("pair-round input mismatch at {i}")
        })?;
        q[i] = change[2].as_u64().ok_or("bad pair-round height")?;
    }
    t = exact::events(&q, d)?;
    let sorted = refine::ranked(&t);
    let prev = t[sorted[0]];
    ensure(
        prev == 7166179636251042918566114842251932 && sorted[0] == n - 1 + 6482,
        || format!("pair-round peak mismatch: {prev}"),
    )?;
    let first20: Vec<_> = sorted[..20].iter().map(|&k| (k, t[k])).collect();
    let original = q.clone();
    let steps = refine::improve(&mut q, d, &mut t, 24)?;
    let verified = exact::events(&q, d)?;
    ensure(verified == t, || {
        "incremental and from-scratch integer events differ".to_owned()
    })?;
    let (idx, peak) = max_event(&verified);
    ensure(peak < prev, || {
        format!("not a strict improvement: {peak} >= {prev}")
    })?;
    let starting_lags: Vec<_> = first20
        .iter()
        .map(|&(k, v)| {
            json!({
                "lag":k as isize-(n-1) as isize, "gap":(prev-v).to_string(),
                "decrease":(v as i128 - t[k] as i128).to_string()
            })
        })
        .collect();
    let (a, b) = fraction(peak, n, d);
    fs::create_dir_all(dir)?;
    let changes: Vec<_> = original
        .iter()
        .zip(&q)
        .enumerate()
        .filter(|(_, (&x, &y))| x != y)
        .map(|(i, (&x, &y))| json!([i, x, y]))
        .collect();
    let cert = json!({
        "problem": "Erdos #36: minimum overlap constant",
        "date": "2026-11-27",
        "parent": "J. P. Samar (jsamar), PR #429, refining Will Kirschenman's PR #419",
        "parent_data": "https://github.com/jsamar/erdos-min-overlap-record/tree/3d74740267b1895147cc0fd054e4654cc54977eb/c1b_37632",
        "method": "From the verified pair-round witness: joint trust-region minimax LP, mass-balanced integer rounding and exact all-shift scoring",
        "N": n, "denominator": d, "values": q,
        "exact_upper_bound": {"numerator":a.to_string(), "denominator":b.to_string()}
    });
    fs::write(dir.join("refined.json"), serde_json::to_vec(&cert)?)?;
    let summary = json!({
        "n":n, "denominator":d, "baseline_lag":k0 as isize-(n-1) as isize,
        "baseline_peak":base.to_string(), "baseline_fraction":[f0.0.to_string(),f0.1.to_string()],
        "peak":peak.to_string(), "fraction":[a.to_string(),b.to_string()],
        "lag":idx as isize-(n-1) as isize, "argmax_count":verified.iter().filter(|&&v|v==peak).count(),
        "pair_round_peak":prev.to_string(), "pair_round_fraction":pair["fraction"],
        "gain_from_pr429":(base-peak).to_string(), "gain_from_pair_round":(prev-peak).to_string(),
        "starting_top20":starting_lags, "joint_steps":steps, "changes_from_pair_round":changes,
        "signed_lag_count":verified.len()
    });
    fs::write(dir.join("audit.json"), serde_json::to_vec_pretty(&summary)?)?;
    lean::emit(&dir.join("Data.lean"), &q, d, &t)?;
    eprintln!(
        "verified {}/{} at lag={}, changed {} cells, raw gain={}",
        a,
        b,
        idx as isize - (n - 1) as isize,
        changes.len(),
        prev - peak
    );
    Ok(())
}
