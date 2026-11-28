//! Trust-region minimax LP on multiple cells; floating-point proposals never certify a bound.
use crate::exact::{ensure, max_event, Fallible};
use microlp::{ComparisonOp, OptimizationDirection, Problem};
use serde_json::{json, Value};
use std::collections::BTreeSet;

fn grad(q: &[u64], d: u64, i: usize, lag: isize) -> i64 {
    let neighbor = |s| i.checked_add_signed(s).and_then(|j| q.get(j));
    neighbor(-lag).map_or(0, |&v| (d - v) as i64) - neighbor(lag).copied().unwrap_or(0) as i64
}

/// Total ordering with a deterministic tie break; returns array indices, not signed lags.
pub fn ranked(t: &[u128]) -> Vec<usize> {
    let mut idx: Vec<_> = (0..t.len()).collect();
    idx.sort_unstable_by_key(|&k| (std::cmp::Reverse(t[k]), k));
    idx
}

/// A keyed permutation for selecting single cells from across the profile.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

struct Row {
    gap: f64,
    coeff: Vec<f64>,
}

/// Solve successive relaxations; add omitted rows that violate the proposed linearized peak.
fn propose(rows: &[Row], m: usize) -> Fallible<(Vec<f64>, usize)> {
    let mut active: BTreeSet<usize> = (0..rows.len().min(m)).collect();
    let mut x = vec![0.; m];
    for pass in 0..12 {
        let mut lp = Problem::new(OptimizationDirection::Minimize);
        let vars: Vec<_> = (0..m).map(|_| lp.add_var(0., (-1., 1.))).collect();
        let z = lp.add_var(1., (-(m as f64), 0.));
        lp.add_constraint(vars.iter().map(|&v| (v, 1.)), ComparisonOp::Eq, 0.);
        for &r in &active {
            let row = &rows[r];
            lp.add_constraint(
                vars.iter()
                    .copied()
                    .zip(row.coeff.iter().copied())
                    .chain([(z, -1.)]),
                ComparisonOp::Le,
                row.gap,
            );
        }
        let sol = lp.solve()?.into_solution().map_err(|_| "LP interrupted")?;
        for (v, &var) in x.iter_mut().zip(&vars) {
            *v = sol.var_value(var);
        }
        let bound = sol.var_value(z);
        let mut missing: Vec<_> = rows
            .iter()
            .enumerate()
            .filter(|(i, _)| !active.contains(i))
            .filter_map(|(i, r)| {
                let excess =
                    r.coeff.iter().zip(&x).map(|(a, b)| a * b).sum::<f64>() - r.gap - bound;
                (excess > 1e-7).then_some((i, excess))
            })
            .collect();
        if missing.is_empty() || pass == 11 {
            break;
        }
        missing.sort_unstable_by(|a, b| b.1.total_cmp(&a.1).then(a.0.cmp(&b.0)));
        active.extend(missing.iter().take(24).map(|&(i, _)| i));
    }
    Ok((x, active.len()))
}

/// Balanced largest-remainder rounding; every chosen cell admits the entire integer trust region.
fn rounded(x: &[f64], radius: u64) -> Fallible<Vec<i64>> {
    let r = radius as f64;
    let real: Vec<_> = x.iter().map(|v| (v * r).clamp(-r, r)).collect();
    let mut h: Vec<_> = real.iter().map(|v| v.floor() as i64).collect();
    let rem = -h.iter().sum::<i64>();
    let mut order: Vec<_> = (0..h.len()).filter(|&j| h[j] < radius as i64).collect();
    ensure(rem >= 0 && rem <= order.len() as i64, || {
        format!("rounding residual {rem}, radius {radius}")
    })?;
    order.sort_unstable_by(|&a, &b| {
        (real[b] - h[b] as f64)
            .total_cmp(&(real[a] - h[a] as f64))
            .then(a.cmp(&b))
    });
    for &j in &order[..rem as usize] {
        h[j] += 1;
    }
    Ok(h)
}

/// Exact first and second variations at every signed lag, including both signs and lag zero.
fn updated(q: &[u64], d: u64, t: &[u128], cells: &[usize], h: &[i64]) -> Vec<u128> {
    let mid = q.len() - 1;
    let mut diff = vec![0i128; t.len()];
    for (&i, &hi) in cells.iter().zip(h) {
        if hi == 0 {
            continue;
        }
        let h_i = i128::from(hi);
        for (j, &qj) in q.iter().enumerate() {
            diff[mid + i - j] += h_i * i128::from(d - qj);
            diff[mid + j - i] -= h_i * i128::from(qj);
        }
        for (&j, &hj) in cells.iter().zip(h) {
            diff[mid + i - j] -= h_i * i128::from(hj);
        }
    }
    t.iter()
        .zip(diff)
        .map(|(&v, delta)| (v as i128 + delta).try_into().expect("negative event"))
        .collect()
}

pub fn improve(q: &mut [u64], d: u64, t: &mut Vec<u128>, budget: usize) -> Fallible<Vec<Value>> {
    let mut log = Vec::new();
    for iter in 0..budget {
        let order = ranked(t);
        let peak = t[order[0]];
        let radius = [1u64 << 16, 1 << 18, 1 << 15, 1 << 17][iter % 4];
        let mut cells: Vec<_> = (0..q.len())
            .filter(|&i| q[i] >= radius && d - q[i] >= radius)
            .collect();
        cells.sort_unstable_by_key(|&i| {
            mix(i as u64 ^ ((iter + 1) as u64).wrapping_mul(0x9e3779b97f4a7c15))
        });
        cells.truncate(96);
        cells.sort_unstable();
        let m = cells.len();
        let scale = u128::from(d) * u128::from(radius);
        // |grad/D| <= 1, so farther rows cannot constrain any LP point even at z = -m.
        let rows: Vec<_> = order
            .iter()
            .take_while(|&&k| peak - t[k] <= 2 * m as u128 * scale)
            .map(|&k| Row {
                gap: (peak - t[k]) as f64 / scale as f64,
                coeff: cells
                    .iter()
                    .map(|&i| grad(q, d, i, k as isize - (q.len() - 1) as isize) as f64 / d as f64)
                    .collect(),
            })
            .collect();
        let (x, active) = propose(&rows, m)?;
        let mut accepted = false;
        for shift in 0..=radius.ilog2() {
            let r = radius >> shift;
            let h = rounded(&x, r)?;
            let size = h.iter().filter(|&&v| v != 0).count();
            if size < 3 {
                continue;
            }
            let next = updated(q, d, t, &cells, &h);
            let (k, p) = max_event(&next);
            if p >= peak {
                continue;
            }
            for (&i, &v) in cells.iter().zip(&h) {
                q[i] = (i128::from(q[i]) + i128::from(v)).try_into()?;
            }
            let down = order[..20].iter().filter(|&&k| next[k] < t[k]).count();
            log.push(json!({"iteration":iter+1, "cells_changed":size, "radius":r, "ranked_rows":rows.len(),
                "active_rows":active,"old_top20_lowered":down,"gain":(peak-p).to_string(),
                "peak":p.to_string(),"lag":k as isize-(q.len()-1) as isize}));
            eprintln!("[{}/{}] joint {} cells, radius {r}, {active}/{} rows, previous top 20 lowered {down}, gain {}",iter+1,budget,size,rows.len(),peak-p);
            *t = next;
            accepted = true;
            break;
        }
        if !accepted {
            eprintln!("[{}/{}] no improving rounded joint step", iter + 1, budget);
        }
    }
    ensure(!log.is_empty(), || {
        format!("no strictly better joint step in {budget} tries")
    })?;
    Ok(log)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn joint_variation_all_signed_lags() {
        let q = [0, 3, 8, 5];
        let t = crate::exact::events(&q, 8).unwrap();
        assert_eq!(
            updated(&q, 8, &t, &[0, 1, 2, 3], &[1, 2, -1, -2]),
            crate::exact::events(&[1, 5, 7, 3], 8).unwrap()
        );
        assert_eq!(
            rounded(&[-0.98, -0.32, 0.30, 1.], 4)
                .unwrap()
                .iter()
                .sum::<i64>(),
            0
        );
    }
}
