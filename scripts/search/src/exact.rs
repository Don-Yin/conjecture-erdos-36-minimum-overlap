//! Direct integer certificate, independent of the publisher's packed-integer multiplication.
use num_bigint::BigUint;
use std::io::{Error, ErrorKind};

pub type Fallible<T> = Result<T, Box<dyn std::error::Error>>;
pub fn ensure(ok: bool, detail: impl FnOnce() -> String) -> Fallible<()> {
    if ok {
        Ok(())
    } else {
        Err(Error::new(ErrorKind::InvalidData, detail()).into())
    }
}

pub fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub fn fraction(peak: u128, n: usize, d: u64) -> (u128, u128) {
    let den = (n / 2) as u128 * u128::from(d).pow(2);
    let g = gcd(peak, den);
    (peak / g, den / g)
}

/// Output index n-1+s represents the signed shift s. A separate O(n) dot checks the attained peak.
pub fn events(q: &[u64], d: u64) -> Fallible<Vec<u128>> {
    let n = q.len();
    ensure(n > 0 && n.is_multiple_of(2) && d > 0, || {
        format!("invalid n={n}, d={d}")
    })?;
    ensure(
        (n as u128)
            .checked_mul(u128::from(d).pow(2))
            .is_some_and(|v| v < i128::MAX as u128),
        || format!("event accumulator too small for n={n}, d={d}"),
    )?;
    let mut pref = Vec::with_capacity(n + 1);
    pref.push(0u128);
    for (i, &v) in q.iter().enumerate() {
        ensure(v <= d, || format!("q[{i}]={v} exceeds {d}"))?;
        pref.push(pref[i] + u128::from(v));
    }
    let mass = (n / 2) as u128 * u128::from(d);
    ensure(pref[n] == mass, || {
        format!("mass={}, expected {mass}", pref[n])
    })?;
    let mut t = vec![0u128; 2 * n - 1];
    for lag in 0..n {
        let a: u128 = q[..n - lag]
            .iter()
            .zip(&q[lag..])
            .map(|(&x, &y)| u128::from(x) * u128::from(y))
            .sum();
        t[n - 1 + lag] = u128::from(d) * (pref[n] - pref[lag]) - a;
        t[n - 1 - lag] = u128::from(d) * pref[n - lag] - a;
    }
    let (k, peak) = max_event(&t);
    let s = k as isize - (n - 1) as isize;
    let direct: u128 = q
        .iter()
        .enumerate()
        .filter_map(|(i, &v)| {
            let j = i.checked_add_signed(-s)?;
            q.get(j).map(|&w| u128::from(v) * u128::from(d - w))
        })
        .sum();
    ensure(peak == direct, || {
        format!("lag {s}: peak {peak}, direct {direct}")
    })?;
    let total: BigUint = t.iter().copied().map(BigUint::from).sum();
    ensure(total == BigUint::from(mass).pow(2), || {
        format!("conservation failed, sum={total}, mass={mass}")
    })?;
    Ok(t)
}

pub fn max_event(t: &[u128]) -> (usize, u128) {
    t.iter()
        .copied()
        .enumerate()
        .max_by_key(|&(_, v)| v)
        .unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn asymmetric_small_case_and_negative_controls() {
        let q = [0, 1, 2, 1];
        let t = events(&q, 2).unwrap();
        assert_eq!(t, [0, 1, 2, 2, 4, 5, 2]);
        assert_eq!(fraction(5, 4, 2), (5, 8));
        assert!(events(&[0, 0, 2, 1], 2).is_err());
        assert!(events(&[0, 3, 0, 1], 2).is_err());
    }
}
