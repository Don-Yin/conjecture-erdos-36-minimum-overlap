# Verify the overlap certificate

The candidate is a function on `[0,2)` with 37,632 equal cells, each of width 1/18,816. If its height on cell `i` is `q[i]/D`, then `D = 10^15`, every numerator lies between zero and `D`, and their sum is `18816 D`. Extend the function and its complement on that interval by zero. Translating the interval or reversing the shift convention does not affect the supremum.

For a signed grid lag `s`, sum `q[i] (D - q[i-s])` only over pairs with both indices in range. The largest of the 75,263 sums is **7166179636251022016090703630601046**, at `s = -12124` in the scorer's convention. Dividing by `18816 D²` gives the reduced fraction in the README. Between consecutive grid shifts the overlap is affine. All other shifts outside the support give zero. This proves an upper bound on the infimum across functions, not a bound on every finite partition. The Lean bridge proves the asymptotic discrete statement in the one-based integer formulation.

## Short independent arithmetic check

From the repository root, with Python 3 (standard library only):

```sh
python3 scripts/verify.py certificates/refined.json --negative-controls
python3 scripts/verify.py data/pr429.json --negative-controls
```

The unchanged checker from [J. P. Samar](https://github.com/jsamar/erdos-min-overlap-record/blob/3d74740267b1895147cc0fd054e4654cc54977eb/c1b_37632/verify.py) uses integer multiplication for the correlation, then recomputes the peak by a direct dot product. It rejects altered mass, a height outside the interval and a false expected bound. These are independent computations in the software sense, not a statement that a second person has audited this release. [New witness receipt](verification/witness.log) · [Parent witness receipt](verification/pr429.log).

## Lean 4.33.1

Install `elan` if necessary; start with the `lean/` directory and its included lockfile. From outside the original development environment:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Audit.lean
```

Alternatively, in a fresh `lean/` directory on macOS with the shared dependency snapshot available, replace `lake exe cache get` with `mkdir -p .lake && cp -cR "$SNAP/packages" .lake/packages`, where `SNAP` is the absolute path to `shared/lean-v4.33.1`. This copies dependency packages only. The release test compiled this package's own targets from source. `lake build` also runs the displayed `#print axioms` commands. [Build receipt](verification/lean-build.log) · [Axiom report](verification/axioms.log).

`Overlap.packed_certificate` uses no axioms. The continuous witness theorem, comparison with [#429](https://github.com/teorth/optimizationproblems/pull/429), and `Overlap.erdos36_upper` print only `propext`, `Classical.choice` and `Quot.sound`. These are Lean's propositional extensionality, classical choice and quotient soundness principles. The analytic derivation is adapted from [Hallllllll](https://github.com/Hallllllll/erdos36-minimum-overlap-lean4/tree/06476b584422c4826c092654c80cbdc2c6402eb0).

## Regenerate the certificates

Samar refined [Will Kirschenman's #419](https://github.com/teorth/optimizationproblems/pull/419). This search starts from Samar's data, applies the 54 checked entries in `data/pair-round.json`, and then makes 24 mass-preserving steps involving 96 cells each. Floating point proposes moves; exact integer evaluation across every shift decides whether each one is accepted. The 2,214 net changes are relative to the intermediate pair-transfer result, not to the unmodified Samar data. The new exact bound is smaller than the parent by `32300038755293440219 / (18816 × 10^30)`.

The following commands do not overwrite the distributed certificate. Tested with Rust and Cargo 1.93.1. The lockfile pins the solver and arithmetic dependencies.

```sh
out=$(mktemp -d)
cargo test --locked --release --manifest-path scripts/search/Cargo.toml
cargo run --locked --release --manifest-path scripts/search/Cargo.toml -- "$out"
cmp "$out/refined.json" certificates/refined.json
cmp "$out/audit.json" certificates/audit.json
cmp "$out/Data.lean" lean/Overlap/Data.lean
```

[Byte comparison and digests](verification/regeneration.log). External dependency caches, Cargo `target/` and generated objects are intentionally omitted. This project has no LRAT proof dependency. To check only the theorem, neither the search nor Python is necessary.
