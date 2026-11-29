# Reproduce the 18,816-cell witness

The [Linux verification workflow](../.github/workflows/verify.yml) checks the v1.1.0 tag and the main-branch commit in separate fresh jobs. On main it also compiles the proof against the [upstream problem file](#check-the-bound-against-the-upstream-problem-file). [Run history](https://github.com/Don-Yin/conjecture-erdos-36-minimum-overlap/actions/workflows/verify.yml).

## Score the published heights

From the repository root, run [J. P. Samar’s unchanged verifier](../scripts/verify.py) with Python 3 (standard library only):

```sh
python3 scripts/verify.py certificates/refined.json --negative-controls
python3 scripts/verify.py data/v1.0.0.json --negative-controls
python3 scripts/verify.py data/pr429.json --negative-controls
```

| Certificate | Cells | Maximum overlap (approx.) | Exact scorer output |
| --- | ---: | ---: | --- |
| This witness | 18,816 | 0.3808556325921302378 | [v1.1.0](verification/witness.log) |
| Seed: [v1.0.0](https://doi.org/10.5281/zenodo.24627129) | 37,632 | 0.3808556354300075476 | [v1.0.0](verification/seed.log) |
| Ancestor: [Samar’s #429](https://doi.org/10.5281/zenodo.24597886) | 37,632 | 0.3808556354300092643 | [#429](verification/pr429.log) |

Samar’s program checks mass, height bounds and all signed lags by packed integer multiplication. Its output `k=14339` is a zero-based convolution index, not a positive shift: the signed lag is `14339 − (18816 − 1) = −4476` cells. It sums products directly at that lag and rejects three corruptions: incorrect mass, an out-of-range height and a false bound. The Rust checker below uses a direct integer sum at **every** lag.

## Blind check of every signed shift

An independent AI reviewer received only `N`, `denominator` and `values` from the v1.1.0 certificate, without the claimed peak, scores or repository programs. It wrote two direct sums: one with arbitrary-precision integers in Node and one with 128-bit integers in C. They agreed at every signed shift. With the usual convention that a positive shift moves the complement to the right, the sole maximizing lag is −4,476. The real overlap interpolates linearly between grid shifts. The exact peak of this profile bounds the discrete limsup; it does not give the unknown optimal value or a claim about every finite partition.

To repeat the all-pairs integer sum with Node 20 or newer (no packages):

```sh
node scripts/recheck-signed-lags.mjs certificates/refined.json
```

The [numeric receipt](verification/signed-lags.json) includes a SHA-256 digest of all 37,631 integer sums in ascending signed-lag order, one `lag sum` pair per line. The [short checker](../scripts/recheck-signed-lags.mjs) computes the peak before it looks at the claimed fraction, and also works if that field is removed.

## Rebuild from v1.0.0

The only seed is [`data/v1.0.0.json`](../data/v1.0.0.json), identical to [`certificates/refined.json` in the frozen tag](https://github.com/Don-Yin/conjecture-erdos-36-minimum-overlap/blob/5b8f97969a5262877b02ae115e35ca9f2774c175/certificates/refined.json). Its SHA-256 is `b1216ee98fe7a6df778a0509c68cabc64eee575510ca83bb5338fe236bfdb630`. The #429 file is for comparison, not another search input.

1. Average adjacent seed cells. Round **cumulative** heights to the nearest multiple of $1/2^{24}$, then take differences. This keeps the total mass exact.
2. At stride $j$, each integer transfer `[i, m]` adds $m$ to numerator $i$ and subtracts it from numerator $i+j$. Replay the [ordered lists of transfers](../data/accepted-transfers.json), one list per round. An empty list means no candidate was accepted.
3. Recompute the maximum over all 37,631 signed lags for each rounded proposal. Accept only strict decreases. The [nine-round audit](../certificates/audit.json) records six decreases; the final maximum is 1008550115594036895 at lag −4476 (one maximizer).

To regenerate the witness, audit and Lean data without optimizing, use Python 3.10+ and Rust (tested with 1.93.1):

```sh
(
  set -e
  out=$(mktemp -d)
  python3 scripts/search/generate.py "$out"
  cmp "$out/refined.json" certificates/refined.json
  cmp "$out/audit.json" certificates/audit.json
  cargo test --locked -j 2 --manifest-path scripts/search/Cargo.toml
  cargo run --locked --release -j 2 --manifest-path scripts/search/Cargo.toml -- "$out/refined.json" "$out/Data.lean"
  cmp "$out/Data.lean" lean/Overlap/Data.lean
)
```

To **run the search itself**, use a fresh directory. This path reads no stored transfers or final heights. The [optimizer](../scripts/search/fit.py) uses Fourier transforms to fit squared excesses over a target at every lag. It rounds edge flows, not heights; each edge may use at most half the capacity of either endpoint. Floating point proposes changes, but integer scores decide which changes to keep.

```sh
# In a separate Python environment (tested with Python 3.12.16 on arm64 macOS):
(
  set -e
  python3 -m pip install numpy==2.5.5 scipy==1.18.1
  search=$(mktemp -d)
  python3 scripts/search/generate.py "$search" --search
  cmp "$search/accepted-transfers.json" data/accepted-transfers.json
  cmp "$search/refined.json" certificates/refined.json
  cmp "$search/audit.json" certificates/audit.json
)
```

The search sets the numerical libraries to one thread. Different floating-point libraries can choose different moves; the script reports a changed certificate. Integer replay needs neither NumPy nor SciPy. [Regeneration receipt and file digests](verification/regeneration.log).

## Check the proof in Lean 4.33.1

With `elan` installed, use the pinned toolchain and Mathlib dependency in `lean/`. No Python, Rust, optimizer, JSON or precomputed overlap table is needed.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env leanchecker --verbose Overlap Audit
lake env lean Audit.lean
```

The [build](verification/lean-build.log) compiles this package; the [kernel replay](verification/kernel.log) rechecks its 20 modules, not all of Mathlib. [`Data.lean`](../lean/Overlap/Data.lean) is 86,725 bytes, compared with 4,645,208 bytes in v1.0.0. That is a factor of 53.56 for this **data file**, not for the entire proof or archive. The new [decoder](../lean/Overlap/Unpack.lean) adds 680 bytes.

The [axiom report](verification/axioms.log) lists no axioms for the packed product or its peak entry. The continuous and discrete endpoint theorems use only `propext`, `Classical.choice` and `Quot.sound` (propositional extensionality, classical choice and quotient soundness). See the [proof](proof.md) for the transfer to the one-based discrete problem and the [license audit](license-audit.md) for the upstream authors.

## Check the bound against the upstream problem file

The package states its bound with [four definitions copied](../lean/Overlap/FormalConjecturesDefs.lean) from the [Formal Conjectures file for problem 36](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/36.lean). The [upstream-statement supplement](../upstream-statement/README.md) compiles the same proof against that unmodified file, fetched at its pinned commit. From the repository root, with Git, Elan and Node 20 or newer:

```sh
bash upstream-statement/replay.sh /path/to/new-output
```

Choose a new directory outside the checkout. The script copies `lean/Overlap/` and `lean/Audit.lean` from this checkout, redirects two imports and builds there. It reads no earlier build and writes nothing into the checkout. The [receipt](verification/upstream-statement.log) lists the axioms and the upstream definitions that the bound reaches; a fresh run must print the same lines. The conclusion is still **only the upper bound**: the optimal constant is not determined.
