# The upper bound against the upstream problem file

Start with a balanced partition of the integers from 1 through `2n`. For that partition count ordered pairs with each **signed** difference `a − b`, and take the largest count. Then minimize over the partitions, and divide by `n`, not `2n`. This is the quantity whose limiting value [Erdős problem 36](https://www.erdosproblems.com/36) asks for.

The [proof in `lean/`](../lean/Audit.lean) states its bound with [four definitions copied](../lean/Overlap/FormalConjecturesDefs.lean) from the Formal Conjectures file for this problem. This supplement recompiles the same proof against the unmodified [upstream Lean file](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/36.lean). Only two imports are redirected; no proof body is replaced. All four definitions agree with the copies by kernel reduction, including the integer order used to build the interval.

The result is **only an upper bound**. With the upstream definitions, the limsup of `M(n)/n` is at most `336183371864678965/882705526964617216`. [`OriginalStatement.lean`](Consumer/OriginalStatement.lean) also specifies the verbal problem in finite-set terms using Mathlib alone, and [`Original.lean`](Consumer/Original.lean) proves that no constant above the fraction has the required property. The largest constant with that property exists and equals the limit of `M(n)/n`; its value is not determined. The same theorem contains the elementary bound `1/4`, which shows that the encoded property is not vacuous. It is not a claim about the strongest published lower bound. No unresolved answer from upstream is used.

## Reproduce

From the repository root, with Git, Elan and Node 20 or newer on `PATH`:

```sh
bash upstream-statement/replay.sh /path/to/new-output
```

Choose a new directory outside the checkout; the run needs about 8 GB there. The script fetches the pinned problem from upstream, copies `lean/Overlap/` and `lean/Audit.lean` from this checkout, derives the two import substitutions, and checks the providers of the four definitions. It reads no earlier build and writes nothing into the checkout. Mathlib comes from the public cache at the commits of [`lean/lake-manifest.json`](../lean/lake-manifest.json), which are also the commits in upstream's own lockfile. An optional second argument names a `packages` directory that already holds all of Mathlib, compiled at those commits, such as `lean/.lake/packages` after `lake exe cache get`. The script copies it and downloads nothing again. Add `move` as a third argument to hand that directory over instead of copying it. Compilation uses one thread unless `LEAN_NUM_THREADS` is set; the kernel replay always uses one.

[`Accepted.lean`](checks/Accepted.lean) rejects nonstandard axioms in the added proof theorems and ensures that the upper bound and the original-wording conclusion reach only the definitions and their generated auxiliaries in the upstream problem module. Upstream itself contains open placeholders: one is deliberately checked as a *negative control*, never as a premise. The output of `Accepted.lean` must equal the [committed receipt](../docs/verification/upstream-statement.log). The script separately kernel-replays the project modules, the supplement and the upstream problem module.

Four false definitional equalities must fail, including doubling the denominator. Direct evaluation of the upstream overlap function checks every balanced partition for `n ≤ 7`. The independent [integer enumeration](checks/exhaust.mjs) checks all partitions through `n = 15`: at `n = 8` the correct value is 4, but swapping the minimum and maximum gives 0. Small instances check the conventions, not the asymptotic inequality.

The [Linux verification workflow](../.github/workflows/verify.yml) runs this script on every push to main, in a fresh checkout on a hosted machine. It hands over the Mathlib packages it has already fetched, so that machine stores them once, and the script still compiles every proof source again. The workflow then reads the results itself. The sources compiled must be the tracked ones, the four definitions must come from the upstream module, the open upstream entry must be detected, and the kernel replay must cover every source.
