<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# A rational step function for the Erdős minimum overlap constant

A 37,632-cell step function gives the upper bound **0.380855635430007548**, rounded up, for the Erdős minimum overlap constant. The problem remains open.

![overlap as the gray steps slide past the black steps](docs/assets/overlapbelowbound.gif)

the dot tracks the overlap as the gray steps slide; it peaks 12,124 cells to the left of alignment.

The [exact bound](lean/Audit.lean) improves on [J. P. Samar’s certificate](https://doi.org/10.5281/zenodo.24597886) by about 1.72 × 10⁻¹⁵.

```sh
python3 scripts/verify.py certificates/refined.json --negative-controls
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
```

| Read more | |
| --- | --- |
| [Proof](docs/proof.md) | Follow the signed overlap, interpolation and transfer to the discrete limsup. |
| [Construction and reproduction](docs/reproduction.md) | Run Samar’s integer scorer and reproduce the witness. |
| [Exact statements](lean/Audit.lean) | Check the supremum over all real shifts and the discrete limsup bound. |
| [Certificate](certificates/refined.json) | Inspect all 37,632 rational heights. |
| [Axiom report](docs/verification/axioms.log) | See the principles used by the Lean proofs. |
| [Licenses](LICENSE) | Don’s code: Apache-2.0; original text and GIF: CC-BY-4.0. The witness derives from [upstream material with separate notices](docs/license-audit.md). |

**Author:** Don. AI tools assisted with the search and preparation of the Lean verification. The input, verifier and analytic reduction have separate upstream authors.
