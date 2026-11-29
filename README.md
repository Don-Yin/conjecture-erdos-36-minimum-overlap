<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# Erdős’s minimum overlap problem

An 18,816-cell step function gives an upper bound of **0.380855632592130238** (rounded up) for the Erdős minimum overlap constant. It uses half as many cells as [v1.0.0](https://doi.org/10.5281/zenodo.24627129) and lowers the bound by about 2.84 × 10⁻⁹. The constant remains unknown.

![overlap as the gray steps slide past the black steps](docs/assets/overlapbelowbound.gif)

the dot tracks the overlap as the gray steps slide; it peaks 4,476 cells to the left of alignment, at shift −373/784.

Lean proves that the peak is exactly **336183371864678965 / 882705526964617216** and that this fraction bounds the [discrete limsup](lean/Audit.lean).

```sh
python3 scripts/verify.py certificates/refined.json --negative-controls
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
```

| Read more | |
| --- | --- |
| [Proof](docs/proof.md) | Follow the signed overlap, interpolation and transfer to the discrete limsup. |
| [Construction and reproduction](docs/reproduction.md) | Run Samar’s integer scorer and reproduce the witness. |
| [Exact statements](lean/Audit.lean) | Check the supremum over all real shifts and the discrete limsup bound. |
| [Upstream statement](upstream-statement/README.md) | Compile the same proof against the unmodified Formal Conjectures file for problem 36. It gives the upper bound only. |
| [Certificate](certificates/refined.json) | Inspect all 18,816 rational heights. |
| [Axiom report](docs/verification/axioms.log) | See the principles used by the Lean proofs. |
| [Licenses](LICENSE) | Don’s code: Apache-2.0; original text and GIF: CC-BY-4.0. The witness derives from [upstream material with separate notices](docs/license-audit.md). |

**Cite v1.1.0:** [10.5281/zenodo.24632552](https://doi.org/10.5281/zenodo.24632552).

**Author:** Don. AI tools assisted with the search and preparation of the Lean verification. [J. P. Samar](https://doi.org/10.5281/zenodo.24597886) supplied the ancestor witness and integer verifier; the analytic reduction adapts [Hallllllll’s Lean proof](https://github.com/Hallllllll/erdos36-minimum-overlap-lean4/tree/06476b584422c4826c092654c80cbdc2c6402eb0).
