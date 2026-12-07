<p align="center"><img src="docs/figures/logo/banner.png" alt="" width="100%"></p>

# Erdős’s minimum overlap problem

The [computational certificates](docs/computational-bounds.md) give **0.38067300100985 < C ≤ 0.380855618001758686**. The exact constant is unknown. These endpoints are not formalized in Lean.

![overlap as the gray steps slide past the black steps](docs/assets/overlapbelowbound.gif)

the animation shows the earlier Lean-certified witness. Its overlap peaks 4,476 cells left of alignment, at shift −373/784.

```sh
python3 scripts/verify.py certificates/refined.json --negative-controls
(cd lean && lake exe cache get && LEAN_NUM_THREADS=1 lake build)
```

| Read more | |
| --- | --- |
| [New bounds and replay](docs/computational-bounds.md) | Recompute the rational lower certificate and the single-profile upper certificate. |
| [Closed-form upper bounds](docs/closed-forms.md) | 4- and 5-parameter rational-trigonometric profiles below the symmetric unimodal barrier, plus zero-tailed cosine and power bounds. |
| [Earlier Lean proof](docs/proof.md) | The previous exact upper bound, 336183371864678965 / 882705526964617216, and the continuous–discrete bridge. |
| [Construction and reproduction](docs/reproduction.md) | Run Samar’s integer scorer and reproduce the witness. |
| [Exact statements](lean/Audit.lean) | Check the supremum over all real shifts and the discrete limsup bound. |
| [Upstream statement](upstream-statement/README.md) | Compile the same proof against the unmodified Formal Conjectures file for problem 36. It gives the upper bound only. |
| [Certificate](certificates/refined.json) | Inspect all 18,816 rational heights. |
| [Axiom report](docs/verification/axioms.log) | See the principles used by the Lean proofs. |
| [Licenses](LICENSE) | Don’s code: Apache-2.0; original text and GIF: CC-BY-4.0. The witness derives from [upstream material with separate notices](docs/license-audit.md). |

| Citation and credit | |
| --- | --- |
| Archived Lean release | [v1.1.0, DOI 10.5281/zenodo.24632552](https://doi.org/10.5281/zenodo.24632552); the computational and closed-form supplements are on `main`. |
| Attribution | Don; [upstream witnesses, proof, and licences](docs/license-audit.md). AI tools assisted with search and verification. |
