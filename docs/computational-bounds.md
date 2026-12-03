# computational bounds for Erdős’s minimum overlap problem

For measurable $f:[0,2]\to[0,1]$ with integral one, let $g=1-f$ on $[0,2]$ and extend both by zero. Define $R_f(s)=\int f(x)g(x-s)\,dx$, $H_f=\sup_s R_f(s)$, and $C=\inf_f H_f$. The [continuous–discrete correspondence](proof.md#why-the-same-number-bounds-the-discrete-limsup) identifies $C$ with the limit of the discrete minimum maximum overlap divided by the size of one class. Here we certify

$$
0.38067300100985 < C \le 0.380855618001758686.
$$

The displayed endpoints are rounded outwards from the fractions in [bounds.json](../certificates/computational-bounds/bounds.json). The lower bound applies to every admissible profile; the upper bound comes from one admissible profile. Neither endpoint is asserted to equal $C$. These certificates use interval arithmetic and exact integer or rational arithmetic; the new endpoints are **not** Lean theorems. The earlier Lean proof and animation remain attached to their original witness.

## lower bound: certify every moment box

With the support translated to $[-1,1]$, put $\phi=2f-1$. Reflection and exchanging the two colours preserve $H_f$ and allow the first sine and cosine moments to be taken nonnegative. Each remaining sine or cosine moment lies between $-2$ and $2$. Partition this moment box by rational cuts. The [original tree verifier](../certificates/computational-bounds/inputs/.intermediates/purity/stopped-067/mult/verify_mult.py) derives an inequality for a trigonometric test $q$ on each leaf. Its docstring gives the Fourier identity, weighted projection inequality, and Taylor enclosures used in the calculation. In particular, it checks the weighted quadratic inequality by positive pivots in interval arithmetic, not by sampling $f$.

A checked source box gives a rational lower bound $N$ on a modified numerator. Restore the secant and linear terms explicitly: for each pinned moment $z$ and source interval $[l,u]$, add $\nu z-\min(\nu l,\nu u)-\mu(z-l)(z-u)/4$ to $N$, where $\mu\ge0$. These corrections can be negative outside the source box; the verifier includes them with their signs. Divide by $U-D>0$, where $U\ge\int q^+$ and $D$ is a certified saving for that same test. Nonnegative weighted averages of the resulting inequalities are valid for the **same profile**. The sum is separately concave in the moments, so its minimum on each receiving box is the sum of the smaller endpoint terms and the constant term. This computation uses rationals. It does not average distinct profiles.

There are two types of saving in the new local tests:

- **Short shifts.** For same-sign $u,v$, $R_f(u+v)\le R_f(u)+R_f(v)$. The intermediate point lies in the support whenever both outer points do; use $a(1-c)\le a(1-b)+b(1-c)$ for three heights in $[0,1]$, then integrate. Consequently $R_f(ku)\le kR_f(u)$. The verifier transfers cost from negative test weights at shorter shifts to positive weights at longer shifts. It checks all debits in each shift interval so no budget is used twice. Earlier refinements also use two different same-sign source shifts.
- **Long shifts.** For $0\le s\le2$, $R_f(s)+R_f(-s)\le2-s$, by $a(1-b)+b(1-a)\le1$ on a common interval of length $2-s$. For $s\ge5/4$ this can save more than treating each direction independently. If the two positive test weights are $M\ge m$, the paired constraint on the overlaps divided by $H_f$ has right side at most $r=(2-s)/H_0$, with the inherited $H_0=0.38066$. The saving is at least $(2-r)m$ if $1\le r\le2$, at least $m+(1-r)M$ if $0\le r\le1$, and zero otherwise. Short-shift budgets do not use the interior of this long-shift range. An interval enclosure of the test and an outward interpolation error make the integrated saving rigorous.

The [lower certificate](../certificates/computational-bounds/inputs/.results/certificates/purity/astra-dec03b/cover/final-certificate.json) covers **8,083** boxes. The replay can reconstruct the entire rational cover without reading the old rounded per-box conclusions as proof. It recomputes **862** selected test integrals, checks the new savings and the three inherited revised short-shift budgets, and reuses specific older integral and price receipts, pinned by hashes. It is not a fresh integral replay of every leaf of the original 7,822-leaf tree. The data, older receipts, and verification code used by the replay are included. The search optimizer is not used. At fixed weights, removing the new long-shift saving leaves 19 boxes below the threshold $0.380673$; this is a comparison of these particular certificates, not a limitation on all possible short-shift proofs.

## upper bound: check the entire signed shift range

The [rational profile](../certificates/computational-bounds/inputs/.results/certificates/purity/astra-dec03b/upper/refit-hend.json) has 19,534 equal base cells, each with up to three constant pieces. Within cell $i$, `offsets / width_den` gives the left endpoints as fractions of the cell width, and `heights[j][i] / height_denominator` gives the height of piece $j$. The replay checks that all heights are in $[0,1]$, that the mass equals one, and that both functions vanish outside the specified support.

The overlap is affine between successive signed differences of piece endpoints. Two integer implementations, one summing intersection lengths and one integrating changes of slope recovered with modular convolution and the Chinese remainder theorem, agree pointwise on a superset of **195,345** candidate shifts. That set includes all **163,043** actual distinct signed endpoint differences. Direct interval integration confirms the unique peak at $-1144316726632767/2684732517122048$. Averaging the two last pieces in each cell, without changing that cell's average height, increases the peak to $0.380855618002327458$ rounded up; this control is also replayed.

## replay

Use Python 3.12 with `numpy`, `python-flint` (for Arb ball arithmetic), and `gmpy2` installed. Use a normal, non-optimized interpreter. From the repository root:

```sh
bash certificates/computational-bounds/replay.sh           # both bounds
bash certificates/computational-bounds/replay.sh coverage  # exact lower cover and corrupted-input tests
```

Set `PYTHON` to select an interpreter and use `upper` or `lower` to check one endpoint. The full lower replay takes several minutes on one core. No private files, optimizer, or network access are needed after installing dependencies. The [bounds manifest](../certificates/computational-bounds/bounds.json) links the numerical results to the certificate files by path and digest. The older spatial-multiplier proof can separately be replayed with the bundled `verify_mult.py` on `full-066.json`; the alternative `verify_mult_iv.py` uses `mpmath` for interval arithmetic. The executable Python checks are not proof-assistant kernel checks.

## attribution

Credit Don for this computational supplement; Astra assisted with search and certificate preparation. The upper construction refines previous witnesses; retain the upstream notices for J. P. Samar, Will Kirschenman, and Atris Labs, and the credit to Hallllllll. For the continuous formulation and the link to the discrete problem, credit Haugland and Swinnerton-Dyer; see also White's formulation in the [earlier proof notes](proof.md#why-the-same-number-bounds-the-discrete-limsup). No priority claim is made. [License and upstream attribution](license-audit.md).
