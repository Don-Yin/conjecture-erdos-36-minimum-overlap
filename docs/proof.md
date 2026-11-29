# From a signed overlap to the discrete upper bound

For a balanced partition $A\sqcup B=\lbrace 1,\ldots,2n\rbrace$, count ordered pairs $(a,b)\in A\times B$ with $a-b=k$. Maximize over $k\in\mathbb Z$, then minimize over partitions to obtain $M(n)$. The quotient divides by $n$, the size of one class. The public theorem [`Overlap.erdos36_upper`](../lean/Audit.lean) is

$$
\limsup_{n\to\infty}\frac{M(n)}{n}\ \le\ U,
\qquad U=\frac{336183371864678965}{882705526964617216}.
$$

The particular fractional witness has worst overlap exactly $U$. The unknown optimum is at most $U$. The argument does not find an optimal partition or assert $M(n)/n\le U$ for every finite $n$.

## Which shift and which normalization?

Write $N=18816$, $w=2/N=1/9408$ and $D=2^{24}$. On the half-open cell $[iw,(i+1)w)$ use $h=q_i/D$ and $g=1-h$; set both functions to zero outside $[0,2)$. The checked integers satisfy $0\le q_i\le D$ and $2\sum_i q_i=ND$. Thus $\int h=w\sum_i q_i/D=1$. The overlap is $C(s)=\int h(x)g(x-s)\mathrm{d}x$: positive $s$ translates the graph of $g$ to the right.

At $s=kw$ cells $i$ and $j$ coincide exactly when $i-j=k$. In the ordinary convolution of the heights with the reversed complements, degree $m=i+(N-1-j)$ therefore means signed lag $k=m-(N-1)$. For $|k|\le N-1$ the coefficient and the overlap are

$$
T_m=\sum_{i-j=m-(N-1)} q_i(D-q_j),\qquad C(kw)=\frac{wT_{k+N-1}}{D^2}.
$$

Both indices in the sum must belong to $0,\ldots,N-1$; there is no cyclic wraparound. [`Data.lean`](../lean/Overlap/Data.lean) supplies the heights in 147 blocks of 128, not a table of overlap scores. [`unpack`](../lean/Overlap/Unpack.lean) recovers the heights, then splits the product of the packed heights and reversed complements into $2N-1$ digits in base $2^{77}$. The [kernel checks](../lean/Overlap/Numerical.lean) their count, maximum and repacking identity. The [coefficient proof](../lean/Overlap/Algebra.lean) bounds every true coefficient by $N^2D^2<2^{77}$; the decoded digits are smaller than the base as well. Uniqueness of fixed-length digits identifies them at every degree, including leading zeros.

The largest digit is $1008550115594036895$. `event_peak_entry` checks it at zero-based index $14339$, corresponding to lag $14339-18815=-4476$. Dividing by $9408D^2$ gives $U$; [`witness_peak_shift`](../lean/Overlap/Main.lean) proves $C(-373/784)=U$. The [direct integer check](verification/regeneration.log) finds that no other grid lag ties; uniqueness is not needed for the theorem. [`Audit.lean`](../lean/Audit.lean) also checks $U$ is strictly below the bounds of [v1.0.0](https://doi.org/10.5281/zenodo.24627129) and [Samar’s #429](https://doi.org/10.5281/zenodo.24597886).

## Why checking the vertices is enough

For $s=(k+u)w$, $k\in\mathbb Z$ and $0\le u\le1$, a pair of cells intersects in length $(1-u)w$ if $i-j=k$, in length $uw$ if $i-j=k+1$, and in length zero otherwise. Integrating the constant product on each intersection and adding yields the exact identity

$$
 C((k+u)w)=(1-u)C(kw)+uC((k+1)w).
$$

Taking $k=\lfloor s/w\rfloor$ covers negative shifts as well as positive ones. At $|k|\ge N$ the vertex is zero, so this also covers the outermost segments and shifts outside the support. [`affine` and `continuous_le`](../lean/Overlap/AffineBridge.lean) bound the entire real range; a member of the range is equal to $U$ by the signed peak calculation. Thus $U$ is a greatest element, which proves `witness_supremum_exact`. The upper bound for the infimum uses less: `continuous_upper_bound` takes the admissible witness and the inequality at every shift. It does not depend on the peak's location or even on its attainment.

## Why the same number bounds the discrete limsup

The equality between the discrete limit and the continuous infimum is due to Swinnerton-Dyer, with the proof published in [Haugland (1996), pp. 74–78](https://doi.org/10.1006/jnth.1996.0064). [White, §1, equation (1.1)](https://arxiv.org/html/2201.05704v1#S1) states the continuous formulation. Only the upper-bound direction is needed here.

For the general transfer, an [admissible profile](../lean/Overlap/Spec.lean) is measurable, takes values in $[0,1]$, vanishes outside $[0,2)$ and has integral one. Let $g_f$ equal $1-f$ on $[0,2)$ and zero elsewhere. Write $v(f)=\sup_s\int f(x)g_f(x-s)\mathrm{d}x$ and $c=\inf_f v(f)$. Every overlap is in $[0,1]$: the integrand lies between zero and $f(x)$. Thus the real supremum is over a nonempty bounded range. The proof in [`DiscreteLimit.lean`](../lean/Overlap/DiscreteLimit.lean) imports no certificate data.

1. **Approximate a profile.** On $2n$ cells of width $1/n$, take cell averages $p_i$. These lie in $[0,1]$ and have exact sum $n$. The resulting step function converges in integral absolute error to $f$. The overlap error is at most twice that integral error at every shift: both factors are bounded by one and translation preserves the integral. In particular, all grid vertices are eventually at most $v(f)+\varepsilon/2$. See [`exists_cellApprox`](../lean/Overlap/CellApprox.lean).
2. **Round all lags together, then enforce balance.** For each nonzero lag the count polynomial is affine in each site variable separately: no edge joins a site to itself. At lag zero the actual binary count is zero by disjointness; the rounding polynomial is zero there. The fractional vertex $\sum_i p_i(1-p_i)$ can be positive; it still bounds the zero count from above. One coordinate change affects at most two edges at any fixed lag. A [fourth-power rounding bound](../lean/Overlap/QuarticRounding.lean), applied to all signed lags and mass, gives one binary assignment with every error at most $t=\varepsilon n/6$ for large $n$: the fourth-power bound is at most $2432n^3$, eventually at most $t^4$. At most $t$ single-site flips correct the mass to exactly $n$. They add at most $2t$ to the error at any lag. Dividing by $n$ turns the total $3t$ into $\varepsilon/2$. See [`exists_balanced_lag_rounding`](../lean/Overlap/LagRounding.lean).
3. **Pass to the infimum.** Together these estimates give $M(n)/n\le v(f)+\varepsilon$ eventually, for every admissible $f$ and every $\varepsilon>0$. For any $b>c$, choose $f$ with $v(f)<b$ and take $\varepsilon=(b-v(f))/2$. Nonemptiness here uses only the constant half-density on $[0,2)$, not the optimizer or the certificate. This proves $\limsup M(n)/n\le c$; [`DiscreteUpper.lean`](../lean/Overlap/DiscreteUpper.lean) composes it with $c\le U$. The reverse finite inequality $c\le M(n)/n$ for $n>0$ follows by viewing a binary partition as an admissible step function ([`GridLower.lean`](../lean/Overlap/GridLower.lean)). It gives the full convergence theorem `whiteBridge` but is not needed for the upper bound.

The proof internally labels the sites $0,\ldots,2n-1$. A balanced split exists for each $n$, and its lag counts are bounded by the number of ordered pairs. [`minimumOverlap_le_iff`](../lean/Overlap/Spec.lean) therefore identifies $M(n)\le m$ with the existence of one balanced split whose counts are all at most $m$. The map $i\mapsto i+1$ preserves each signed difference, carries complements to complements and preserves cardinalities. Pulling a one-based partition back gives the inverse correspondence. [`minimumOverlap_eq_erdos36`](../lean/Overlap/FormalConjecturesBridge.lean) equates the two minima for every $n$, including zero; the limit argument divides only for positive $n$. The package copies the four upstream definitions; the [upstream-statement supplement](../upstream-statement/README.md) compiles the same bridge against the unmodified upstream module instead.

## What the kernel checks

The [public statement and axiom report](verification/axioms.log) give the discrete bound with no hypotheses. It uses only `propext`, `Classical.choice` and `Quot.sound`, as do the exact supremum, the continuous upper bound and the convergence theorem `whiteBridge`. The packed product and the check of the digit at the peak index use no axioms. The searches that produced the numerators are not part of any of these proofs. For the build and independent integer check, see [reproduction](reproduction.md).
