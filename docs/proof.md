# From a signed overlap to the discrete upper bound

For a balanced partition $A\sqcup B=\{1,\ldots,2n\}$, count ordered pairs $(a,b)\in A\times B$ with $a-b=k$. Maximize over $k\in\mathbb Z$, then minimize over partitions to obtain $M(n)$. The quotient divides by $n$, the size of one class. The public theorem [`Overlap.erdos36_upper`](../lean/Audit.lean) is

$$
\limsup_{n\to\infty}\frac{M(n)}{n}\ \le\ U,
\qquad U=\frac{3583089818125511008045351815300523}{9408000000000000000000000000000000}.
$$

The particular fractional witness has worst overlap exactly $U$. The unknown optimum is at most $U$. The argument does not find an optimal partition or assert $M(n)/n\le U$ for every finite $n$.

## Which shift and which normalization?

Write $N=37632$, $w=2/N=1/18816$ and $D=10^{15}$. On the half-open cell $[iw,(i+1)w)$ use $h=q_i/D$ and $g=1-h$; set both functions to zero outside $[0,2)$. The checked integers satisfy $0\le q_i\le D$ and $2\sum_i q_i=ND$. Thus $\int h=w\sum_i q_i/D=1$. The overlap is $C(s)=\int h(x)g(x-s)\,dx$: positive $s$ translates the graph of $g$ to the right.

At $s=kw$ cells $i$ and $j$ coincide exactly when $i-j=k$. In the ordinary convolution of the heights with the reversed complements, degree $m=i+(N-1-j)$ therefore means signed lag $k=m-(N-1)$. Put

$$
T_m=\sum_{i-j=m-(N-1)} q_i(D-q_j),\qquad C(kw)=\frac{w}{D^2}\,T_{k+N-1}\quad (|k|<N).
$$

Both indices in the sum must belong to $0,\ldots,N-1$; there is no cyclic wraparound. The [packed product check](../lean/Overlap/Numerical.lean) equates two natural numbers in base $2^{144}$. The [coefficient proof](../lean/Overlap/Algebra.lean) checks the length $2N-1$, bounds every true coefficient by $N^2D^2<2^{144}$, and checks that all proposed digits are smaller than the base. Uniqueness of fixed-length base digits then proves equality at every degree, including leading zeros. No rounding or floating-point comparison decides the bound.

The largest digit is $7166179636251022016090703630601046$. `event_peak_entry` checks that zero-based index $25507$ contains this digit. Since $25507-37631=-12124$, [`witness_peak_shift`](../lean/Overlap/Main.lean) gives $C(-12124/18816)=U$. The conversion is division by $18816D^2$; reducing numerator and denominator by two gives the fraction above. On the same denominator $18816D^2$, the peaks of the earlier two-cell transfers and the [parent certificate](../data/pr429.json) exceed this one by $20902475411211650886$ and $32300038755293440219$, respectively. `Audit.lean` checks both strict rational comparisons.

## Why checking the vertices is enough

For $s=(k+u)w$, $k\in\mathbb Z$ and $0\le u\le1$, a pair of cells intersects in length $(1-u)w$ if $i-j=k$, in length $uw$ if $i-j=k+1$, and in length zero otherwise. Integrating the constant product on each intersection and adding yields the exact identity

$$
 C((k+u)w)=(1-u)C(kw)+uC((k+1)w).
$$

Taking $k=\lfloor s/w\rfloor$ covers negative shifts as well as positive ones. At $|k|\ge N$ the vertex is zero, so this also covers the outermost segments and shifts outside the support. [`affine` and `continuous_le`](../lean/Overlap/AffineBridge.lean) bound the entire real range; a member of the range is equal to $U$ by the signed peak calculation. Thus $U$ is a greatest element, which proves `witness_supremum_exact`. The upper bound for the infimum uses less: `continuous_upper_bound` takes the admissible witness and the inequality at every shift. It does not depend on the peak's location or even on its attainment.

## Why the same number bounds the discrete limsup

For the general transfer, an [admissible profile](../lean/Overlap/Spec.lean) is measurable, takes values in $[0,1]$, vanishes outside $[0,2)$ and has integral one. Write $v(f)=\sup_s\int f(x)(\operatorname{complement} f)(x-s)\,dx$ and $c=\inf_f v(f)$. Every overlap is in $[0,1]$: the integrand lies between zero and $f(x)$. Thus the real supremum is over a nonempty bounded range. The proof in [`DiscreteLimit.lean`](../lean/Overlap/DiscreteLimit.lean) imports no certificate data.

1. **Approximate a profile.** On $2n$ cells of width $1/n$, take cell averages $p_i$. These lie in $[0,1]$ and have exact sum $n$. The resulting step function converges in integral absolute error to $f$. The overlap error is at most twice that integral error at every shift: both factors are bounded by one and translation preserves the integral. In particular, all grid vertices are eventually at most $v(f)+\varepsilon/2$. See [`exists_cellApprox`](../lean/Overlap/CellApprox.lean).
2. **Round all lags together, then enforce balance.** For each nonzero lag the count polynomial is affine in each site variable separately: no edge joins a site to itself. At lag zero the actual binary count is zero by disjointness; the rounding polynomial is zero there. The fractional vertex $\sum_i p_i(1-p_i)$ can be positive; it still bounds the zero count from above. One coordinate change affects at most two edges at any fixed lag. A [fourth-power rounding bound](../lean/Overlap/QuarticRounding.lean), applied to all signed lags and mass, gives one binary assignment with every error at most $t=\varepsilon n/6$ for large $n$: the fourth-power bound is at most $2432n^3$, eventually at most $t^4$. At most $t$ single-site flips correct the mass to exactly $n$. They add at most $2t$ to the error at any lag. Dividing by $n$ turns the total $3t$ into $\varepsilon/2$. See [`exists_balanced_lag_rounding`](../lean/Overlap/LagRounding.lean).
3. **Pass to the infimum.** Together these estimates give $M(n)/n\le v(f)+\varepsilon$ eventually, for every admissible $f$ and every $\varepsilon>0$. For any $b>c$, choose $f$ with $v(f)<b$ and take $\varepsilon=(b-v(f))/2$. Nonemptiness here uses only the constant half-density on $[0,2)$, not the optimizer or the certificate. This proves $\limsup M(n)/n\le c$; [`DiscreteUpper.lean`](../lean/Overlap/DiscreteUpper.lean) composes it with $c\le U$. The reverse finite inequality $c\le M(n)/n$ for $n>0$ follows by viewing a binary partition as an admissible step function ([`GridLower.lean`](../lean/Overlap/GridLower.lean)). It gives the full convergence theorem `whiteBridge` but is not needed for the upper bound.

The proof internally labels the sites $0,\ldots,2n-1$. A balanced split exists for each $n$, and its lag counts are bounded by the number of ordered pairs. [`minimumOverlap_le_iff`](../lean/Overlap/Spec.lean) therefore identifies $M(n)\le m$ with the existence of one balanced split whose counts are all at most $m$. The map $i\mapsto i+1$ preserves each signed difference, carries complements to complements and preserves cardinalities. Pulling a one-based partition back gives the inverse correspondence. [`minimumOverlap_eq_erdos36`](../lean/Overlap/FormalConjecturesBridge.lean) equates the two minima for every $n$, including zero; the limit argument divides only for positive $n$.

## What the kernel checks

The final statement has no hypotheses. Before and after isolating the general transfer and checking the signed peak, `#check` and `#print axioms` gave the same result:

```text
Overlap.erdos36_upper : Filter.limsup Erdos36.MinOverlapQuotient Filter.atTop ≤
  3583089818125511008045351815300523 / 9408000000000000000000000000000000
'Overlap.erdos36_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The exact supremum, the continuous upper bound and the convergence theorem `whiteBridge` also use only these three standard Lean principles. The packed product and the check of the digit at the peak index use no axioms. The searches that produced the numerators are not part of any of these proofs. For the build and independent integer check, see [reproduction](reproduction.md).
