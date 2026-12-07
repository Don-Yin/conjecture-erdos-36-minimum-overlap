# closed-form upper bounds for Erdős’s minimum overlap problem

With the support centred on $[-1, 1]$, an admissible profile is a measurable function $f:[-1,1]\to[0,1]$ with $\int_{-1}^{1} f(x)\,dx = 1$, extended by zero outside $[-1,1]$, and $g = \mathbf{1}_{[-1,1]} - f$. Write $R_f(s) = \int f(x)g(x-s)\,dx$ and $V(f) = \sup_{s\in\mathbb{R}} R_f(s)$. By Swinnerton-Dyer’s continuous formulation ([Haugland, 1996](https://doi.org/10.1006/jnth.1996.0064); see [proof notes](proof.md#why-the-same-number-bounds-the-discrete-limsup)), every admissible $f$ gives an upper bound $C \le V(f)$.

The high-resolution step-function upper bound on `main` is $C \le 0.380855618001758686$ ([computational bounds](computational-bounds.md)), built from 19,534 base cells with up to three constant pieces each. This supplement collects short, explicit closed-form admissible profiles certified over all real shifts $s\in\mathbb{R}$, together with a self-contained exact integer certificate proving that every symmetric unimodal profile satisfies

$$
V(f) \ge \frac{5727318509469589}{15000000000000000} > 0.38182123396463926.
$$

All bounds below are upper bounds only for $C$ (alongside the unconditional lower bound for the symmetric unimodal subclass). The exact value of $C$ remains unknown. Python checks these certificates with exact rational arithmetic and Arb ball arithmetic; they are **not** Lean theorems.

![Zero-tailed 5-parameter Poisson wave-packet profile and overlap curve staying strictly below the symmetric unimodal lower bound](figures/closed-forms/poisson-barrier-break.png)

*Left:* the 5-parameter rational-trigonometric Poisson wave-packet (`poisson-5p-d5`, solid blue) and the 0-parameter zero-tailed power profile (`power-zt-0`, dashed grey) on $[-1,1]$. *Right:* their overlap curves $R_f(s)$ near the peak compared with the exact symmetric unimodal lower bound $0.38182123396463926\dots$ (dash-dot orange). All five equalized crests of `poisson-5p-d5` stay strictly below the barrier (`0.381713`), whereas every symmetric unimodal profile is forced above it.

## summary of certified closed forms

Every bound below is certified over all $s\in\mathbb{R}$ from the fixed parameters in [champions.json](../certificates/closed-forms/champions.json). The replay output matches [receipt.json](../certificates/closed-forms/receipt.json) byte-for-byte. Because each profile is even ($f(-x)=f(x)$) and supported on $[-a,a]\subseteq[-1,1]$, we have $R_f(-s)=R_f(s)$ and $R_f(s)=0$ for $|s|\ge 1+a$, so certifying $[0,1+a]$ covers $\mathbb{R}$.

| ID | Free params | Formula on $[-a,a]$ ($0$ for $|x|>a$) | Certified peak bracket $[V_{\text{lo}}, V_{\text{hi}}]$ | Method |
| --- | ---: | --- | --- | --- |
| `quad-0` | 0 | $\frac{3}{4}(1-x^2)$ on $[-1,1]$ | $\frac{2}{5} = 0.400000000000000000$ | Exact rational poly |
| `power-cont-0` | 0 | $\frac{5}{6}(1-\lvert x\rvert^{3/2})$ on $[-1,1]$ | $[0.388296559943177574,\; 0.388306547732272826]$ | Arb + TV Lipschitz |
| `cubic-cont-0` | 0 | $\frac{1}{2}-\frac{5u+3u^3}{16}$, $u=2\lvert x\rvert-1$ on $[-1,1]$ | $[0.386517979762790915,\; 0.386517979762790916]$ | Exact rational poly |
| `zt-lin-4-5` | 0 | $(\frac{107}{120}-\frac{2}{3}\lvert x\rvert)\mathbf{1}_{\lvert x\rvert\le 4/5}$ | $\frac{83107}{216000} \in [0.384754629629629629,\; 0.384754629629629630]$ | Exact rational cubic |
| `zt-lin-5-6-rat` | 0 | $(\frac{67}{75}-\frac{88}{125}\lvert x\rvert)\mathbf{1}_{\lvert x\rvert\le 5/6}$ | $\frac{972491}{2531250} \in [0.384193975308641975,\; 0.384193975308641976]$ | Exact rational cubic |
| `zt-lin-5-6-opt` | 1 | $\frac{103+\frac{5}{4}\sqrt{4110}}{205}-\frac{3\sqrt{4110}-48}{205}\lvert x\rvert$, $a=\frac{5}{6}$ | $\frac{2548567}{6051600}-\frac{218\sqrt{4110}}{378225} \in [0.384188284987911807,\; 0.384188284987911808]$ | Exact $\mathbb{Q}$-interval |
| `power-zt-0` | 0 | $(1-\frac{5}{8}\lvert\frac{5x}{4}\rvert^{2/3})\mathbf{1}_{\lvert x\rvert\le 4/5}$ | $[0.383499578398154719,\; 0.383509562597345880]$ | Arb + TV Lipschitz |
| `zt-cos-3` | 4 | $\frac{1}{2a}+\sum_{j=1}^{3} a_j\cos(j\pi x/a)$, $a=0.828$ | $[0.382637822551127550,\; 0.382637822551127551]$ | Arb exact trig |
| `poisson-4p-d4` | 4 | Poisson wave-packet, fixed $a=\frac{33}{40}$ | $[0.381810825220676022,\; 0.381810825221590450]$ | Arb + tail bound |
| `poisson-5p-d3` | 5 | Poisson wave-packet (5 three-digit decimals) | $[0.381774918340318309,\; 0.381774918341317461]$ | Arb + tail bound |
| `poisson-5p-d5` | 5 | Poisson wave-packet (5 five-digit decimals) | $[0.381712559099949352,\; 0.381712559100913810]$ | Arb + tail bound |
| `zt-cos-10` | 11 | $\frac{1}{2a}+\sum_{j=1}^{10} a_j\cos(j\pi x/a)$, $a=0.8257$ | $[0.381520890470408538,\; 0.381520890471222810]$ | Arb exact trig |
| `zt-cos-16` | 17 | $\frac{1}{2a}+\sum_{j=1}^{16} a_j\cos(j\pi x/a)$, $a=0.8286$ | $[0.381305451240569206,\; 0.381305451241469969]$ | Arb exact trig |

Reference benchmarks for context:

- **Continuous tent baseline:** $f(x)=\frac{1}{2}+(1-2|x|)/\sqrt{6}$ on $[-1,1]$ achieves $7/18 \approx 0.388889$. Every entry after `quad-0` strictly beats $7/18$.
- **Haugland (1996) 21-step bound** (reported in [Haugland, 2016](https://arxiv.org/html/1609.08000v1)): $0.382002\dots$ (strictly beaten by all three 4- and 5-parameter Poisson wave-packets).
- **Symmetric unimodal lower bound** (self-contained exact certificate in this supplement): $V(f) \ge 5727318509469589/15000000000000000 > 0.38182123396463926$ (strictly broken by `poisson-4p-d4`, `poisson-5p-d3`, `poisson-5p-d5`, `zt-cos-10`, and `zt-cos-16`).
- **Haugland (2016) 15-step bound** ([Haugland, 2016](https://arxiv.org/html/1609.08000v1)): $0.38153155$ rounded upwards (strictly beaten by `zt-cos-10` and `zt-cos-16`; Haugland’s 19-step and 51-step functions reach $0.38111226\dots$ and $0.38092685\dots$, respectively).

## the 4- and 5-parameter rational-trigonometric Poisson wave-packet

High-accuracy step witnesses for Erdős #36 share two structural features: a **zero tail** ($f(x)=0$ for $|x|>a\approx 0.826$) and an **alternating wave packet** centred around harmonics $k=7, 8$ on $[-a,a]$ that carves a moat and outer island in each wing. Plain low-order cosine sums cannot reproduce this packet (`zt-cos-3` stalls at $0.382638$).

With $\theta = \pi x / a$, define the fixed, parameter-free rational-trigonometric kernel

$$
W(\theta) = \frac{6\cos 7\theta + \cos 8\theta - \cos 9\theta}{5 + 4\cos\theta}
= \frac{3}{2}\operatorname{Re}\!\left[\frac{e^{7i\theta} - \frac{1}{3}e^{8i\theta}}{1 + \frac{1}{2}e^{-i\theta}}\right].
$$

Because $5 + 4\cos\theta \ge 1$ on $\mathbb{R}$, $W$ is real-analytic everywhere with exact uniformly convergent Fourier cosine expansion

$$
W(\theta) = -\frac{7}{512} + \sum_{k=1}^{\infty} w_k \cos(k\theta),
$$

where

$$
w_k =
\begin{cases}
\frac{7}{4}\!\left(\left(-\frac{1}{2}\right)^{7-k} + \left(-\frac{1}{2}\right)^{7+k}\right), & 1 \le k \le 7, \\[4pt]
-\frac{1}{2} + \frac{7}{4}\left(-\frac{1}{2}\right)^{15}, & k = 8, \\[4pt]
\frac{7}{4}\left(-\frac{1}{2}\right)^{7+k}, & k \ge 9.
\end{cases}
$$

Each Poisson wave-packet profile has the 5-parameter closed form

$$
f(x) = \left(c + a_1\cos\theta + a_2\cos 2\theta + a_3\cos 3\theta + \lambda W(\theta)\right)\mathbf{1}_{|x|\le a},
\qquad c = \frac{1}{2a} + \frac{7}{512}\lambda,
\qquad \theta = \frac{\pi x}{a}.
$$

Integrating over $[-a,a]$ eliminates every $\cos(k\theta)$ term ($k\ge 1$), so $\int_{-1}^{1} f(x)\,dx = 2a(c - \frac{7}{512}\lambda) = 1$ holds identically.

| ID | $a$ | $a_1$ | $a_2$ | $a_3$ | $\lambda$ | Certified upper bound $V_{\text{hi}}$ | Margin below unimodal barrier |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `poisson-4p-d4` | $33/40$ (fixed) | $0.2482$ | $0.0309$ | $0.0401$ | $0.0676$ | $0.381810825221590450$ | $1.04 \times 10^{-5}$ |
| `poisson-5p-d3` | $0.826$ | $0.249$ | $0.031$ | $0.041$ | $0.069$ | $0.381774918341317461$ | $4.63 \times 10^{-5}$ |
| `poisson-5p-d5` | $0.82612$ | $0.24909$ | $0.03068$ | $0.04150$ | $0.06911$ | $0.381712559100913810$ | $1.09 \times 10^{-4}$ |

## symmetric unimodal lower bound

Let $f:[-1,1]\to[0,1]$ be even and nonincreasing on $[0,1]$, with $\int_{-1}^1 f = 1$. For a uniform level $Y\in[0,1]$, the superlevel set $\{x : f(x)\ge Y\}$ is (up to null sets) a symmetric interval $[-R,R]$ with $R\in[0,1]$ and $\mathbb{E}[R] = \frac{1}{2}$. For two independent draws $R, R'$ and shift $s \ge 0$, the intersection length of $[-r,r]$ and $[-t+s,t+s]$ is $I(r,t;s) = (r+t-s)_+ - (|r-t|-s)_+$. Hence

$$
R_f(s) = \mathbb{E}\bigl[I(R,1;s) - I(R,R';s)\bigr].
$$

Rounding $R$ and $R'$ independently and barycentrically to the grid $\{0, 1/n, \dots, 1\}$ ($n=96$) preserves $\mathbb{E}[\tilde{R}] = \frac{1}{2}$, leaves $I(\cdot,1;m/n)$ exact, moves $-(r+t-m/n)_+$ in the favourable direction by convexity, and changes $\sum_{m=0}^{2n}\lambda_m (|r-t|-m/n)_+$ by at most $\max(2\lambda_0,\lambda_1,\dots,\lambda_n)/(4n)$. [symmetric-unimodal-lower.json](../certificates/closed-forms/symmetric-unimodal-lower.json) stores integer lag weights $\lambda_m$, integer mean multipliers, and an integer Gram factor $G$ (whose expectation is $\|\mathbb{E}[G(\tilde{R})]\|^2 \ge 0$). Checking all $\binom{97}{2}+97$ grid pairs in exact integer arithmetic yields grid bound $3818880681745351/10^{16}$ minus transfer cost $128321683/(1.92\times 10^{12})$. That difference establishes

$$
V(f) \ge \frac{5727318509469589}{15000000000000000} > 0.38182123396463926
$$

unconditionally for every symmetric unimodal admissible profile.

## verification methodology

[verify.py](../certificates/closed-forms/verify.py) refuses Python optimized mode (`-O`) before reading inputs and verifies every entry directly from its fixed parameters without any search or optimizer:

1. **Exact symmetric unimodal lower bound (pure stdlib).** Uses exact Python integer and `Fraction` arithmetic on `symmetric-unimodal-lower.json`.
2. **Exact algebraic / piecewise polynomial profiles (pure stdlib).** For `quad-0`, `cubic-cont-0`, `zt-lin-4-5`, `zt-lin-5-6-rat`, and `zt-lin-5-6-opt`, `verify.py` derives each polynomial segment of $R_f(s)$ directly by exact bivariate polynomial integration over rational intervals (`IvQ`, zero floating point; $\sqrt{4110}$ enclosed to $10^{-35}$ via integer `isqrt`), maximizes over all segments on $[0,1+a]$ with exact rational interval branch-and-bound, and cross-checks against independent 8-point Gauss-Legendre integration of the overlap definition.
3. **Zero-tailed cosines and Poisson wave-packets (`python-flint` Arb, 40 decimal digits).**
   - For `poisson` profiles, `verify.py` truncates $W(\theta)$ at $K=80$ with exact rational coefficients and uniform tail bound $\|r_K\|_\infty \le \varepsilon_K = |\lambda|\frac{7}{4}2^{-(7+K)} < 10^{-27}$. This yields explicit analytic bounds on both value and derivative residuals, $|R_f(s) - R_{f_K}(s)| \le 2a\,\varepsilon_K(3+\varepsilon_K)$ and $|R'_f(s) - R'_{f_K}(s)| \le \varepsilon_K\bigl(4 + 2a M_1 + 2\pi(K+2)\bigr)$, where $M_1 = \frac{\pi}{a}\sum_{j=1}^{K} j|a_j|$. Both error balls are added to the Arb interval evaluations of $R_f$ and $R'_f$.
   - It proves $0 < f(x) < 1$ on all of $[-a,a]$ by Arb branch-and-bound over an exact rational partition of $[0,1]$.
   - It maximizes $R_f(s)$ over all $s\in[0,1+a]$ using the exact elementary trigonometric overlap formula on $[0,1-a]$, $[1-a,2a]$, and $[2a,1+a]$ with Arb mean-value bounds and derivative monotonicity pruning (all interval splits use exact `Fraction` endpoints and hulls use native `arb.union`).
   - It independently cross-checks the overlap at $s\in\{0, 1-a, s_{\text{peak}}\}$ via direct pole-safe Arb quadrature (`acb.integral`) on the original rational-trigonometric or cosine definition of $f(x)$ (max discrepancy $< 10^{-12}$).
4. **Fractional power profiles (`python-flint` Arb).** `verify.py` checks $\int f = 1$ and $0 \le f(a) \le f(0) \le 1$ in exact `Fraction` arithmetic, derives the exact total-variation Lipschitz bound $|R_f(s_2)-R_f(s_1)| \le \|g\|_\infty\operatorname{TV}_{\mathbb{R}}(f)|s_2-s_1| \le 2c|s_2-s_1|$, and runs Lipschitz branch-and-bound over $[0,1+a]$ using analyticity-safe `acb.integral` (guarding branch cuts with `w.real > 0` and substituting $x = \text{end} \pm d t^{p_d}$ at singular endpoints), cross-checked against exact $R_f(0)$ and independent composite Gauss-Legendre quadrature.
5. **Negative controls.** `--negative-controls` verifies that Python `-O`, corrupted unimodal lag weights, and box or mass violations in polynomial, Poisson, and power profiles are rejected.

## replay

Standard-library checks verify the symmetric unimodal lower bound, all 5 algebraic and piecewise polynomial entries, SHA-256 digests, and negative controls in under one second with Python 3.10+ and no external packages:

```sh
bash certificates/closed-forms/replay.sh stdlib
```

Full replay verifies all 13 closed forms, the symmetric unimodal certificate, and all 7 negative controls in about 16 seconds on one core (requires `python-flint`) and checks a byte-identical match against [receipt.json](../certificates/closed-forms/receipt.json):

```sh
bash certificates/closed-forms/replay.sh all
```

Set `PYTHON` to select an interpreter (for example `PYTHON=/path/to/python`).

## attribution and scope

Credit Don for this supplement, verifier, figure, and symmetric unimodal certificate; AI tools assisted with search, analysis, and certificate preparation. Don constructed these closed-form profiles independently from scratch without reusing step heights from Samar, Kirschenman, Hallllllll, or Atris Labs. For the continuous formulation and earlier step-function bounds, credit Swinnerton-Dyer, [Haugland (1996)](https://doi.org/10.1006/jnth.1996.0064), [Haugland (2016)](https://arxiv.org/html/1609.08000v1), and [White (2022)](https://arxiv.org/html/2201.05704v1). Don makes no priority claim. See [LICENSE](../LICENSE) and [docs/license-audit.md](license-audit.md).
