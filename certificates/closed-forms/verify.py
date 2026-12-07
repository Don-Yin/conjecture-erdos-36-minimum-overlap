#!/usr/bin/env python3
"""Fixed-data all-real-axis verifier for Erdős #36 closed-form upper bounds
and the accompanying symmetric unimodal lower bound certificate.

Refuses Python optimized mode (-O) before reading any inputs.

Modes:
  default (full):      verifies symmetric-unimodal-lower.json (pure stdlib) and all
                       13 entries in champions.json (exact rational polynomial arithmetic
                       plus python-flint Arb ball arithmetic).
  --stdlib-only:       verifies symmetric-unimodal-lower.json and all 5 algebraic /
                       piecewise-polynomial entries using only the Python standard library.
  --negative-controls: additionally verifies that corrupted certificates and -O are rejected.
"""

import sys

if not __debug__:
    sys.stderr.write("optimized mode (-O) is refused before reading inputs\n")
    sys.exit(1)

import argparse
import copy
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
DEFAULT_CHAMPIONS = HERE / "champions.json"
DEFAULT_UNIMODAL = HERE / "symmetric-unimodal-lower.json"
DEFAULT_RECEIPT = HERE / "receipt.json"


# =====================================================================
# Shared formatting and exact rational helpers (pure Python stdlib)
# =====================================================================


def _fmt_int_dec(val: int, digits: int) -> str:
    scale = 10**digits
    sgn = "-" if val < 0 else ""
    av = abs(val)
    return f"{sgn}{av // scale}.{av % scale:0{digits}d}"


def frac_lo_str(x: Fraction, digits: int = 18) -> str:
    scale = 10**digits
    val = (x.numerator * scale) // x.denominator
    assert Fraction(val, scale) <= x < Fraction(val + 1, scale)
    return _fmt_int_dec(val, digits)


def frac_hi_str(x: Fraction, digits: int = 18) -> str:
    scale = 10**digits
    num = x.numerator * scale
    den = x.denominator
    val = -((-num) // den)
    assert Fraction(val - 1, scale) < x <= Fraction(val, scale)
    return _fmt_int_dec(val, digits)


def sqrt_ivq(n: int, prec: int = 10**35) -> "IvQ":
    """Rigorous rational interval [lo, hi] enclosing sqrt(n) for nonnegative integer n."""
    assert isinstance(n, int) and n >= 0
    k = math.isqrt(n * prec * prec)
    lo = Fraction(k, prec)
    hi = Fraction(k + 1, prec)
    assert lo * lo <= n <= hi * hi
    return IvQ(lo, hi)


class IvQ:
    """Exact rational interval [lo, hi] with Fraction endpoints (zero floating point)."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction | None = None):
        if hi is None:
            hi = lo
        assert isinstance(lo, Fraction) and isinstance(hi, Fraction) and lo <= hi
        self.lo = lo
        self.hi = hi

    @staticmethod
    def wrap(x) -> "IvQ":
        if isinstance(x, IvQ):
            return x
        if isinstance(x, (int, Fraction)):
            fr = Fraction(x)
            return IvQ(fr, fr)
        raise TypeError(f"unsupported IvQ operand: {type(x)}")

    def __add__(self, other) -> "IvQ":
        o = IvQ.wrap(other)
        return IvQ(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other) -> "IvQ":
        return self.__add__(other)

    def __sub__(self, other) -> "IvQ":
        o = IvQ.wrap(other)
        return IvQ(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other) -> "IvQ":
        return IvQ.wrap(other).__sub__(self)

    def __neg__(self) -> "IvQ":
        return IvQ(-self.hi, -self.lo)

    def __mul__(self, other) -> "IvQ":
        o = IvQ.wrap(other)
        prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IvQ(min(prods), max(prods))

    def __rmul__(self, other) -> "IvQ":
        return self.__mul__(other)

    def __truediv__(self, other) -> "IvQ":
        o = IvQ.wrap(other)
        assert o.lo > 0 or o.hi < 0, "division by interval containing zero"
        return self * IvQ(Fraction(1) / o.hi, Fraction(1) / o.lo)


def poly_add(p: list[IvQ], q: list[IvQ], sign: int = 1) -> list[IvQ]:
    n = max(len(p), len(q))
    zero = IvQ(Fraction(0))
    return [
        (p[i] if i < len(p) else zero) + (q[i] if i < len(q) else zero) * Fraction(sign)
        for i in range(n)
    ]


def poly_sub(p: list[IvQ], q: list[IvQ]) -> list[IvQ]:
    return poly_add(p, q, sign=-1)


def poly_mul(p: list[IvQ], q: list[IvQ]) -> list[IvQ]:
    if not p or not q:
        return [IvQ(Fraction(0))]
    out = [IvQ(Fraction(0))] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = out[i + j] + a * b
    return out


def poly_scale(p: list[IvQ], c: IvQ) -> list[IvQ]:
    return [a * c for a in p]


def poly_pow(p: list[IvQ], e: int) -> list[IvQ]:
    res = [IvQ(Fraction(1))]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_diff(p: list[IvQ]) -> list[IvQ]:
    if len(p) <= 1:
        return [IvQ(Fraction(0))]
    return [p[i] * Fraction(i) for i in range(1, len(p))]


def poly_eval_iv(p: list[IvQ], x: IvQ) -> IvQ:
    acc = IvQ(Fraction(0))
    for coeff in reversed(p):
        acc = acc * x + coeff
    return acc


def poly_is_exact(p: list[IvQ]) -> bool:
    return all(c.lo == c.hi for c in p)


def biv_mul(p: dict[tuple[int, int], IvQ], q: dict[tuple[int, int], IvQ]) -> dict[tuple[int, int], IvQ]:
    out: dict[tuple[int, int], IvQ] = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out[key] + c1 * c2 if key in out else c1 * c2
    return out


def biv_sub(p: dict[tuple[int, int], IvQ], q: dict[tuple[int, int], IvQ]) -> dict[tuple[int, int], IvQ]:
    out = dict(p)
    for key, c in q.items():
        out[key] = out[key] - c if key in out else -c
    return out


def univ_to_biv_x(p: list[IvQ]) -> dict[tuple[int, int], IvQ]:
    return {(i, 0): c for i, c in enumerate(p)}


def univ_to_biv_x_minus_s(p: list[IvQ]) -> dict[tuple[int, int], IvQ]:
    """Expand p(x - s) into bivariate monomials sum c_{i,j} x^i s^j."""
    out: dict[tuple[int, int], IvQ] = {}
    for deg, coeff in enumerate(p):
        for k in range(deg + 1):
            binom = math.comb(deg, k) * ((-1) ** (deg - k))
            key = (k, deg - k)
            term = coeff * Fraction(binom)
            out[key] = out[key] + term if key in out else term
    return out


def biv_integrate_x(
    p: dict[tuple[int, int], IvQ], lo_s: list[IvQ], hi_s: list[IvQ]
) -> list[IvQ]:
    """Integrate sum c_{i,j} x^i s^j with respect to x from lo_s(s) to hi_s(s)."""
    acc = [IvQ(Fraction(0))]
    for (i, j), coeff in p.items():
        diff_pow = poly_sub(poly_pow(hi_s, i + 1), poly_pow(lo_s, i + 1))
        shifted = [IvQ(Fraction(0))] * j + diff_pow
        acc = poly_add(acc, poly_scale(shifted, coeff * Fraction(1, i + 1)))
    return acc


_GL8_X = (
    -0.9602898564975362,
    -0.7966664774136267,
    -0.525532409916329,
    -0.18343464249564984,
    0.18343464249564984,
    0.525532409916329,
    0.7966664774136267,
    0.9602898564975362,
)
_GL8_W = (
    0.10122853629037652,
    0.22238103445337445,
    0.31370664587788716,
    0.3626837833783618,
    0.3626837833783618,
    0.31370664587788716,
    0.22238103445337445,
    0.10122853629037652,
)


def gl8_overlap(f_fn, a_cut: float, s_val: float, n_panels: int = 8) -> float:
    """Independent pure-Python composite 8-point Gauss-Legendre integration of R(s)."""
    raw_pts = [-a_cut, 0.0, a_cut, s_val - a_cut, s_val, s_val + a_cut]
    pts = sorted(set([s_val - 1.0, 1.0] + [p for p in raw_pts if s_val - 1.0 < p < 1.0]))
    tot = 0.0
    for idx in range(len(pts) - 1):
        L, R = pts[idx], pts[idx + 1]
        if R - L < 1e-15 or abs(0.5 * (L + R)) > a_cut:
            continue
        step = (R - L) / n_panels
        for p_idx in range(n_panels):
            a_p = L + p_idx * step
            mid = a_p + 0.5 * step
            half = 0.5 * step
            acc = 0.0
            for xi, wi in zip(_GL8_X, _GL8_W, strict=True):
                t = mid + half * xi
                acc += wi * f_fn(t) * (1.0 - f_fn(t - s_val))
            tot += acc * half
    return tot


def _even_piecewise_conv(
    fn: list[IvQ], fp: list[IvQ], r_fn: dict[tuple[int, int], IvQ], r_fp: dict[tuple[int, int], IvQ], a_v: Fraction
) -> tuple[list[IvQ], list[IvQ]]:
    """Exact polynomial pieces of int_{s-a}^a f(x) r(x-s) dx on s in [0, a] and [a, 2a]."""
    b_fn = univ_to_biv_x(fn)
    b_fp = univ_to_biv_x(fp)
    seg1 = poly_add(
        poly_add(
            biv_integrate_x(biv_mul(b_fn, r_fn), [IvQ(-a_v), IvQ(Fraction(1))], [IvQ(Fraction(0))]),
            biv_integrate_x(biv_mul(b_fp, r_fn), [IvQ(Fraction(0))], [IvQ(Fraction(0)), IvQ(Fraction(1))]),
        ),
        biv_integrate_x(biv_mul(b_fp, r_fp), [IvQ(Fraction(0)), IvQ(Fraction(1))], [IvQ(a_v)]),
    )
    seg2 = biv_integrate_x(biv_mul(b_fp, r_fn), [IvQ(-a_v), IvQ(Fraction(1))], [IvQ(a_v)])
    return seg1, seg2


def maximize_piecewise_poly_ivq(
    segments: list[tuple[list[IvQ], Fraction, Fraction]], tol: Fraction = Fraction(1, 10**21)
) -> tuple[Fraction, Fraction, Fraction]:
    """Rigorous exact-rational branch-and-bound maximizing a piecewise polynomial on [0, 1+a].

    Returns (best_lo, max_hi, s_peak_est) with exact Fraction endpoints.
    """
    best_lo = Fraction(-1)
    best_s = Fraction(0)
    work: list[tuple[list[IvQ], list[IvQ], Fraction, Fraction]] = []
    for poly, lo, hi in segments:
        assert lo <= hi
        dpoly = poly_diff(poly)
        for pt in (lo, (lo + hi) / 2, hi):
            v = poly_eval_iv(poly, IvQ(pt))
            if v.lo > best_lo:
                best_lo = v.lo
                best_s = pt
        if lo < hi:
            n_init = 16
            for k in range(n_init):
                a_k = lo + (hi - lo) * k / n_init
                b_k = lo + (hi - lo) * (k + 1) / n_init
                work.append((poly, dpoly, a_k, b_k))

    max_hi = best_lo
    while work:
        poly, dpoly, lo, hi = work.pop()
        mid = (lo + hi) / 2
        rad = (hi - lo) / 2
        r_mid = poly_eval_iv(poly, IvQ(mid))
        if r_mid.lo > best_lo:
            best_lo = r_mid.lo
            best_s = mid
        iv = IvQ(lo, hi)
        dr_iv = poly_eval_iv(dpoly, iv)
        # Monotonicity pruning: exact endpoint evaluation with zero tolerance loss.
        if dr_iv.lo >= 0 or dr_iv.hi <= 0:
            ep = hi if dr_iv.lo >= 0 else lo
            r_ep = poly_eval_iv(poly, IvQ(ep))
            if r_ep.lo > best_lo:
                best_lo = r_ep.lo
                best_s = ep
            if r_ep.hi > max_hi:
                max_hi = r_ep.hi
            continue
        r_dir = poly_eval_iv(poly, iv)
        r_mv = r_mid + dr_iv * IvQ(-rad, rad)
        ub = min(r_dir.hi, r_mv.hi)
        if ub <= best_lo + tol:
            if ub > max_hi:
                max_hi = ub
            continue
        if (hi - lo) < Fraction(1, 2**80):
            if ub > max_hi:
                max_hi = ub
            continue
        work.append((poly, dpoly, lo, mid))
        work.append((poly, dpoly, mid, hi))
    assert best_lo <= max_hi
    return best_lo, max_hi, best_s


# =====================================================================
# 1. Exact symmetric unimodal lower bound verifier (pure stdlib)
# =====================================================================


def _interval_overlap_int(a: int, b: int, k: int) -> int:
    return max(0, a + b - k) - max(0, abs(a - b) - k)


def verify_symmetric_unimodal(data: dict) -> dict:
    """Verify the exact-integer symmetric unimodal lower bound certificate.

    Proves unconditionally that every even admissible profile f on [-1, 1] that is
    nonincreasing on [0, 1] satisfies V(f) >= bound.
    """
    if data.get("type") != "radius":
        raise ValueError(f"expected radius certificate, got {data.get('type')!r}")
    n = data["n"]
    den = data["multiplier_den"]
    g = data["gram_den"]
    lam = data["lag_weights"]
    gram = data["gram"]
    beta = data["mean"]
    pot = data["mean_row"]

    if not all(type(t) is int and t > 0 for t in (n, den, g)):
        raise ValueError("nonpositive size or denominator in unimodal certificate")
    if not (
        isinstance(lam, list)
        and len(lam) == 2 * n + 1
        and all(type(x) is int and x >= 0 for x in lam)
        and sum(lam) == den
    ):
        raise ValueError("invalid lag weights in unimodal certificate")
    if not (
        isinstance(gram, list)
        and len(gram) == n + 1
        and all(isinstance(row, list) and len(row) == len(gram[0]) and all(type(v) is int for v in row) for row in gram)
    ):
        raise ValueError("invalid Gram factor in unimodal certificate")
    if not (type(beta) is int and isinstance(pot, list) and len(pot) == n + 1 and all(type(v) is int for v in pot)):
        raise ValueError("invalid mean multiplier in unimodal certificate")

    lp = [(s, w) for s, w in enumerate(lam) if w]
    z = [2 * i - n for i in range(n + 1)]
    least = None
    crit = None
    for i in range(n + 1):
        gi = gram[i]
        for k in range(i, n + 1):
            inner = sum(
                w * (_interval_overlap_int(i, n, s) + _interval_overlap_int(k, n, s) - 2 * _interval_overlap_int(i, k, s))
                for s, w in lp
            )
            value = 2 * inner + beta * (z[i] + z[k]) + pot[i] * z[k] + pot[k] * z[i]
            dot = sum(a * b for a, b in zip(gi, gram[k], strict=True))
            score = value * (g * g) - 4 * n * den * dot
            if least is None or score < least:
                least = score
                crit = [i, k]

    assert least is not None and crit is not None
    node = Fraction(least, 4 * n * den * g * g)
    penalty = Fraction(max(2 * lam[0], *lam[1 : n + 1]), 4 * n * den)
    bound = node - penalty
    return {
        "class": "symmetric unimodal (even, nonincreasing on [0, 1])",
        "n": n,
        "critical_nodes": crit,
        "grid_exact": str(node),
        "transfer_cost_exact": str(penalty),
        "bound_exact": str(bound),
        "bound_floor18": frac_lo_str(bound, 18),
    }


# =====================================================================
# 2. Pure-stdlib exact certifiers for algebraic / piecewise-polynomial forms
# =====================================================================


def certify_poly0(entry: dict) -> dict:
    # f(x) = (3/4)(1 - x^2) on [-1, 1]
    f_poly = [IvQ(Fraction(3, 4)), IvQ(Fraction(0)), IvQ(Fraction(-3, 4))]
    area = biv_integrate_x(univ_to_biv_x(f_poly), [IvQ(Fraction(-1))], [IvQ(Fraction(1))])
    assert len(area) == 1 and area[0].lo == area[0].hi == Fraction(1)
    assert poly_eval_iv(f_poly, IvQ(Fraction(0))).lo == Fraction(3, 4)
    assert poly_eval_iv(f_poly, IvQ(Fraction(1))).lo == Fraction(0)

    one_biv = {(0, 0): IvQ(Fraction(1))}
    integrand = biv_mul(univ_to_biv_x(f_poly), biv_sub(one_biv, univ_to_biv_x_minus_s(f_poly)))
    R_poly = biv_integrate_x(integrand, [IvQ(Fraction(-1)), IvQ(Fraction(1))], [IvQ(Fraction(1))])
    dR = poly_diff(R_poly)
    assert [c.lo for c in dR] == [Fraction(0), Fraction(0), Fraction(-3, 8), Fraction(0), Fraction(3, 32)]
    assert poly_is_exact(R_poly)

    peak = poly_eval_iv(R_poly, IvQ(Fraction(0))).lo
    assert peak == Fraction(2, 5)
    lo_q, hi_q, _ = maximize_piecewise_poly_ivq([(R_poly, Fraction(0), Fraction(2))], tol=Fraction(1, 10**24))
    assert lo_q == hi_q == Fraction(2, 5)

    f_num = lambda t: 0.75 * (1.0 - t * t) if abs(t) <= 1.0 else 0.0
    max_err = max(
        abs(float(poly_eval_iv(R_poly, IvQ(Fraction(sv))).lo) - gl8_overlap(f_num, 1.0, float(sv)))
        for sv in (Fraction(0), Fraction(1, 2), Fraction(6, 5))
    )
    assert max_err < 1e-12
    return {
        "id": entry["id"],
        "dof": entry["dof"],
        "method": "exact-rational-polynomial",
        "peak_exact": str(peak),
        "peak_lower18": frac_lo_str(peak),
        "peak_upper18": frac_hi_str(peak),
        "s_peak": "0",
        "box_range": ["0", "3/4"],
        "quad_check_max_err": max_err,
    }


def certify_odd_cubic(entry: dict) -> dict:
    c_val = Fraction(entry["c"])
    if not (Fraction(0) <= c_val < Fraction(1, 2)):
        raise ValueError(f"odd-cubic parameter c={c_val} violates monotonicity/box condition 0 <= c < 1/2")
    # f_+(x) = 1/2 - u/2 + c*(u - u^3) with u = 2x - 1
    u_poly = [IvQ(Fraction(-1)), IvQ(Fraction(2))]
    u3_poly = poly_pow(u_poly, 3)
    fp = poly_add(
        poly_sub([IvQ(Fraction(1, 2))], poly_scale(u_poly, IvQ(Fraction(1, 2)))),
        poly_scale(poly_sub(u_poly, u3_poly), IvQ(c_val)),
    )
    fn = [fp[i] * Fraction((-1) ** i) for i in range(len(fp))]

    half_area = biv_integrate_x(univ_to_biv_x(fp), [IvQ(Fraction(0))], [IvQ(Fraction(1))])
    assert len(half_area) == 1 and half_area[0].lo == half_area[0].hi == Fraction(1, 2)
    # df/du = -1/2 + c(1 - 3u^2) <= -1/2 + c < 0 on u in [-1, 1], with f(0)=1, f(1)=0.
    assert poly_eval_iv(fp, IvQ(Fraction(0))).lo == Fraction(1)
    assert poly_eval_iv(fp, IvQ(Fraction(1))).lo == Fraction(0)

    one_biv = {(0, 0): IvQ(Fraction(1))}
    g_fn = biv_sub(one_biv, univ_to_biv_x_minus_s(fn))
    g_fp = biv_sub(one_biv, univ_to_biv_x_minus_s(fp))
    R01, R12 = _even_piecewise_conv(fn, fp, g_fn, g_fp, Fraction(1))
    assert poly_is_exact(R01) and poly_is_exact(R12)

    lo_q, hi_q, s_est = maximize_piecewise_poly_ivq(
        [(R01, Fraction(0), Fraction(1)), (R12, Fraction(1), Fraction(2))], tol=Fraction(1, 10**23)
    )
    assert hi_q - lo_q < Fraction(1, 10**20)

    def f_num(t: float) -> float:
        if abs(t) > 1.0:
            return 0.0
        u = 2.0 * abs(t) - 1.0
        return 0.5 - 0.5 * u + float(c_val) * (u - u**3)

    max_err = 0.0
    for sv in (Fraction(0), s_est, Fraction(13, 10)):
        seg = R01 if sv <= 1 else R12
        val = float(poly_eval_iv(seg, IvQ(sv)).lo)
        max_err = max(max_err, abs(val - gl8_overlap(f_num, 1.0, float(sv))))
    assert max_err < 1e-12
    return {
        "id": entry["id"],
        "dof": entry["dof"],
        "method": "exact-rational-polynomial",
        "peak_lower18": frac_lo_str(lo_q),
        "peak_upper18": frac_hi_str(hi_q),
        "s_peak": f"{float(s_est):.12f}",
        "box_range": ["0", "1"],
        "quad_check_max_err": max_err,
    }


def certify_zt_linear(entry: dict) -> dict:
    a_v = Fraction(entry["a"])
    if not (Fraction(1, 2) < a_v < Fraction(1)):
        raise ValueError(f"zt-linear expects 1/2 < a < 1, got {a_v}")
    if entry["kind"] == "zt-linear":
        b_iv = IvQ(Fraction(entry["b"]))
        exact_sqrt_mode = False
    else:
        assert a_v == Fraction(5, 6), "zt-linear-sqrt formula is pinned to a = 5/6"
        s4110 = sqrt_ivq(4110, 10**35)
        b_iv = (s4110 * Fraction(3) - Fraction(48)) * Fraction(1, 205)
        exact_sqrt_mode = True

    c_iv = IvQ(Fraction(1, 2) / a_v) + b_iv * (a_v * Fraction(1, 2))
    # Area check: 2 * (c*a - b*a^2/2) == 1 identically.
    f0_iv = c_iv
    fa_iv = c_iv - b_iv * a_v
    if not (b_iv.lo >= 0 and fa_iv.lo >= 0 and f0_iv.hi <= 1):
        raise ValueError(f"zt-linear box/monotonicity check failed: f(a) in [{fa_iv.lo}, {fa_iv.hi}], f(0) in [{f0_iv.lo}, {f0_iv.hi}]")

    fp = [c_iv, -b_iv]
    fn = [c_iv, b_iv]
    area = poly_add(
        biv_integrate_x(univ_to_biv_x(fn), [IvQ(-a_v)], [IvQ(Fraction(0))]),
        biv_integrate_x(univ_to_biv_x(fp), [IvQ(Fraction(0))], [IvQ(a_v)]),
    )
    assert len(area) == 1 and area[0].lo <= 1 <= area[0].hi and (area[0].hi - area[0].lo) < Fraction(1, 10**30)

    # A(s) pieces:
    A1 = [IvQ(Fraction(1))]
    A2 = poly_sub(
        [IvQ(Fraction(1))],
        biv_integrate_x(univ_to_biv_x(fn), [IvQ(-a_v)], [IvQ(Fraction(-1)), IvQ(Fraction(1))]),
    )
    A3 = biv_integrate_x(univ_to_biv_x(fp), [IvQ(Fraction(-1)), IvQ(Fraction(1))], [IvQ(a_v)])
    # B(s) pieces:
    B1, B2 = _even_piecewise_conv(fn, fp, univ_to_biv_x_minus_s(fn), univ_to_biv_x_minus_s(fp), a_v)

    segs = [
        (poly_sub(A1, B1), Fraction(0), 1 - a_v),
        (poly_sub(A2, B1), 1 - a_v, a_v),
        (poly_sub(A2, B2), a_v, Fraction(1)),
        (poly_sub(A3, B2), Fraction(1), 2 * a_v),
        (A3, 2 * a_v, 1 + a_v),
    ]
    lo_q, hi_q, s_est = maximize_piecewise_poly_ivq(segs, tol=Fraction(1, 10**23))

    if not exact_sqrt_mode:
        # Verify exact peak at kink s = 1 - a matches the global branch-and-bound bound!
        kink_val = poly_eval_iv(segs[0][0], IvQ(1 - a_v))
        assert kink_val.lo == kink_val.hi
        peak_exact = kink_val.lo
        assert lo_q == hi_q == peak_exact
        peak_str = str(peak_exact)
        s_peak_str = str(1 - a_v)
    else:
        # Exact closed-form algebraic value at s = 1/6: 2548567/6051600 - 218*sqrt(4110)/378225
        exact_iv = IvQ(Fraction(2548567, 6051600)) - sqrt_ivq(4110, 10**35) * Fraction(218, 378225)
        kink_val = poly_eval_iv(segs[0][0], IvQ(1 - a_v))
        assert kink_val.lo <= exact_iv.hi and exact_iv.lo <= kink_val.hi
        assert lo_q <= exact_iv.hi and exact_iv.lo <= hi_q
        assert hi_q - lo_q < Fraction(1, 10**20)
        peak_str = "2548567/6051600 - 218*sqrt(4110)/378225"
        s_peak_str = "1/6"

    c_flt = float(c_iv.lo)
    b_flt = float(b_iv.lo)
    f_num = lambda t: (c_flt - b_flt * abs(t)) if abs(t) <= float(a_v) else 0.0
    max_err = max(
        abs(float(poly_eval_iv(segs[0][0], IvQ(1 - a_v)).lo) - gl8_overlap(f_num, float(a_v), float(1 - a_v))),
        abs(float(poly_eval_iv(segs[1][0], IvQ(Fraction(1, 2))).lo) - gl8_overlap(f_num, float(a_v), 0.5)),
        abs(float(poly_eval_iv(segs[2][0], IvQ(Fraction(9, 10))).lo) - gl8_overlap(f_num, float(a_v), 0.9)),
    )
    assert max_err < 1e-12
    return {
        "id": entry["id"],
        "dof": entry["dof"],
        "method": "exact-rational-piecewise-cubic",
        "peak_exact": peak_str,
        "peak_lower18": frac_lo_str(lo_q),
        "peak_upper18": frac_hi_str(hi_q),
        "s_peak": s_peak_str,
        "box_range": [f"{float(fa_iv.lo):.6f}", f"{float(f0_iv.hi):.6f}"],
        "quad_check_max_err": max_err,
    }


# =====================================================================
# 3. Rigorous Arb certifiers for zero-tailed cosines, Poisson wave-packets,
#    and fractional-power profiles (requires only python-flint)
# =====================================================================


def _load_flint():
    import flint

    flint.ctx.dps = 40
    return flint, flint.arb, flint.acb


def _frac_to_arb(arb, fr: Fraction):
    return arb(fr.numerator) / arb(fr.denominator)


def _arb_lo_str(arb, x, digits: int = 18) -> str:
    assert x.is_finite()
    scale = 10**digits
    d = Decimal(x.lower().str(30, radius=False))
    val = int((d * scale).to_integral_value(rounding=ROUND_FLOOR))
    while not (arb(val) / arb(scale) <= x.lower()):
        val -= 1
    while arb(val + 1) / arb(scale) <= x.lower():
        val += 1
    assert arb(val) / arb(scale) <= x.lower()
    assert not (arb(val + 1) / arb(scale) <= x.lower())
    return _fmt_int_dec(val, digits)


def _arb_hi_str(arb, x, digits: int = 18) -> str:
    assert x.is_finite()
    scale = 10**digits
    d = Decimal(x.upper().str(30, radius=False))
    val = int((d * scale).to_integral_value(rounding=ROUND_CEILING))
    while not (arb(val) / arb(scale) >= x.upper()):
        val += 1
    while arb(val - 1) / arb(scale) >= x.upper():
        val -= 1
    assert arb(val) / arb(scale) >= x.upper()
    assert not (arb(val - 1) / arb(scale) >= x.upper())
    return _fmt_int_dec(val, digits)


def _sym_err_ball(arb, rad):
    """Exact symmetric Arb ball enclosing [-rad.upper(), +rad.upper()] with zero float64."""
    return (-rad).union(rad)


def poisson_exact_coeffs(
    a1_f: Fraction, a2_f: Fraction, a3_f: Fraction, lam_f: Fraction, K: int = 80
) -> tuple[list[Fraction], Fraction]:
    """Exact Fraction Fourier cosine coefficients up to K plus sup-norm tail bound eps_K."""
    amps = [Fraction(0)] * K
    amps[0] += a1_f
    amps[1] += a2_f
    amps[2] += a3_f
    # W(th) = (6 cos 7th + cos 8th - cos 9th)/(5 + 4 cos th) = -7/512 + sum_{k>=1} w_k cos(k th)
    amps[7] += lam_f * Fraction(-1, 2)
    for k in range(1, 8):
        amps[k - 1] += lam_f * Fraction(7, 4) * (Fraction(-1, 2) ** (7 - k))
    for k in range(1, K + 1):
        amps[k - 1] += lam_f * Fraction(7, 4) * (Fraction(-1, 2) ** (7 + k))
    eps_K = abs(lam_f) * Fraction(7, 4) * (Fraction(1, 2) ** (7 + K))
    return amps, eps_K


def _arb_cos_box_check(arb, a_arb, amps_arb, f_tail_arb):
    """Rigorous Arb branch-and-bound over exact Fraction partition of [0, 1] proving 0 < f < 1."""
    pi = arb.pi()
    c0 = arb(1) / (2 * a_arb)
    m = len(amps_arb)
    tail_ball = _sym_err_ball(arb, f_tail_arb)
    stack = [(Fraction(0), Fraction(1))]
    min_lo = arb(1)
    max_hi = arb(0)
    steps = 0
    while stack:
        lo_f, hi_f = stack.pop()
        steps += 1
        u = _frac_to_arb(arb, lo_f).union(_frac_to_arb(arb, hi_f))
        val = c0 + tail_ball
        for j in range(m):
            val += amps_arb[j] * ((j + 1) * pi * u).cos()
        assert val.is_finite(), f"non-finite Arb box enclosure on [{lo_f}, {hi_f}]"
        if val > 0 and val < 1:
            if val.lower() < min_lo:
                min_lo = val.lower()
            if val.upper() > max_hi:
                max_hi = val.upper()
            continue
        if (hi_f - lo_f) < Fraction(1, 2**40):
            raise ValueError(f"Box check failed on [{lo_f}, {hi_f}]: val={val}")
        mid_f = (lo_f + hi_f) / 2
        stack.append((lo_f, mid_f))
        stack.append((mid_f, hi_f))
    assert min_lo > 0 and max_hi < 1
    return float(min_lo), float(max_hi), steps


def _build_zt_cos_arb_eval(arb, a_arb, amps_arb, tail_R_arb, tail_dR_arb):
    """Exact Arb evaluator for R(s) and R'(s) on [0, 1+a], including rigorous tail balls."""
    pi = arb.pi()
    m = len(amps_arb)
    alpha = [amps_arb[p] ** 2 / 2 for p in range(m)]
    gamma = []
    for p_i in range(m):
        p = p_i + 1
        g = -(amps_arb[p_i] ** 2) / (2 * p)
        for q_i in range(m):
            if q_i == p_i:
                continue
            q = q_i + 1
            sgn = -1 if (p + q) % 2 == 1 else 1
            g += 2 * p * amps_arb[p_i] * amps_arb[q_i] * sgn / (q * q - p * p)
        gamma.append(g)
    lin_c = [(-1 if (j + 1) % 2 == 1 else 1) * amps_arb[j] / (j + 1) for j in range(m)]
    a_div_j = [amps_arb[j] / (j + 1) for j in range(m)]
    err_R = _sym_err_ball(arb, tail_R_arb)
    err_dR = _sym_err_ball(arb, tail_dR_arb)

    def eval_R_and_dR(s_iv, reg: int):
        if reg == 0:
            A, dA = arb(1), arb(0)
        else:
            u0 = (s_iv - 1) / a_arb
            A = (1 - u0) / 2
            dA = -arb(1) / (2 * a_arb)
            for j in range(m):
                ang = (j + 1) * pi * u0
                A -= (a_arb / pi) * a_div_j[j] * ang.sin()
                dA -= amps_arb[j] * ang.cos()
        if reg == 2:
            B, dB = arb(0), arb(0)
        else:
            t = s_iv / a_arb
            sum_lin, d_lin_dt = arb(0), arb(0)
            sum_ac, d_ac_dt = arb(0), arb(0)
            sum_gs, d_gs_dt = arb(0), arb(0)
            for j in range(m):
                p = j + 1
                ang = p * pi * t
                s_ang, c_ang = ang.sin(), ang.cos()
                sum_lin += lin_c[j] * s_ang
                d_lin_dt += p * pi * lin_c[j] * c_ang
                sum_ac += alpha[j] * c_ang
                d_ac_dt -= p * pi * alpha[j] * s_ang
                sum_gs += gamma[j] * s_ang
                d_gs_dt += p * pi * gamma[j] * c_ang
            B = (2 - t) / (4 * a_arb) - sum_lin / pi + a_arb * ((2 - t) * sum_ac + sum_gs / pi)
            dB_dt = -arb(1) / (4 * a_arb) - d_lin_dt / pi + a_arb * (-sum_ac + (2 - t) * d_ac_dt + d_gs_dt / pi)
            dB = dB_dt / a_arb
        return (A - B) + err_R, (dA - dB) + err_dR

    return eval_R_and_dR


def _arb_direct_trig_overlap(arb, acb, f_acb, a_f: Fraction, s_f: Fraction):
    """Independent rigorous Arb quadrature of int_{s-1}^1 f(x)(1 - f(x-s)) dx directly from f."""
    raw = [-a_f, Fraction(0), a_f, s_f - a_f, s_f, s_f + a_f]
    pts = sorted(set([s_f - 1, Fraction(1)] + [p for p in raw if s_f - 1 < p < 1]))
    sv_c = acb(_frac_to_arb(arb, s_f))
    tot = arb(0)
    for idx in range(len(pts) - 1):
        Lf, Rf = pts[idx], pts[idx + 1]
        mid_f = (Lf + Rf) / 2
        if abs(mid_f) > a_f:
            continue
        in_shifted = abs(mid_f - s_f) < a_f

        def ig(z, analytic, _in=in_shifted):
            f1 = f_acb(z, analytic)
            if _in:
                f2 = f_acb(z - sv_c, analytic)
                return f1 * (acb(1) - f2)
            return f1

        val = acb.integral(ig, acb(_frac_to_arb(arb, Lf)), acb(_frac_to_arb(arb, Rf)), rel_tol=1e-16, abs_tol=1e-16)
        tot += val.real
    return tot


def certify_trig_entry(entry: dict) -> dict:
    _, arb, acb = _load_flint()
    pi = arb.pi()
    a_f = Fraction(entry["a"])
    if not (Fraction(1, 2) < a_f < Fraction(1)):
        raise ValueError(f"trig entry expects 1/2 < a < 1, got {a_f}")
    a_arb = _frac_to_arb(arb, a_f)
    pi_div_a_c = acb(pi / a_arb)

    if entry["kind"] == "zt-cos":
        amps_f = [Fraction(z) for z in entry["amps"]]
        K = len(amps_f)
        eps_K = Fraction(0)
        amps_arb = [_frac_to_arb(arb, z) for z in amps_f]
        c0_c = acb(arb(1) / (2 * a_arb))
        amps_c = [acb(v) for v in amps_arb]

        def f_acb(z, analytic):
            th = pi_div_a_c * z
            acc = c0_c
            for j, cj in enumerate(amps_c):
                acc += cj * ((j + 1) * th).cos()
            return acc

    else:
        a1_f = Fraction(entry["a1"])
        a2_f = Fraction(entry["a2"])
        a3_f = Fraction(entry["a3"])
        lam_f = Fraction(entry["lam"])
        K = 80
        amps_f, eps_K = poisson_exact_coeffs(a1_f, a2_f, a3_f, lam_f, K=K)
        amps_arb = [_frac_to_arb(arb, z) for z in amps_f]
        c_f = Fraction(1, 2) / a_f + Fraction(7, 512) * lam_f
        c_c = acb(_frac_to_arb(arb, c_f))
        a1_c, a2_c, a3_c, lam_c = (acb(_frac_to_arb(arb, v)) for v in (a1_f, a2_f, a3_f, lam_f))

        def f_acb(z, analytic):
            th = pi_div_a_c * z
            denom = acb(5) + acb(4) * th.cos()
            if analytic and not (abs(denom).lower() > 0):
                return acb("nan")
            num = acb(6) * (7 * th).cos() + (8 * th).cos() - (9 * th).cos()
            return c_c + a1_c * th.cos() + a2_c * (2 * th).cos() + a3_c * (3 * th).cos() + lam_c * num / denom

    f_tail_arb = _frac_to_arb(arb, eps_K)
    # Exact value & derivative truncation bounds:
    # |R_f - R_{f_K}| <= 2a * eps_K * (3 + eps_K)
    # |R'_f - R'_{f_K}| <= eps_K * (4 + 2a * M1 + 2*pi*(K + 2)), M1 = (pi/a) * sum_{j=1}^K j |a_j|
    R_tail_arb = 2 * a_arb * f_tail_arb * (3 + f_tail_arb)
    M1_arb = (pi / a_arb) * sum((j + 1) * abs(amps_arb[j]) for j in range(len(amps_arb)))
    dR_tail_arb = f_tail_arb * (4 + 2 * a_arb * M1_arb + 2 * pi * (K + 2))

    # Step 1: Rigorous Arb box check 0 < f(x) < 1 on all of [-a, a].
    f_min, f_max, box_steps = _arb_cos_box_check(arb, a_arb, amps_arb, f_tail_arb)

    # Step 2: Rigorous Arb branch-and-bound over exact Fraction partition of [0, 1+a].
    eval_fn = _build_zt_cos_arb_eval(arb, a_arb, amps_arb, R_tail_arb, dR_tail_arb)
    reg_bounds = [
        (Fraction(0), 1 - a_f, 0),
        (1 - a_f, 2 * a_f, 1),
        (2 * a_f, 1 + a_f, 2),
    ]
    best_lo = arb(0)
    best_s_f = Fraction(0)
    for lo_f, hi_f, reg in reg_bounds:
        n_samp = 300 if reg == 1 else 60
        for k in range(n_samp + 1):
            pt_f = lo_f + (hi_f - lo_f) * k / n_samp
            rv, _ = eval_fn(_frac_to_arb(arb, pt_f), reg)
            if rv.lower() > best_lo:
                best_lo = rv.lower()
                best_s_f = pt_f

    tol = arb(1) / arb(10**12)
    stack = []
    for lo_f, hi_f, reg in reg_bounds:
        n_init = 200 if reg == 1 else 40
        for k in range(n_init):
            stack.append((lo_f + (hi_f - lo_f) * k / n_init, lo_f + (hi_f - lo_f) * (k + 1) / n_init, reg))
    max_hi = best_lo
    bb_steps = 0
    while stack:
        lo_f, hi_f, reg = stack.pop()
        bb_steps += 1
        mid_f = (lo_f + hi_f) / 2
        rad_a = _frac_to_arb(arb, (hi_f - lo_f) / 2)
        r_mid, _ = eval_fn(_frac_to_arb(arb, mid_f), reg)
        assert r_mid.is_finite(), f"non-finite Arb midpoint value on [{lo_f}, {hi_f}]"
        if r_mid.lower() > best_lo:
            best_lo = r_mid.lower()
            best_s_f = mid_f
        s_iv = _frac_to_arb(arb, lo_f).union(_frac_to_arb(arb, hi_f))
        r_dir, dr_iv = eval_fn(s_iv, reg)
        r_mv = r_mid + dr_iv * _sym_err_ball(arb, rad_a)
        assert r_dir.is_finite() and r_mv.is_finite(), f"non-finite Arb enclosure on [{lo_f}, {hi_f}]"
        ub = min(r_dir.upper(), r_mv.upper())
        if ub <= best_lo + tol:
            if ub > max_hi:
                max_hi = ub
            continue
        if dr_iv > 0 or dr_iv < 0:
            ep_f = hi_f if dr_iv > 0 else lo_f
            r_ep, _ = eval_fn(_frac_to_arb(arb, ep_f), reg)
            if r_ep.lower() > best_lo:
                best_lo = r_ep.lower()
                best_s_f = ep_f
            if r_ep.upper() > max_hi:
                max_hi = r_ep.upper()
            continue
        if (hi_f - lo_f) < Fraction(1, 2**44):
            if ub > max_hi:
                max_hi = ub
            continue
        stack.append((lo_f, mid_f, reg))
        stack.append((mid_f, hi_f, reg))

    assert max_hi >= best_lo and (max_hi - best_lo) < arb(1) / arb(10**10)

    # Step 3: Independent direct Arb quadrature on the original closed-form f(x).
    max_q_err = 0.0
    for sf in (Fraction(0), 1 - a_f, best_s_f):
        reg_t = 0 if sf <= 1 - a_f else (1 if sf <= 2 * a_f else 2)
        rv_formula, _ = eval_fn(_frac_to_arb(arb, sf), reg_t)
        rv_direct = _arb_direct_trig_overlap(arb, acb, f_acb, a_f, sf)
        diff_ball = abs(rv_formula - rv_direct)
        assert diff_ball < arb(1) / arb(10**12), f"Direct Arb quadrature mismatch on {entry['id']} at s={sf}: {diff_ball}"
        max_q_err = max(max_q_err, float(diff_ball.upper()))

    return {
        "id": entry["id"],
        "dof": entry["dof"],
        "method": "arb-bnb-exact-trig" + ("-with-tail-bound" if entry["kind"] == "poisson" else ""),
        "peak_lower18": _arb_lo_str(arb, best_lo),
        "peak_upper18": _arb_hi_str(arb, max_hi),
        "envelope_width": float((max_hi - best_lo).upper()),
        "s_peak": f"{float(best_s_f):.10f}",
        "box_range_certified": [round(f_min, 6), round(f_max, 6)],
        "box_steps": box_steps,
        "bnb_steps": bb_steps,
        "quad_check_max_err": max_q_err,
    }


def certify_power_zt(entry: dict) -> dict:
    _, arb, acb = _load_flint()
    a_f = Fraction(entry["a"])
    c_f = Fraction(entry["c"])
    bs_f = Fraction(entry["b_scale"])
    pn, pd = entry["p_num"], entry["p_den"]
    tol = _frac_to_arb(arb, Fraction(entry["target_margin"]))
    if not (Fraction(0) < a_f <= Fraction(1) and pn > 0 and pd > 0):
        raise ValueError("invalid power-zt domain or exponent")
    # Verify exact area = 1 and 0 <= f(a) <= f(0) <= 1.
    if 2 * (c_f * a_f - bs_f * a_f * Fraction(pd, pn + pd)) != 1:
        raise ValueError("power-zt area != 1")
    if not (Fraction(0) <= c_f - bs_f <= c_f <= Fraction(1)):
        raise ValueError("power-zt box condition violated")

    a_arb = _frac_to_arb(arb, a_f)
    c_arb = _frac_to_arb(arb, c_f)
    p_arb = arb(pn) / arb(pd)
    b_arb = _frac_to_arb(arb, bs_f) / (a_arb**p_arb)
    # Exact total-variation Lipschitz bound: |R(s2) - R(s1)| <= ||g||_inf * TV(f) * |s2 - s1| <= 2*c*|s2 - s1|.
    L_lip = 2 * c_arb

    def arb_R_point(sf: Fraction):
        sv = _frac_to_arb(arb, sf)
        if sf >= 1 + a_f:
            return arb(0)
        lo1_f = max(-a_f, sf - 1)

        def ad(t):
            if t >= 0:
                return c_arb * t - b_arb * (t ** (p_arb + 1)) / (p_arb + 1)
            return c_arb * t + b_arb * ((-t) ** (p_arb + 1)) / (p_arb + 1)

        A = ad(a_arb) - ad(_frac_to_arb(arb, lo1_f))
        if sf >= 2 * a_f:
            return A
        cuts_f = sorted(set([sf - a_f, a_f] + [q for q in (Fraction(0), sf) if sf - a_f < q < a_f]))
        B = arb(0)
        for idx in range(len(cuts_f) - 1):
            Lf, Rf = cuts_f[idx], cuts_f[idx + 1]
            Mf = (Lf + Rf) / 2
            for subLf, subRf, at_left in ((Lf, Mf, True), (Mf, Rf, False)):
                endf = subLf if at_left else subRf
                df = subRf - subLf
                d_a = _frac_to_arb(arb, df)
                end_a = _frac_to_arb(arb, endf)
                sgn1 = 1 if (subLf + subRf) >= 0 else -1
                sgn2 = 1 if (subLf + subRf - 2 * sf) >= 0 else -1
                z1 = endf == 0
                z2 = endf == sf

                def ig(t, analytic, _da=d_a, _ea=end_a, _al=at_left, _s1=sgn1, _s2=sgn2, _z1=z1, _z2=z2):
                    ut = acb(_da) * (t**pd)
                    xv = acb(_ea) + ut if _al else acb(_ea) - ut
                    if _z1:
                        p1 = acb(_da**p_arb) * (t**pn)
                    else:
                        w1 = acb(_s1) * xv
                        if analytic and not (w1.real > 0):
                            return acb("nan")
                        p1 = w1 ** acb(p_arb)
                    if _z2:
                        p2 = acb(_da**p_arb) * (t**pn)
                    else:
                        w2 = acb(_s2) * (xv - acb(sv))
                        if analytic and not (w2.real > 0):
                            return acb("nan")
                        p2 = w2 ** acb(p_arb)
                    return (acb(c_arb) - acb(b_arb) * p1) * (acb(c_arb) - acb(b_arb) * p2) * acb(pd * _da) * (t ** (pd - 1))

                B += acb.integral(ig, acb(0), acb(1), rel_tol=1e-18, abs_tol=1e-18).real
        return A - B

    r0_exact = 1 - 2 * a_f * (
        c_f**2 - 2 * c_f * bs_f * Fraction(pd, pn + pd) + bs_f**2 * Fraction(pd, 2 * pn + pd)
    )
    r0_arb = arb_R_point(Fraction(0))
    assert abs(r0_arb - _frac_to_arb(arb, r0_exact)) < arb(1) / arb(10**16)

    seed_pts = (Fraction(4839, 10000),) if a_f == 1 else (Fraction(1, 5), Fraction(5564, 10000))
    best_lo = r0_arb.lower()
    best_s = Fraction(0)
    for sp_f in seed_pts:
        rv = arb_R_point(sp_f)
        if rv.lower() > best_lo:
            best_lo = rv.lower()
            best_s = sp_f

    end_f = 1 + a_f
    n_init = 24
    stack = [(end_f * k / n_init, end_f * (k + 1) / n_init) for k in range(n_init)]
    max_hi = best_lo
    evals = 0
    while stack:
        lo_f, hi_f = stack.pop()
        mid_f = (lo_f + hi_f) / 2
        rad_a = _frac_to_arb(arb, (hi_f - lo_f) / 2)
        rv = arb_R_point(mid_f)
        assert rv.is_finite(), f"non-finite Arb power integral at s={mid_f}"
        evals += 1
        if rv.lower() > best_lo:
            best_lo = rv.lower()
            best_s = mid_f
        ub = (rv + L_lip * rad_a).upper()
        if ub <= best_lo + tol:
            if ub > max_hi:
                max_hi = ub
            continue
        if (hi_f - lo_f) < Fraction(1, 2**22):
            if ub > max_hi:
                max_hi = ub
            continue
        stack.append((lo_f, mid_f))
        stack.append((mid_f, hi_f))

    # Independent pure-Python composite Gauss-Legendre check at s = 0 and s = best_s.
    f_num = lambda t: (float(c_f) - float(bs_f) * ((abs(t) / float(a_f)) ** (pn / pd))) if abs(t) <= float(a_f) else 0.0
    q_err = max(abs(float(arb_R_point(sf)) - gl8_overlap(f_num, float(a_f), float(sf), n_panels=64)) for sf in (Fraction(0), best_s))
    assert q_err < 1e-6, f"Gauss-Legendre cross-check mismatch on {entry['id']}: {q_err}"

    return {
        "id": entry["id"],
        "dof": entry["dof"],
        "method": "arb-analyticity-safe-lipschitz-bnb",
        "lipschitz_exact": str(2 * c_f),
        "peak_lower18": _arb_lo_str(arb, best_lo),
        "peak_upper18": _arb_hi_str(arb, max_hi),
        "envelope_width": float((max_hi - best_lo).upper()),
        "s_peak": f"{float(best_s):.10f}",
        "box_range": [str(c_f - bs_f), str(c_f)],
        "R0_exact": str(r0_exact),
        "arb_evals": evals,
        "quad_check_max_err": q_err,
    }


# =====================================================================
# 4. Negative controls (corrupted inputs and Python -O refusal)
# =====================================================================


def run_negative_controls(unimodal_data: dict, champions_data: dict, stdlib_only: bool) -> dict:
    checks = {}

    # 1. Python -O must be refused before reading any input.
    proc = subprocess.run(
        [sys.executable, "-OB", str(Path(__file__).resolve()), "--stdlib-only"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode != 0 and "refused" in proc.stderr.lower(), f"-O was not refused: {proc.returncode} {proc.stderr!r}"
    checks["python_O_refused"] = True

    # 2. Corrupted symmetric-unimodal weight sum must be rejected.
    bad_uni = copy.deepcopy(unimodal_data)
    bad_uni["lag_weights"][0] += 1
    try:
        verify_symmetric_unimodal(bad_uni)
    except ValueError:
        checks["unimodal_weight_sum_rejected"] = True
    else:
        raise AssertionError("corrupted unimodal weight sum was accepted")

    # 3. Negative lag weight in unimodal certificate must be rejected.
    bad_uni2 = copy.deepcopy(unimodal_data)
    bad_uni2["lag_weights"][0] -= 1
    bad_uni2["lag_weights"][1] += 1
    try:
        verify_symmetric_unimodal(bad_uni2)
    except ValueError:
        checks["unimodal_negative_weight_rejected"] = True
    else:
        raise AssertionError("negative unimodal lag weight was accepted")

    # 4. Corrupted odd-cubic parameter leaving [0, 1] must be rejected.
    bad_cubic = {"id": "bad-cubic", "kind": "odd-cubic", "dof": 0, "c": "3/5"}
    try:
        certify_odd_cubic(bad_cubic)
    except ValueError:
        checks["odd_cubic_box_violation_rejected"] = True
    else:
        raise AssertionError("corrupted odd-cubic was accepted")

    # 5. Corrupted zt-linear slope violating f(0) <= 1 must be rejected.
    bad_lin = {"id": "bad-lin", "kind": "zt-linear", "dof": 0, "a": "4/5", "b": "1"}
    try:
        certify_zt_linear(bad_lin)
    except ValueError:
        checks["zt_linear_box_violation_rejected"] = True
    else:
        raise AssertionError("corrupted zt-linear was accepted")

    if not stdlib_only:
        # 6. Corrupted Poisson wave-packet violating f <= 1 must be rejected by Arb box check.
        p5 = copy.deepcopy(next(e for e in champions_data["entries"] if e["id"] == "poisson-5p-d3"))
        p5["a1"] = "400/1000"
        try:
            certify_trig_entry(p5)
        except ValueError:
            checks["poisson_box_violation_rejected"] = True
        else:
            raise AssertionError("corrupted Poisson wave-packet was accepted")

        # 7. Corrupted power-zt violating integral = 1 must be rejected.
        pz = copy.deepcopy(next(e for e in champions_data["entries"] if e["id"] == "power-zt-0"))
        pz["b_scale"] = "1/2"
        try:
            certify_power_zt(pz)
        except ValueError:
            checks["power_zt_area_violation_rejected"] = True
        else:
            raise AssertionError("corrupted power-zt was accepted")

    return checks


# =====================================================================
# 5. Driver
# =====================================================================


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--champions", type=Path, default=DEFAULT_CHAMPIONS)
    ap.add_argument("--unimodal", type=Path, default=DEFAULT_UNIMODAL)
    ap.add_argument("--stdlib-only", action="store_true", help="Run only pure-stdlib exact checks")
    ap.add_argument("--negative-controls", action="store_true", help="Also run corrupted-input and -O refusal checks")
    ap.add_argument("--write-receipt", type=Path, default=None, help="Write deterministic JSON receipt to this path")
    ap.add_argument("--check-receipt", type=Path, default=None, help="Assert exact match with a committed JSON receipt")
    args = ap.parse_args()

    uni_bytes = args.unimodal.read_bytes()
    uni_sha = hashlib.sha256(uni_bytes).hexdigest()
    uni_data = json.loads(uni_bytes)
    uni_res = verify_symmetric_unimodal(uni_data)

    champ_bytes = args.champions.read_bytes()
    champ_sha = hashlib.sha256(champ_bytes).hexdigest()
    champ_data = json.loads(champ_bytes)

    bench = champ_data["public_benchmarks"]
    uni_exact = Fraction(uni_res["bound_exact"])
    assert uni_exact == Fraction(bench["symmetric_unimodal_lower_exact"])
    assert uni_exact > Fraction(38182123396463926, 10**17)
    print(f"OK symmetric-unimodal-lower | n={uni_res['n']} | exact={uni_res['bound_exact']} (> {uni_res['bound_floor18']})")

    stdlib_kinds = {"poly-0", "odd-cubic", "zt-linear", "zt-linear-sqrt"}
    results = []
    for entry in champ_data["entries"]:
        kind = entry["kind"]
        if args.stdlib_only and kind not in stdlib_kinds:
            continue
        if kind == "poly-0":
            res = certify_poly0(entry)
        elif kind == "odd-cubic":
            res = certify_odd_cubic(entry)
        elif kind in ("zt-linear", "zt-linear-sqrt"):
            res = certify_zt_linear(entry)
        elif kind in ("zt-cos", "poisson"):
            res = certify_trig_entry(entry)
        elif kind == "power-zt":
            res = certify_power_zt(entry)
        else:
            raise ValueError(f"unknown entry kind: {kind!r}")

        up_q = Fraction(res["peak_upper18"])
        lo_q = Fraction(res["peak_lower18"])
        assert lo_q <= up_q
        assert lo_q > Fraction(bench["repo_computational_upper_ceil18"]), f"{entry['id']} unexpectedly below repo upper bound"

        if entry["id"] != "quad-0":
            assert up_q < Fraction(bench["tent_sqrt6_exact"]), f"{entry['id']} failed to beat 7/18"
        if entry["id"] in ("poisson-4p-d4", "poisson-5p-d3", "poisson-5p-d5", "zt-cos-10", "zt-cos-16"):
            assert up_q < uni_exact, f"{entry['id']} failed to beat symmetric unimodal barrier"
            assert up_q < Fraction(bench["haugland_1996_21step_approx"]), f"{entry['id']} failed to beat Haugland 1996"
        if entry["id"] in ("zt-cos-10", "zt-cos-16"):
            assert up_q < Fraction(bench["haugland_2016_15step_upper"]), f"{entry['id']} failed to beat Haugland 2016 15-step"

        res["desc"] = entry["desc"]
        results.append(res)
        print(f"OK {res['id']:16s} | dof={res['dof']:2d} | [{res['peak_lower18']}, {res['peak_upper18']}] | {res['method']}")

    receipt = {
        "status": "UPPER BOUNDS ONLY for C (exact constant unknown); certified all-real-axis peaks plus exact symmetric unimodal lower bound",
        "mode": "stdlib-only" if args.stdlib_only else "full",
        "sha256": {
            "champions.json": champ_sha,
            "symmetric-unimodal-lower.json": uni_sha,
        },
        "public_benchmarks": bench,
        "symmetric_unimodal_lower": uni_res,
        "n_certified": len(results),
        "results": results,
    }

    if args.negative_controls:
        neg = run_negative_controls(uni_data, champ_data, args.stdlib_only)
        print(f"OK negative-controls | {len(neg)} checks passed")

    rendered = json.dumps(receipt, indent=2) + "\n"
    if args.write_receipt is not None:
        args.write_receipt.write_text(rendered, encoding="utf-8")
        print(f"Wrote receipt to {args.write_receipt}")

    if args.check_receipt is not None:
        committed = json.loads(args.check_receipt.read_text(encoding="utf-8"))
        if args.stdlib_only:
            assert committed["sha256"] == receipt["sha256"], "input SHA-256 mismatch vs committed receipt"
            assert committed["symmetric_unimodal_lower"] == receipt["symmetric_unimodal_lower"], "unimodal mismatch vs receipt"
            by_id = {r["id"]: r for r in committed["results"]}
            for r in receipt["results"]:
                assert by_id[r["id"]] == r, f"stdlib entry {r['id']} differs from committed receipt"
            print(f"OK receipt-check (stdlib subset matched {args.check_receipt.name})")
        else:
            committed_text = args.check_receipt.read_text(encoding="utf-8")
            assert rendered == committed_text, f"full receipt differs from {args.check_receipt}"
            print(f"OK receipt-check (byte-identical to {args.check_receipt.name})")


if __name__ == "__main__":
    main()
