"""Rigorous replay of leaf certificates that use a pointwise multiplier d(x) >= 0 of phi(x)^2 <= 1.

Everything is done for the CONTINUOUS problem: there is no lattice in x.  Ball arithmetic (python-flint / Arb).

Statement when VERIFIED is printed: for every measurable f:[-1,1]->[0,1] with integral 1,
    H := sup_s int f(x) (1 - f(x-s)) dx  >=  target
(with undecided boxes: a profile with H <= target has its pinned moments in one of the undecided boxes).

Notation.  phi = 2f-1 (|phi| <= 1, int phi = 0), t_n = n omega, S_n = 2 sin(t_n)/t_n,
E_n = int phi cos(t_n x), O_n = int phi sin(t_n x), M = overlap curve (0 <= M <= H on [-2,2], zero outside).

 (1) product formula:  int M = 1,  int M cos(t s) ds = (S^2 - E^2 - O^2)/4,  int M sin(t s) ds = S O / 2.
 (2) test function q(s) = kappa + sum_n alpha_n cos(t_n s) + beta_n sin(t_n s), alpha_n of ANY sign:
         H int_{-2}^{2} q^+  >=  int q M = kappa + sum_n alpha_n (S_n^2 - E_n^2 - O_n^2)/4 + beta_n S_n O_n / 2.
 (3) two non-negative quantities are subtracted (boxes E_n in [lE_n,uE_n], O_n in [lO_n,uO_n]; muE_n, muO_n >= 0;
     d even, piecewise constant, d > 0):
         (1/4) int d (1 - phi^2) >= 0,        -(1/4) muE_n (E_n - lE_n)(E_n - uE_n) >= 0   (same for O_n).
     With DE_n = alpha_n - muE_n, DO_n = alpha_n - muO_n this gives
         int q M >= kappa + sum alpha_n S_n^2/4 - (1/4) int d + (1/4) sum (muE_n lE_n uE_n + muO_n lO_n uO_n)
                    + (1/4) [ int d phi^2 - sum DE_n E_n^2 - sum DO_n O_n^2 ]
                    - (1/4) sum (muE_n (lE_n+uE_n) E_n + muO_n (lO_n+uO_n) O_n) + (1/2) sum beta_n S_n O_n .
 (4) LEMMA (weighted Bessel inequality with a tangent).  Let b_1..b_K be bounded functions, m_i = int phi b_i,
     G_ij = int b_i b_j / d, Delta a real symmetric matrix and R = G - G Delta G.  If R is positive semidefinite, then
     for every phi in L2 and every real vector w
         int d phi^2 - m^T Delta m  >=  2 m^T (w - Delta G w) - w^T R w .
     Proof.  Let psi = (u.b)/d be the orthogonal projection of phi on span{b_i/d} in L2 with weight d.  Then
     m = G u (orthogonality) and int d phi^2 >= int d psi^2 = u^T G u, so the left side is >= u^T R u
     >= 2 u^T R w - w^T R w, and u^T R w = (G u)^T (w - Delta G w).   QED
     It is applied to b = (cos(t_n x) - lam_n)_n and (sin(t_n x))_n, lam_n = (int cos(t_n x)/d) / (int 1/d); the
     moments are E_n, O_n because int phi = 0.  d is even, so G = diag(GE, GO) and R = diag(RE, RO).
     G is a finite sum of closed-form integrals over the cells of d.  w = F what with the rational matrices F stored
     in the certificate (any F gives a valid inequality).  Result: [ ... ] >= 2 epsE.E + 2 epsO.O - tE - tO with
         epsE = wE - DE (GE wE),   tE = wE.(GE wE) - (GE wE).DE (GE wE)     (same for the odd block).
 (5) what is left is int phi rr with a trigonometric polynomial rr; for real tau, nuE_n, nuO_n
         int phi rr >= - || r ||_{L1[-1,1]} + sum_n min(nuE_n lE_n, nuE_n uE_n) + min(nuO_n lO_n, nuO_n uO_n),
         r(x) = -tau - c_lam + sum_n A_n cos(t_n x) + B_n sin(t_n x),
         A_n = epsE_n/2 - muE_n (lE_n+uE_n)/4 - nuE_n,   B_n = epsO_n/2 + beta_n S_n/2 - muO_n (lO_n+uO_n)/4 - nuO_n,
     where c_lam = (1/2) sum_n epsE_n lam_n is only a convenient shift of the free constant tau (any constant is
     allowed because int phi = 0): with it the huge coefficients of the tangent cancel at the level of functions,
     (1/2) sum_n epsE_n (cos(t_n x) - lam_n) = d psi / 2 - (1/2) sum_n DE_n u_n (cos(t_n x) - lam_n),  u = GE wE.
 (6) the leaf is accepted when   c0 + m - U_r - target * U_q > 0   with rigorous U_r >= ||r||_1, U_q >= int q^+.

Positive semidefiniteness of RE, RO: LDL^T without pivoting in ball arithmetic; every pivot must be a ball that is
strictly positive (then every real symmetric matrix inside the entry balls is positive definite).

Integrals of |g| and g^+ for a trigonometric polynomial g whose coefficients may be huge (the tangent of (4) is a
moderate function on [-1,1] written in an ill-conditioned basis): adaptive bisection with Taylor models.  On
[m-h, m+h]:  g(m+u) = sum_{j<=J} c_j u^j + rho, |rho| <= remc h^{J+1}, c_j = g^(j)(m)/j! evaluated in ball arithmetic,
remc = sum_n t_n^{J+1} (|A_n|+|B_n|)/(J+1)!.  If |c_0| > sum_{j>=1} |c_j| h^j + remc h^{J+1} the sign is constant and
the Taylor polynomial is integrated exactly; otherwise bisect.

Leaves without the key "d" are certificates of the earlier diagonal chain (keys ap, a, epsE, epsO, see
../hierarchy/verify_multi.py); they are replayed here with the same integrator.

Tree: every internal node stores the split coordinate, children are exact halves.  Root: (E_1, O_1) in [0,2]^2 by
reflection and colour swap, every other pinned pair in [-2,2]^2 (valid because |phi| <= 1 on a set of length 2).

usage: verify_mult.py certificate.json [--negative-controls | --controls-only] [--quiet] [--part=k/n]
       --part=k/n replays the leaves whose running index is k mod n (the tree structure is always walked in full);
       the statement holds once all n parts have printed PART VERIFIED for the same sha256.
"""
import hashlib
import json
import sys
import time
from fractions import Fraction

from flint import acb, acb_poly, arb, arb_mat, ctx, fmpq, fmpq_mat

PREC_GRAM = 1024      # Gram matrices, positive definiteness, tangent
PREC_INT = 448        # integrals
ORDER_R = 26          # Taylor order for r (coefficients can be large)
ORDER_Q = 10          # Taylor order for q


def q2arb(fr):
    return arb(fmpq(fr.numerator, fr.denominator))


class Trig:
    """g(x) = c + sum_n A_n cos(t_n x) + B_n sin(t_n x),  t_n = n omega;  A, B: lists of arb."""

    def __init__(self, omega, c, A, B, order):
        self.omega = fmpq(omega.numerator, omega.denominator)
        N = len(A)
        tn = [arb(self.omega * (n + 1)) for n in range(N)]
        cur = [acb(A[n], -B[n]) for n in range(N)]          # g = c + Re sum cur_n z^n,  z = exp(i omega x)
        self.c = c
        self.order = order
        self.polys = []
        for j in range(order + 1):
            # g^(j)(x)/j! = Re sum_n (i t_n)^j / j!  (A_n - i B_n) z^n   (+ c for j = 0)
            self.polys.append(acb_poly([acb(0)] + cur))
            cur = [cur[n] * acb(0, tn[n]) / (j + 1) for n in range(N)]
        remc = arb(0)
        for z in cur:                                      # |g^(J+1)|/(J+1)! <= sum_n t_n^(J+1) (|A_n|+|B_n|)/(J+1)!
            remc += abs(z.real) + abs(z.imag)
        self.remc = remc

    def taylor(self, mid):
        z = acb(0, arb(self.omega * mid)).exp()
        cs = [p(z).real for p in self.polys]
        cs[0] = cs[0] + self.c
        return cs

    def value(self, x):
        z = acb(0, arb(self.omega * fmpq(x.numerator, x.denominator))).exp()
        return self.c + self.polys[0](z).real

    def upper(self, a, b, positive_part=False, pieces=64, maxdepth=70, eta=None):
        """rigorous upper bound of int_a^b |g| (or of int_a^b g^+); a, b rational.  Returns (bound, number of pieces)."""
        eta = arb(10) ** (-14) if eta is None else eta
        a = fmpq(a.numerator, a.denominator)
        b = fmpq(b.numerator, b.denominator)
        step = (b - a) / pieces
        stack = [(a + step * i, a + step * (i + 1), 0) for i in range(pieces)]
        total = arb(0)
        npieces = 0
        J = self.order
        zero = arb(0)
        while stack:
            lo, hi, depth = stack.pop()
            mid = (lo + hi) / 2
            h = arb((hi - lo) / 2)
            cs = self.taylor(mid)
            hp = [arb(1)]
            for j in range(J + 1):
                hp.append(hp[-1] * h)
            rem = self.remc * hp[J + 1]
            dev = rem
            for j in range(1, J + 1):
                dev += abs(cs[j]) * hp[j]
            g0 = cs[0]
            if g0 > dev or -g0 > dev:
                npieces += 1
                if g0 > dev or not positive_part:
                    integral = arb(0)
                    for j in range(0, J + 1, 2):
                        integral += cs[j] * hp[j + 1] / (j + 1)
                    integral = 2 * integral
                    if g0 > dev:
                        total += integral + 2 * h * rem
                    else:
                        total += -integral + 2 * h * rem
            elif depth >= maxdepth or (abs(g0) + dev) < eta:
                npieces += 1
                if positive_part:
                    total += (2 * h) * (g0 + dev).max(zero)
                else:
                    total += (2 * h) * (abs(g0) + dev)
            else:
                stack.append((lo, mid, depth + 1))
                stack.append((mid, hi, depth + 1))
        return total, npieces


def is_pd(M):
    """LDL^T without pivoting on the lower triangle of the ball matrix M; True iff every pivot is certainly > 0."""
    n = M.nrows()
    L = [[None] * n for _ in range(n)]
    D = [None] * n
    smallest = None
    for j in range(n):
        dj = M[j, j]
        for k in range(j):
            dj = dj - L[j][k] * L[j][k] * D[k]
        if not (dj > 0):
            return False, (j, dj)
        D[j] = dj
        if smallest is None or bool(dj < smallest):
            smallest = dj
        for i in range(j + 1, n):
            v = M[i, j]
            for k in range(j):
                v = v - L[i][k] * L[j][k] * D[k]
            L[i][j] = v / dj
    return True, smallest


class Geometry:
    """cell Gram matrices of (1, cos(t_n x))_n and (sin(t_n x))_n over the cells of [0,1] (times 2: both halves)."""

    def __init__(self, N, omega, edges):
        self.N, self.omega = N, omega
        self.edges = edges
        if not (edges[0] == 0 and edges[-1] == 1 and all(a < b for a, b in zip(edges, edges[1:]))):
            raise ValueError('cell edges must increase from 0 to 1')
        self.h = [b - a for a, b in zip(edges, edges[1:])]
        old = ctx.prec
        ctx.prec = PREC_GRAM
        self.cellE, self.cellO = [], []
        sins = {}

        def sin_at(k, e):
            key = (k, e)
            if key not in sins:
                sins[key] = (q2arb(omega * k) * q2arb(e)).sin()
            return sins[key]

        for a, b in zip(edges, edges[1:]):
            Ik = [q2arb(b - a)] + [(sin_at(k, b) - sin_at(k, a)) / q2arb(omega * k) for k in range(1, 2 * N + 1)]
            GE = arb_mat(N + 1, N + 1)
            GO = arb_mat(N, N)
            for m in range(N + 1):
                for n in range(m, N + 1):
                    v = Ik[n - m] + Ik[n + m]              # 2 * int_cell cos(t_m x) cos(t_n x) dx
                    GE[m, n] = v
                    GE[n, m] = v
                    if m >= 1:
                        s = Ik[n - m] - Ik[n + m]          # 2 * int_cell sin(t_m x) sin(t_n x) dx
                        GO[m - 1, n - 1] = s
                        GO[n - 1, m - 1] = s
            self.cellE.append(GE)
            self.cellO.append(GO)
        ctx.prec = old

    def gram(self, d):
        """weighted Gram matrices for the even weight 1/d: (GE with the constant eliminated, N x N), GO, integral of d."""
        N = self.N
        GE = arb_mat(N + 1, N + 1)
        GO = arb_mat(N, N)
        cost = Fraction(0)
        for c, dc in enumerate(d):
            if dc <= 0:
                raise ValueError('d must be positive on every cell')
            s = q2arb(1 / dc)
            GE = GE + self.cellE[c] * s
            GO = GO + self.cellO[c] * s
            cost += 2 * self.h[c] * dc
        Gt = arb_mat(N, N)
        g00 = GE[0, 0]
        for m in range(N):
            for n in range(m, N):
                v = GE[m + 1, n + 1] - GE[0, m + 1] * GE[0, n + 1] / g00
                Gt[m, n] = v
                Gt[n, m] = v
        lam = [GE[0, n + 1] / g00 for n in range(N)]       # weighted means of cos(t_n x)
        return Gt, GO, cost, lam


def tangent_block(G, Delta, w):
    """R = G - G Delta G positive definite?  eps = w - Delta G w,  t = w.(G w) - (G w).Delta (G w)."""
    n = G.nrows()
    Dm = arb_mat(n, n)
    for i in range(n):
        Dm[i, i] = q2arb(Delta[i])
    R = G - G * Dm * G
    ok, info = is_pd(R)
    if not ok:
        return False, info, None, None
    wv = arb_mat(n, 1, [q2arb(z) for z in w])
    u = G * wv
    eps = [q2arb(w[i]) - q2arb(Delta[i]) * u[i, 0] for i in range(n)]
    t = arb(0)
    for i in range(n):
        t += q2arb(w[i]) * u[i, 0] - u[i, 0] * q2arb(Delta[i]) * u[i, 0]
    return True, info, eps, t


def frac_list(v, n=None):
    out = [Fraction(z) for z in v]
    if n is not None and len(out) != n:
        raise ValueError('shape')
    return out


def check_leaf(cert, boxes, env):
    """boxes: dict mode -> (lE,uE,lO,uO) Fractions for the branched modes.  Returns (ok, margin or reason)."""
    N, omega, target, Sn = env['N'], env['omega'], env['target'], env['Sn']
    triv = (Fraction(-2), Fraction(2), Fraction(-2), Fraction(2))
    bx = [boxes.get(k + 1, triv) for k in range(N)]
    if any(not (b[0] <= b[1] and b[2] <= b[3]) for b in bx):
        return False, 'bad box'
    try:
        kappa, tau = Fraction(cert['kappa']), Fraction(cert['tau'])
        beta = frac_list(cert['beta'], N)
        nuE, nuO = frac_list(cert['nuE'], N), frac_list(cert['nuO'], N)
        if 'd' in cert:
            alpha = frac_list(cert['alpha'], N)
            muE, muO = frac_list(cert['muE'], N), frac_list(cert['muO'], N)
            d = frac_list(cert['d'], len(env['geo'].h))
            whE, whO = frac_list(cert['wE'], N), frac_list(cert['wO'], N)
        else:
            ap, a = frac_list(cert['ap'], N), frac_list(cert['a'], N)
            epsE, epsO = frac_list(cert['epsE'], N), frac_list(cert['epsO'], N)
    except (KeyError, ValueError, ZeroDivisionError) as exc:
        return False, 'malformed leaf: ' + repr(exc)[:80]
    ctx.prec = PREC_GRAM
    if 'd' in cert:
        if any(z < 0 for z in muE) or any(z < 0 for z in muO) or any(z <= 0 for z in d):
            return False, 'sign'
        geo = env['geo']
        GE, GO, cost, lam = geo.gram(d)
        FE, FO = env['FE'], env['FO']
        wE = [sum(FE[n][k] * whE[k] for k in range(N)) for n in range(N)]
        wO = [sum(FO[n][k] * whO[k] for k in range(N)) for n in range(N)]
        okE, infoE, eE, tE = tangent_block(GE, [alpha[n] - muE[n] for n in range(N)], wE)
        if not okE:
            return False, f'even block not positive definite (pivot {infoE[0]})'
        okO, infoO, eO, tO = tangent_block(GO, [alpha[n] - muO[n] for n in range(N)], wO)
        if not okO:
            return False, f'odd block not positive definite (pivot {infoO[0]})'
        c0q = kappa - cost / 4
        c0 = -(tE + tO) / 4
        for k in range(N):
            lE, uE, lO, uO = bx[k]
            c0q += (muE[k] * lE * uE + muO[k] * lO * uO) / 4
            c0 += q2arb(alpha[k] / 4) * Sn[k] ** 2
        A = [eE[k] / 2 + q2arb(-muE[k] * (bx[k][0] + bx[k][1]) / 4 - nuE[k]) for k in range(N)]
        Bc = [eO[k] / 2 + q2arb(beta[k] / 2) * Sn[k] + q2arb(-muO[k] * (bx[k][2] + bx[k][3]) / 4 - nuO[k]) for k in range(N)]
        qA = [q2arb(z) for z in alpha]
        order_r = ORDER_R
        shift = arb(0)
        for k in range(N):
            shift += eE[k] * lam[k] / 2
    else:
        if any(z < 0 for z in ap) or any(z < 0 for z in a):
            return False, 'sign'
        c0q = kappa
        c0 = arb(0)
        A, Bc = [], []
        for k in range(N):
            lE, uE, lO, uO = bx[k]
            if a[k] == 0:
                if epsE[k] != 0 or epsO[k] != 0:
                    return False, 'tangent with zero weight'
            else:
                c0q -= (epsE[k] ** 2 + epsO[k] ** 2) / (4 * a[k])
            c0q += ap[k] * (lE * uE + lO * uO) / 4
            c0 += q2arb((ap[k] - a[k]) / 4) * Sn[k] ** 2
            A.append(q2arb(-ap[k] * (lE + uE) / 4 + epsE[k] / 2 - nuE[k]))
            Bc.append(q2arb(beta[k] / 2) * Sn[k] + q2arb(-ap[k] * (lO + uO) / 4 + epsO[k] / 2 - nuO[k]))
        qA = [q2arb(ap[k] - a[k]) for k in range(N)]
        order_r = ORDER_Q
        shift = arb(0)
    msum = Fraction(0)
    for k in range(N):
        lE, uE, lO, uO = bx[k]
        msum += min(nuE[k] * lE, nuE[k] * uE) + min(nuO[k] * lO, nuO[k] * uO)
    c0 = c0 + q2arb(c0q)
    cr = q2arb(-tau) - shift
    ctx.prec = PREC_INT
    r = Trig(omega, cr, A, Bc, order_r)
    Ur, n1 = r.upper(Fraction(-1), Fraction(1), pieces=128)
    q = Trig(omega, q2arb(kappa), qA, [q2arb(z) for z in beta], ORDER_Q)
    Uq, n2 = q.upper(Fraction(-2), Fraction(2), positive_part=True, pieces=128)
    margin = c0 + q2arb(msum) - Ur - q2arb(target) * Uq
    env['stats']['pieces'] += n1 + n2
    if not (margin > 0):
        return False, f'margin not positive: {margin.str(12)}'
    return True, margin


def walk(node, boxes, env, path=''):
    if env['bad'] and env.get('fail_fast'):
        return
    if 'leaf' in node:
        env['index'] += 1
        if env.get('only_path') is not None:
            if path != env['only_path']:
                return
        elif (env['index'] - 1) % env['part'][1] != env['part'][0]:
            env['skipped'] += 1
            return
        ok, info = check_leaf(node['leaf'], boxes, env)
        if not ok:
            env['bad'].append((path, str(info)))
            return
        env['leaves'] += 1
        env['mult_leaves'] += 1 if 'd' in node['leaf'] else 0
        if env['worst'] is None or bool(info < env['worst']):
            env['worst'] = info
        if env.get('progress') and env['leaves'] % env['progress'] == 0:
            print(f"  [{env['leaves']} leaves replayed, {time.time() - env['t0']:.0f}s] smallest margin so far {env['worst'].mid().str(6, radius=False)}", flush=True)
        return
    if node.get('window'):
        env['window'].append({m: tuple(v) for m, v in boxes.items()})
        return
    if 'split' not in node or 'lo' not in node or 'hi' not in node:
        env['bad'].append((path, 'node is neither a leaf, an undecided box nor a split'))
        return
    mo, which = node['split']
    mo = int(mo)
    if mo not in boxes:
        env['bad'].append((path, 'split on a mode without a root box'))
        return
    lE, uE, lO, uO = boxes[mo]
    lo, hi = dict(boxes), dict(boxes)
    if which == 'E':
        mid = (lE + uE) / 2
        lo[mo], hi[mo] = (lE, mid, lO, uO), (mid, uE, lO, uO)
    elif which == 'O':
        mid = (lO + uO) / 2
        lo[mo], hi[mo] = (lE, uE, lO, mid), (lE, uE, mid, uO)
    else:
        env['bad'].append((path, 'bad split'))
        return
    walk(node['lo'], lo, env, path + '0')
    walk(node['hi'], hi, env, path + '1')


def verify(data, fail_fast=False, progress=0, part=(0, 1), only_path=None):
    """only_path: replay a single leaf (used by the negative controls that alter one leaf)."""
    N = int(data['N'])
    omega = Fraction(data['omega'])
    target = Fraction(data['target'])
    if type(data['N']) is not int or N < 1 or omega <= 0 or target < 0:
        return False, 'invalid harmonic count, frequency, or target'
    if len(part) != 2 or not 0 <= part[0] < part[1]:
        return False, 'invalid replay part'
    if 'start' in data:
        # a certificate for a sub-box only (local statement): the box is taken as given
        root = {int(m): tuple(Fraction(z) for z in v) for m, v in data['start'].items()}
        local = True
    else:
        root = {int(m): tuple(Fraction(z) for z in v) for m, v in data['root'].items()}
        local = False
        for m, v in root.items():
            need = (0, 2, 0, 2) if m == 1 else (-2, 2, -2, 2)
            if v != need or not (1 <= m <= N):
                return False, 'root boxes must be [0,2]^2 for mode 1 and [-2,2]^2 otherwise'
        if 1 not in root:
            return False, 'mode 1 must be pinned (symmetry reduction)'
    if sorted(data.get('modes', [])) != sorted(root):
        return False, 'pinned modes do not match the box'
    ctx.prec = PREC_GRAM
    Sn = [2 * q2arb(omega * n).sin() / q2arb(omega * n) for n in range(1, N + 1)]
    env = dict(N=N, omega=omega, target=target, Sn=Sn, bad=[], leaves=0, mult_leaves=0, worst=None, window=[],
               fail_fast=fail_fast, stats=dict(pieces=0), progress=progress, t0=time.time(), local=local, start=root,
               index=0, skipped=0, part=part, only_path=only_path)
    if 'multiplier' in data:
        mu = data['multiplier']
        edges = [Fraction(z) for z in mu['edges']]
        try:
            env['geo'] = Geometry(N, omega, edges)
        except ValueError as exc:
            return False, str(exc)
        env['FE'] = [[Fraction(z) for z in row] for row in mu['FE']]
        env['FO'] = [[Fraction(z) for z in row] for row in mu['FO']]
        if len(env['FE']) != N or len(env['FO']) != N or any(len(r) != N for r in env['FE'] + env['FO']):
            return False, 'basis matrices must be N x N'
    sys.setrecursionlimit(100000)
    walk(data['tree'], root, env)
    if env['bad']:
        return False, f"{len(env['bad'])} bad leaves, first: {env['bad'][0]}"
    if env['leaves'] == 0:
        return False, 'no leaves replayed'
    return True, env


def first_leaf(node, path=(), want_mult=None):
    if 'leaf' in node:
        if want_mult is None or (('d' in node['leaf']) == want_mult):
            return path
        return None
    if 'split' in node:
        for key in ('lo', 'hi'):
            p = first_leaf(node[key], path + (key,), want_mult)
            if p is not None:
                return p
    return None


def at(tree, p):
    for key in p:
        tree = tree[key]
    return tree


def path_string(p):
    return ''.join('0' if key == 'lo' else '1' for key in p)


def negative_controls(data):
    """each altered certificate must be rejected.  Controls that alter one leaf replay that leaf only; as a
    counter-check the unaltered leaf is replayed in the same way and must be accepted."""
    import copy
    out = []
    d = copy.deepcopy(data)
    d['target'] = str(max(Fraction(data['target']) + Fraction(1, 1000), Fraction(381, 1000)))
    out.append((f"target raised to {d['target']} (above the known upper bound)", not verify(d, fail_fast=True)[0]))
    path = first_leaf(data['tree'])
    d = copy.deepcopy(data)
    at(d['tree'], path).pop('leaf')
    out.append(('a leaf deleted', not verify(d, fail_fast=True)[0]))
    pm = first_leaf(data['tree'], want_mult=True)
    if pm is not None:
        ps = path_string(pm)
        out.append(('counter-check: the unaltered multiplier leaf alone is accepted', verify(data, only_path=ps)[0]))
        # multiplier divided by 2 everywhere (keeps the cost smaller: only the operator inequality can catch it)
        d = copy.deepcopy(data)
        node = at(d['tree'], pm)['leaf']
        node['d'] = [str(Fraction(z) / 2) for z in node['d']]
        out.append(('multiplier d halved in one leaf', not verify(d, only_path=ps)[0]))
        # multiplier set to a tiny constant on the inner half of the cells
        d = copy.deepcopy(data)
        node = at(d['tree'], pm)['leaf']
        C = len(node['d'])
        node['d'] = [(str(Fraction(z) / 1000) if i < C // 2 else z) for i, z in enumerate(node['d'])]
        out.append(('multiplier divided by 1000 on the inner half of the cells', not verify(d, only_path=ps)[0]))
        # one secant weight made negative
        d = copy.deepcopy(data)
        node = at(d['tree'], pm)['leaf']
        k = next((i for i, z in enumerate(node['muE']) if Fraction(z) > 0), 0)
        node['muE'][k] = str(-abs(Fraction(node['muE'][k])) - Fraction(1, 1000))
        out.append(('a secant weight made negative', not verify(d, only_path=ps)[0]))
        # secant weight used as if the box were smaller: alpha raised on a mode without secant weight
        d = copy.deepcopy(data)
        node = at(d['tree'], pm)['leaf']
        k = max(range(len(node['alpha'])), key=lambda i: Fraction(node['alpha'][i]) - Fraction(node['muE'][i]))
        node['alpha'][k] = str(Fraction(node['alpha'][k]) + Fraction(1, 100))
        out.append(('one alpha raised by 1/100 (indefinite quadratic form)', not verify(d, only_path=ps)[0]))
        # tangent point removed
        d = copy.deepcopy(data)
        node = at(d['tree'], pm)['leaf']
        node['wE'] = ['0'] * len(node['wE'])
        node['wO'] = ['0'] * len(node['wO'])
        out.append(('tangent point replaced by zero', not verify(d, only_path=ps)[0]))
    if 'root' in data:
        d = copy.deepcopy(data)
        d['root']['1'] = ['-2', '2', '-2', '2']
        out.append(('root box of mode 1 replaced by [-2,2]^2', not verify(d, fail_fast=True)[0]))
    if 'split' in data['tree']:
        d = copy.deepcopy(data)
        d['tree']['split'][1] = 'O' if d['tree']['split'][1] == 'E' else 'E'
        out.append(('top split moved to the other coordinate', not verify(d, fail_fast=True)[0]))
    if 'start' in data:
        d = copy.deepcopy(data)
        m = sorted(d['start'], key=int)[0]
        lE, uE, lO, uO = (Fraction(z) for z in d['start'][m])
        d['start'][m] = [str(lE - 4 * (uE - lE) - Fraction(1, 8)), str(uE + 4 * (uE - lE) + Fraction(1, 8)), str(lO), str(uO)]
        out.append((f'start box of mode {m} enlarged', not verify(d, fail_fast=True)[0]))
    return out


def main():
    raw = open(sys.argv[1], 'rb').read()
    data = json.loads(raw)
    t0 = time.time()
    part = tuple(int(z) for z in next((a[7:] for a in sys.argv if a.startswith('--part=')), '0/1').split('/'))

    def controls():
        for name, good in negative_controls(data):
            if name.startswith('counter-check'):
                print(f"{name}: {'yes' if good else 'NO'}")
            else:
                print(f"negative control [{name}]: {'rejected' if good else 'NOT REJECTED'}")
            if not good:
                sys.exit(2)

    if '--controls-only' in sys.argv:
        print("sha256", hashlib.sha256(raw).hexdigest())
        controls()
        print("all negative controls rejected (the certificate itself was not replayed in this run)")
        return
    ok, env = verify(data, progress=0 if '--quiet' in sys.argv else 50, part=part)
    print("sha256", hashlib.sha256(raw).hexdigest())
    if not ok:
        print("REJECTED:", env)
        sys.exit(1)
    if '--negative-controls' in sys.argv:
        controls()
    tgt = Fraction(data['target'])
    wm = env['worst'].mid().str(6, radius=False) if env['worst'] is not None else 'n/a'
    tail = (f"N={data['N']} omega={data['omega']} leaves={env['leaves']} (with multiplier: {env['mult_leaves']}) "
            f"smallest margin {wm}; {env['stats']['pieces']} integration pieces, {time.time() - t0:.0f}s")

    def hull(w):
        return '; '.join(f"mode {m}: E in [{float(min(b[m][0] for b in w)):.6f}, {float(max(b[m][1] for b in w)):.6f}], "
                         f"O in [{float(min(b[m][2] for b in w)):.6f}, {float(max(b[m][3] for b in w)):.6f}]" for m in sorted(w[0]))
    if env['skipped']:
        print(f"PART {part[0]}/{part[1]} VERIFIED ({env['skipped']} leaves left to the other parts; no statement until all parts pass): "
              f"target {tgt} = {float(tgt):.10f}; undecided boxes {len(env['window'])}; {tail}")
    elif env['local']:
        st = '; '.join(f"mode {m}: E in [{v[0]}, {v[1]}], O in [{v[2]}, {v[3]}]" for m, v in sorted(env['start'].items()))
        if env['window']:
            print(f"VERIFIED LOCAL WINDOW: a profile with moments in the start box ({st}) and sup overlap <= {tgt} = {float(tgt):.10f} "
                  f"has its pinned moments in {len(env['window'])} undecided boxes; hull: {hull(env['window'])}; {tail}")
        else:
            print(f"VERIFIED LOCAL: every profile with moments in the start box ({st}) has sup overlap > {tgt} = {float(tgt):.10f}; {tail}")
    elif env['window']:
        print(f"VERIFIED WINDOW: sup overlap <= {tgt} = {float(tgt):.10f} forces the pinned moments into {len(env['window'])} undecided boxes; "
              f"hull: {hull(env['window'])}; {tail}")
    else:
        print(f"VERIFIED: sup overlap >= {tgt} = {float(tgt):.10f} for every profile; pinned modes {data.get('modes')}; {tail}")


if __name__ == '__main__':
    main()
