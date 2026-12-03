"""Second, independent replay of the certificates of verify_mult.py: mpmath interval arithmetic (no python-flint)
and an EXACT rational test of positive definiteness.

Same statement and the same chain as verify_mult.py (see its docstring); what differs is the implementation:
  * intervals [a,b] with outward rounding (mpmath.iv) instead of Arb balls; every decision is taken on exact end points;
  * R = G - G Delta G positive definite:  the interval matrix is replaced by its (symmetric) midpoint matrix Rm with
    exact dyadic entries and rho = largest row sum of the radii; then R >= Rm - rho I (Gershgorin applied to the error),
    and Rm - rho I is tested by fraction-free elimination over the integers: all leading principal minors positive
    (Sylvester's criterion);
  * Taylor coefficients of the trigonometric polynomials from real sines and cosines (addition formulas, rotation by
    j pi/2), not from complex polynomials;
  * integrals: one Taylor model per piece of width 1/64 (halved only while the remainder exceeds 1e-12); the
    integral of |polynomial| is then bounded by bisection on the polynomial itself (first-order deviation bound,
    exact antiderivative on the sign-definite parts) instead of bisection of the trigonometric polynomial.

usage: verify_mult_iv.py certificate.json [--quiet] [--only-mult] [--stride=k] [--part=k/n]
       --only-mult   replay only the leaves that use the multiplier (then no global statement is printed)
       --stride=k    replay every k-th leaf only (spot check; no global statement is printed)
       --part=k/n    replay the leaves whose running index is k mod n; the statement holds once all n parts passed
"""
import hashlib
import json
import sys
import time
from fractions import Fraction

from mpmath import iv

PREC_GRAM = 1024
PREC_INT = 320
ORDER_R = 26
ORDER_Q = 10


def Q(fr):
    """rational -> enclosing interval."""
    fr = Fraction(fr)
    if fr.denominator == 1:
        return iv.mpf(fr.numerator)
    return iv.mpf(fr.numerator) / fr.denominator


def endpoint(tup):
    sign, man, exp, bc = tup
    if bc < 0 or (not man and exp != 0):
        raise ValueError('nonfinite interval endpoint')
    man, exp = int(man), int(exp)
    v = Fraction(man << exp) if exp >= 0 else Fraction(man, 1 << (-exp))
    return -v if sign else v


def lo(x):
    return endpoint(x._mpi_[0])


def hi(x):
    return endpoint(x._mpi_[1])


class TrigIV:
    """g(x) = c + sum_n A_n cos(t_n x) + B_n sin(t_n x)."""

    def __init__(self, omega, c, A, B, order):
        self.omega = omega
        self.N = N = len(A)
        self.c, self.A, self.B, self.J = c, A, B, order
        tn = [Q(omega * (n + 1)) for n in range(N)]
        self.scale = [[iv.mpf(1)] * N]
        for j in range(1, order + 2):
            self.scale.append([self.scale[-1][n] * tn[n] / j for n in range(N)])       # t_n^j / j!
        rem = iv.mpf(0)
        for n in range(N):
            rem += self.scale[order + 1][n] * (abs(A[n]) + abs(B[n]))
        self.remc = rem

    def coefficients(self, mid):
        """Taylor coefficients g^(j)(mid)/j!, j = 0..J (intervals)."""
        N, J = self.N, self.J
        P, Qv = [], []
        ang = Q(self.omega * mid)
        c1, s1 = iv.cos(ang), iv.sin(ang)
        c, s = c1, s1                                        # cos(t_n mid), sin(t_n mid) by the addition formulas
        for n in range(N):
            if n:
                c, s = c * c1 - s * s1, s * c1 + c * s1
            P.append(self.A[n] * c + self.B[n] * s)          # value of the n-th term
            Qv.append(self.B[n] * c - self.A[n] * s)         # its derivative divided by t_n
        out = []
        for j in range(J + 1):
            src = P if j % 2 == 0 else Qv
            acc = iv.mpf(0)
            sc = self.scale[j]
            for n in range(N):
                acc += sc[n] * src[n]
            out.append(-acc if j % 4 >= 2 else acc)
        out[0] = out[0] + self.c
        return out

    def upper(self, a, b, positive_part=False, pieces=128, eta=Fraction(1, 10 ** 14), rem_tol=Fraction(1, 10 ** 12)):
        """rigorous upper bound of int_a^b |g| (or g^+).

        Each piece [mid-h, mid+h] gets one Taylor model g(mid+u) = p(u) + rho(u), |rho| <= rem (pieces are halved
        until rem <= rem_tol); then |g| <= |p| + rem and g^+ <= p^+ + rem, and the integral of |p| (or p^+) is
        bounded by bisection in u on the polynomial itself (poly_integral)."""
        step = (b - a) / pieces
        stack = [(a + step * i, a + step * (i + 1)) for i in range(pieces)]
        total = iv.mpf(0)
        count = 0
        J = self.J
        while stack:
            x0, x1 = stack.pop()
            mid, h = (x0 + x1) / 2, (x1 - x0) / 2
            hq = Q(h)
            rem = self.remc * hq ** (J + 1)
            if hi(rem) > rem_tol:
                stack.append((x0, mid))
                stack.append((mid, x1))
                continue
            cs = self.coefficients(mid)
            val, cnt = self.poly_integral(cs, h, positive_part, eta)
            total += val + 2 * hq * rem
            count += cnt
        return total, count

    @staticmethod
    def poly_integral(cs, h, positive_part, eta, maxdepth=90):
        """upper bound of int_{-h}^{h} |p(u)| du (or of p^+), p(u) = sum_j cs[j] u^j with interval coefficients.

        On [u0-k, u0+k] inside [-h, h]:  |p(u) - p(u0)| <= k * D1,  D1 >= sup |p'| = sum_j j |c_j| h^(j-1).
        If |p(u0)| > k D1 the sign is constant and the antiderivative is used; otherwise bisect."""
        J = len(cs) - 1
        hq = Q(h)
        D1 = iv.mpf(0)
        pw = iv.mpf(1)
        for j in range(1, J + 1):
            D1 += j * abs(cs[j]) * pw
            pw = pw * hq
        D1 = hi(D1)
        prim = [cs[j] / (j + 1) for j in range(J + 1)]

        def val(u):
            uq = Q(u)
            acc = cs[J]
            for j in range(J - 1, -1, -1):
                acc = acc * uq + cs[j]
            return acc

        def antider(u):
            uq = Q(u)
            acc = prim[J]
            for j in range(J - 1, -1, -1):
                acc = acc * uq + prim[j]
            return acc * uq

        total = iv.mpf(0)
        count = 0
        stack = [(-h, h, 0)]
        while stack:
            a, b, depth = stack.pop()
            u0, k = (a + b) / 2, (b - a) / 2
            p0 = val(u0)
            p_lo, p_hi = lo(p0), hi(p0)
            dev = k * D1
            if p_lo > dev:
                total += antider(b) - antider(a)
                count += 1
            elif -p_hi > dev:
                if not positive_part:
                    total += antider(a) - antider(b)
                count += 1
            elif depth >= maxdepth or max(p_hi, -p_lo) + dev < eta:
                count += 1
                if positive_part:
                    if p_hi + dev > 0:
                        total += Q(2 * k * (p_hi + dev))
                else:
                    total += Q(2 * k * (max(p_hi, -p_lo) + dev))
            else:
                stack.append((a, u0, depth + 1))
                stack.append((u0, b, depth + 1))
        return total, count


def positive_definite(R):
    """interval matrix (list of lists); exact test of a rational lower bound.  Returns (bool, info)."""
    n = len(R)
    mid = [[None] * n for _ in range(n)]
    rad = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            a = max(lo(R[i][j]), lo(R[j][i]))          # both enclose the same real number
            b = min(hi(R[i][j]), hi(R[j][i]))
            if a > b:
                return False, 'inconsistent enclosure'
            mid[i][j] = mid[j][i] = (a + b) / 2
            rad[i][j] = rad[j][i] = (b - a) / 2
    rho = max(sum(row) for row in rad)
    den = 1
    for i in range(n):
        mid[i][i] -= rho
        for j in range(n):
            den = max(den, mid[i][j].denominator)
    A = [[int(mid[i][j] * den) for j in range(n)] for i in range(n)]      # denominators are powers of two
    assert all(Fraction(A[i][j], den) == mid[i][j] for i in range(n) for j in range(n))
    prev = 1
    for k in range(n):
        p = A[k][k]
        if p <= 0:
            return False, f'leading minor {k + 1} not positive'
        for i in range(k + 1, n):
            for j in range(i, n):
                v = A[i][j] * p - A[i][k] * A[k][j]
                assert v % prev == 0
                A[i][j] = A[j][i] = v // prev
        prev = p
    return True, float(rho)


class GeometryIV:
    def __init__(self, N, omega, edges):
        if not (edges[0] == 0 and edges[-1] == 1 and all(a < b for a, b in zip(edges, edges[1:]))):
            raise ValueError('cell edges must increase from 0 to 1')
        self.N, self.omega, self.edges = N, omega, edges
        self.h = [b - a for a, b in zip(edges, edges[1:])]
        iv.prec = PREC_GRAM
        sin_e = [[iv.sin(Q(omega * k * e)) for k in range(2 * N + 1)] for e in edges]
        self.I = []                                      # I[c][k] = int_cell cos(k omega x) dx
        for c in range(len(self.h)):
            row = [Q(self.h[c])]
            for k in range(1, 2 * N + 1):
                row.append((sin_e[c + 1][k] - sin_e[c][k]) / Q(omega * k))
            self.I.append(row)

    def gram(self, d):
        """J[k] = sum_c I[c][k]/d_c;  int over [-1,1] of cos(t_m x) cos(t_n x)/d = J[|m-n|] + J[m+n], sin sin: J[|m-n|] - J[m+n]."""
        N = self.N
        J = [iv.mpf(0)] * (2 * N + 1)
        cost = Fraction(0)
        for c, dc in enumerate(d):
            if dc <= 0:
                raise ValueError('d must be positive')
            s = Q(1 / dc)
            J = [J[k] + self.I[c][k] * s for k in range(2 * N + 1)]
            cost += 2 * self.h[c] * dc
        g00 = 2 * J[0]
        g0 = [2 * J[n] for n in range(1, N + 1)]         # int cos(t_n x)/d
        lam = [g0[n] / g00 for n in range(N)]
        GE = [[J[abs(m - n)] + J[m + n + 2] - g0[m] * g0[n] / g00 for n in range(N)] for m in range(N)]
        GO = [[J[abs(m - n)] - J[m + n + 2] for n in range(N)] for m in range(N)]
        return GE, GO, cost, lam


def block(G, Delta, w):
    n = len(G)
    D = [Q(z) for z in Delta]
    GD = [[G[i][k] * D[k] for k in range(n)] for i in range(n)]
    R = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc = G[i][j]
            for k in range(n):
                acc = acc - GD[i][k] * G[k][j]
            R[i][j] = acc
    ok, info = positive_definite(R)
    if not ok:
        return False, info, None, None
    wv = [Q(z) for z in w]
    u = []
    for i in range(n):
        acc = iv.mpf(0)
        for k in range(n):
            acc += G[i][k] * wv[k]
        u.append(acc)
    eps = [wv[i] - D[i] * u[i] for i in range(n)]
    t = iv.mpf(0)
    for i in range(n):
        t += wv[i] * u[i] - D[i] * u[i] * u[i]
    return True, info, eps, t


def check_leaf(cert, boxes, env):
    N, omega, target = env['N'], env['omega'], env['target']
    triv = (Fraction(-2), Fraction(2), Fraction(-2), Fraction(2))
    bx = [boxes.get(k + 1, triv) for k in range(N)]
    if any(not (b[0] <= b[1] and b[2] <= b[3]) for b in bx):
        return False, 'bad box'
    F = lambda key, n=N: [Fraction(z) for z in cert[key]]
    try:
        kappa, tau = Fraction(cert['kappa']), Fraction(cert['tau'])
        beta, nuE, nuO = F('beta'), F('nuE'), F('nuO')
        mult = 'd' in cert
        if mult:
            alpha, muE, muO, d, whE, whO = F('alpha'), F('muE'), F('muO'), F('d'), F('wE'), F('wO')
            lens = [len(alpha), len(muE), len(muO), len(whE), len(whO)]
            if len(d) != len(env['geo'].h):
                return False, 'shape'
        else:
            ap, a, epsE, epsO = F('ap'), F('a'), F('epsE'), F('epsO')
            lens = [len(ap), len(a), len(epsE), len(epsO)]
        if any(z != N for z in lens + [len(beta), len(nuE), len(nuO)]):
            return False, 'shape'
    except (KeyError, ValueError, ZeroDivisionError) as exc:
        return False, 'malformed leaf'
    iv.prec = PREC_GRAM
    S = env['S']
    const = Fraction(0)
    for k in range(N):
        lE, uE, lO, uO = bx[k]
        const += min(nuE[k] * lE, nuE[k] * uE) + min(nuO[k] * lO, nuO[k] * uO)
    if mult:
        if min(muE) < 0 or min(muO) < 0 or min(d) <= 0:
            return False, 'sign'
        GE, GO, cost, lam = env['geo'].gram(d)
        wE = [sum(env['FE'][n][k] * whE[k] for k in range(N)) for n in range(N)]
        wO = [sum(env['FO'][n][k] * whO[k] for k in range(N)) for n in range(N)]
        okE, infoE, eE, tE = block(GE, [alpha[n] - muE[n] for n in range(N)], wE)
        if not okE:
            return False, 'even block: ' + str(infoE)
        okO, infoO, eO, tO = block(GO, [alpha[n] - muO[n] for n in range(N)], wO)
        if not okO:
            return False, 'odd block: ' + str(infoO)
        const += kappa - cost / 4
        lower = -(tE + tO) / 4
        shift = iv.mpf(0)
        A, B = [], []
        for k in range(N):
            lE, uE, lO, uO = bx[k]
            const += (muE[k] * lE * uE + muO[k] * lO * uO) / 4
            lower += Q(alpha[k]) * S[k] * S[k] / 4
            A.append(eE[k] / 2 - Q(muE[k] * (lE + uE) / 4 + nuE[k]))
            B.append(eO[k] / 2 + Q(beta[k]) * S[k] / 2 - Q(muO[k] * (lO + uO) / 4 + nuO[k]))
            shift += eE[k] * lam[k]
        r_const = Q(-tau) - shift / 2
        q_cos = alpha
        order_r = ORDER_R
    else:
        if min(ap) < 0 or min(a) < 0:
            return False, 'sign'
        const += kappa
        lower = iv.mpf(0)
        A, B = [], []
        for k in range(N):
            lE, uE, lO, uO = bx[k]
            if a[k] == 0:
                if epsE[k] != 0 or epsO[k] != 0:
                    return False, 'tangent with zero weight'
            else:
                const -= (epsE[k] ** 2 + epsO[k] ** 2) / (4 * a[k])
            const += ap[k] * (lE * uE + lO * uO) / 4
            lower += Q(ap[k] - a[k]) * S[k] * S[k] / 4
            A.append(Q(epsE[k] / 2 - ap[k] * (lE + uE) / 4 - nuE[k]))
            B.append(Q(beta[k]) * S[k] / 2 + Q(epsO[k] / 2 - ap[k] * (lO + uO) / 4 - nuO[k]))
        r_const = Q(-tau)
        q_cos = [ap[k] - a[k] for k in range(N)]
        order_r = ORDER_Q
    lower = lower + Q(const)
    iv.prec = PREC_INT
    Ur, n1 = TrigIV(omega, r_const, A, B, order_r).upper(Fraction(-1), Fraction(1))
    Uq, n2 = TrigIV(omega, Q(kappa), [Q(z) for z in q_cos], [Q(z) for z in beta], ORDER_Q).upper(Fraction(-2), Fraction(2), positive_part=True)
    margin = lower - Ur - Q(target) * Uq
    env['pieces'] += n1 + n2
    if not lo(margin) > 0:
        return False, f'margin not positive: {float(lo(margin)):.6e}'
    return True, lo(margin)


def walk(node, boxes, env, path=''):
    if 'leaf' in node:
        env['seen'] += 1
        if env['only_mult'] and 'd' not in node['leaf']:
            env['skipped'] += 1
            return
        if (env['seen'] - 1) % env['stride'] != 0:
            env['skipped'] += 1
            return
        if (env['seen'] - 1) % env['part'][1] != env['part'][0]:
            env['other_parts'] += 1
            return
        ok, info = check_leaf(node['leaf'], boxes, env)
        if not ok:
            env['bad'].append((path, info))
            return
        env['leaves'] += 1
        env['mult'] += 1 if 'd' in node['leaf'] else 0
        env['worst'] = info if env['worst'] is None else min(env['worst'], info)
        if not env['quiet'] and env['leaves'] % 10 == 0:
            print(f"  [{env['leaves']} leaves replayed, {time.time() - env['t0']:.0f}s] smallest margin so far {float(env['worst']):.6e}", flush=True)
        return
    if node.get('window'):
        env['window'].append(dict(boxes))
        return
    if 'split' not in node or 'lo' not in node or 'hi' not in node:
        env['bad'].append((path, 'node is neither a leaf, an undecided box nor a split'))
        return
    mo, which = int(node['split'][0]), node['split'][1]
    if mo not in boxes or which not in ('E', 'O'):
        env['bad'].append((path, 'bad split'))
        return
    lE, uE, lO, uO = boxes[mo]
    left, right = dict(boxes), dict(boxes)
    if which == 'E':
        mid = (lE + uE) / 2
        left[mo], right[mo] = (lE, mid, lO, uO), (mid, uE, lO, uO)
    else:
        mid = (lO + uO) / 2
        left[mo], right[mo] = (lE, uE, lO, mid), (lE, uE, mid, uO)
    walk(node['lo'], left, env, path + '0')
    walk(node['hi'], right, env, path + '1')


def main():
    raw = open(sys.argv[1], 'rb').read()
    data = json.loads(raw)
    N, omega, target = int(data['N']), Fraction(data['omega']), Fraction(data['target'])
    opt = lambda name, default: next((a[len(name) + 3:] for a in sys.argv if a.startswith(f'--{name}=')), default)
    local = 'start' in data
    box0 = {int(m): tuple(Fraction(z) for z in v) for m, v in (data['start'] if local else data['root']).items()}
    part = tuple(int(z) for z in opt('part', '0/1').split('/'))
    stride = int(opt('stride', '1'))
    if len(part) != 2 or not 0 <= part[0] < part[1] or stride < 1:
        raise ValueError('invalid part or stride')
    if type(data['N']) is not int or N < 1 or omega <= 0 or target < 0 or sorted(data.get('modes', [])) != sorted(box0):
        raise ValueError('invalid count, frequency, target, or pinned modes')
    if not local:
        if 1 not in box0 or any(v != ((0, 2, 0, 2) if m == 1 else (-2, 2, -2, 2)) or not 1 <= m <= N for m, v in box0.items()):
            print("REJECTED: root boxes must be [0,2]^2 for mode 1 and [-2,2]^2 otherwise")
            sys.exit(1)
    iv.prec = PREC_GRAM
    S = [2 * iv.sin(Q(omega * n)) / Q(omega * n) for n in range(1, N + 1)]
    env = dict(N=N, omega=omega, target=target, S=S, bad=[], leaves=0, mult=0, worst=None, window=[], pieces=0, seen=0, skipped=0,
               quiet='--quiet' in sys.argv, only_mult='--only-mult' in sys.argv, stride=stride, t0=time.time(),
               part=part, other_parts=0)
    if 'multiplier' in data:
        mh = data['multiplier']
        env['geo'] = GeometryIV(N, omega, [Fraction(z) for z in mh['edges']])
        env['FE'] = [[Fraction(z) for z in row] for row in mh['FE']]
        env['FO'] = [[Fraction(z) for z in row] for row in mh['FO']]
        if len(env['FE']) != N or len(env['FO']) != N or any(len(row) != N for row in env['FE'] + env['FO']):
            raise ValueError('basis matrices must be N x N')
    sys.setrecursionlimit(100000)
    walk(data['tree'], box0, env)
    print("sha256", hashlib.sha256(raw).hexdigest())
    if env['bad']:
        print(f"REJECTED: {len(env['bad'])} bad leaves, first: {env['bad'][0]}")
        sys.exit(1)
    if not env['leaves']:
        raise ValueError('no leaves replayed')
    tail = (f"N={N} omega={omega} leaves replayed={env['leaves']} (with multiplier: {env['mult']}) smallest margin {float(env['worst']):.6e}; "
            f"{env['pieces']} integration pieces, {time.time() - env['t0']:.0f}s")
    if env['skipped']:
        print(f"SPOT CHECK PASSED (interval arithmetic): {env['skipped']} leaves were not replayed, so no global statement; target {float(target):.10f}; {tail}")
    elif env['other_parts']:
        print(f"PART {env['part'][0]}/{env['part'][1]} VERIFIED (interval arithmetic; {env['other_parts']} leaves left to the other parts, no statement until all parts pass): "
              f"target {target} = {float(target):.10f}; undecided boxes {len(env['window'])}; {tail}")
    elif local:
        print(f"VERIFIED LOCAL (interval arithmetic): profiles with moments in the start box have sup overlap > {target} = {float(target):.10f}"
              + (f" unless their moments lie in {len(env['window'])} undecided boxes" if env['window'] else "") + f"; {tail}")
    elif env['window']:
        print(f"VERIFIED WINDOW (interval arithmetic): sup overlap <= {target} = {float(target):.10f} forces the pinned moments into {len(env['window'])} undecided boxes; {tail}")
    else:
        print(f"VERIFIED (interval arithmetic): sup overlap >= {target} = {float(target):.10f} for every profile; pinned modes {data.get('modes')}; {tail}")


if __name__ == '__main__':
    main()
