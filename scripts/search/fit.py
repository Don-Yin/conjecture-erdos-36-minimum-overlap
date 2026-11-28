"""Propose integer transfers by fitting excesses at every signed lag. Not a verifier."""

import numpy as np
from numpy.fft import irfft, rfft
from scipy.optimize import minimize


def ray_factors(zero, linear, quadratic):
    """Choose a dyadic step against the maximum over all lags, including step zero."""
    factors = np.exp2(-np.arange(44, dtype=float))
    scores = [float(np.max(zero + a * (linear - a * quadratic))) for a in factors]
    j = int(np.argmin(scores))
    return (factors[j], scores[j]) if scores[j] < 0 else (0.0, 0.0)


def propose(q, d, old_events, gain, budget, stride):
    """Return signed flows on edges (i+stride → i), in units of 1/d."""
    n = len(q)
    size = 2 * n
    h = np.array(q) / float(d)
    r = 0.04
    cur = max(old_events)
    b = np.full(size, -1e18)
    # Subtract the integer peak *before* converting the residuals to floats.
    b[(np.arange(2 * n - 1) - (n - 1)) % size] = [
        (x - cur) / (d * d * r) for x in old_events
    ]
    target = gain * (n / 2) / r
    Q, G = rfft(h, size), rfft(1 - h, size)
    # A cell touches at most two edges. Reserve half the available capacity for each.
    iq = np.array(q, dtype=np.int64)
    lower = -np.minimum((np.minimum(iq[:-stride], d - iq[stride:]) // 2) / (d * r), 1.0)
    upper = np.minimum((np.minimum(d - iq[:-stride], iq[stride:]) // 2) / (d * r), 1.0)
    free = np.flatnonzero(upper > lower)
    bounds = list(zip(lower[free], upper[free], strict=True))

    def transform(z):
        y = np.zeros(n)
        y[free] = z
        y[stride + free] -= z
        Y = rfft(y, size)
        linear = irfft(Y * G.conj() - Q * Y.conj(), size)
        quadratic = r * irfft(Y * Y.conj(), size)
        return Y, linear, quadratic

    def fun(z):
        Y, linear, quadratic = transform(z)
        w = np.maximum(b + linear - quadratic + target, 0) / target
        lam = rfft(w, size)
        grad = irfft(lam * (G - r * Y) - lam.conj() * (Q + r * Y), size)[:n]
        return 0.5 * target * np.dot(w, w), (grad[:-stride] - grad[stride:])[free]

    best_score, best_z = 0.0, None

    def track(z):
        nonlocal best_score, best_z
        _, linear, quadratic = transform(z)
        a, score = ray_factors(b, linear, quadratic)
        if score < best_score:
            best_score, best_z = score, z.copy() * a

    iterations = 0

    def callback(z):
        nonlocal iterations
        iterations += 1
        if iterations % 200 == 0:
            track(z)

    result = minimize(
        fun,
        np.zeros(len(free)),
        method="L-BFGS-B",
        jac=True,
        bounds=bounds,
        callback=callback,
        options={
            "maxiter": budget,
            "maxcor": 7,
            "ftol": 1e-16,
            "gtol": 1e-12,
            "maxls": 30,
        },
    )
    track(result.x)
    if best_z is None:
        return []
    return [
        [int(i), move]
        for i, z in zip(free, best_z, strict=True)
        if (move := round(z * (r * d)))
    ]
