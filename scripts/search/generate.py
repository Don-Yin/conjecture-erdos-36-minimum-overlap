"""Rebuild the 18,816-cell certificate from v1.0.0 and replay or rediscover the moves."""

import argparse
import hashlib
import json
import os
from fractions import Fraction
from itertools import accumulate, pairwise
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SEED = "data/v1.0.0.json"
SEED_SHA = "b1216ee98fe7a6df778a0509c68cabc64eee575510ca83bb5338fe236bfdb630"
WITNESS_SHA = "6f21ce102bfe1189abba1c2e3323c0684deabbc1940d6c006278256bd46fbee8"
D = 2**24
# (edge length, target decrease, iteration budget): five coarse rounds, then four fine.
PLAN = [
    (1, 3e-9, 1200),
    (1, 8e-9, 1800),
    (1, 8e-9, 1800),
    (3, 4e-9, 800),
    (1, 4e-9, 1000),
    (1, 1e-9, 2000),
    (1, 5e-10, 1800),
    (2, 4e-10, 1200),
    (1, 3e-10, 1000),
]


def scores(q, d):
    """Extract every signed-lag coefficient by carry-free integer multiplication."""
    n = len(q)
    if not (
        n > 0
        and n % 2 == 0
        and d > 0
        and min(q) >= 0
        and max(q) <= d
        and 2 * sum(q) == n * d
    ):
        raise ValueError(f"invalid heights: n={n}, d={d}, mass={sum(q)}")
    width = ((n * d * d).bit_length() + 7) // 8

    def pack(xs):
        return int.from_bytes(
            b"".join(x.to_bytes(width, "little") for x in xs), "little"
        )

    product = (pack(q) * pack(d - x for x in reversed(q))).to_bytes(
        (2 * n - 1) * width, "little"
    )
    events = [
        int.from_bytes(product[i : i + width], "little")
        for i in range(0, len(product), width)
    ]
    if sum(events) != (n * d // 2) ** 2:
        raise ValueError(f"sum of {len(events)} coefficients disagrees with mass")
    return events


def load_json(name, expected_sha=None):
    raw = (ROOT / name).read_bytes()
    if (
        expected_sha is not None
        and (digest := hashlib.sha256(raw).hexdigest()) != expected_sha
    ):
        raise ValueError(f"{name}: got SHA-256 {digest}, expected {expected_sha}")
    try:
        return json.loads(raw)
    except ValueError as exc:
        raise ValueError(f"invalid JSON in {name}: {exc}") from exc


def folded_seed():
    """Average adjacent v1.0.0 cells; round cumulative, not individual, heights."""
    seed = load_json(SEED, SEED_SHA)
    q, old_d = seed["values"], seed["denominator"]
    # 2*old_d is the denominator of each unrounded pair average.
    prefixes = list(accumulate(q, initial=0))[::2]
    rounded = [(x * D + old_d) // (2 * old_d) for x in prefixes]
    return [b - a for a, b in pairwise(rounded)]


def apply(q, stride, moves):
    """Each nonzero integer flow moves equal height out of and into one cell."""
    v = q.copy()
    prev = -1
    for i, flow in moves:
        if (
            type(i) is not int
            or type(flow) is not int
            or not prev < i < len(q) - stride
            or not flow
        ):
            raise ValueError(
                f"invalid or unordered edge {i}, stride {stride}, flow {flow}"
            )
        v[i] += flow
        v[i + stride] -= flow
        prev = i
    return v


def compact(data):
    return (json.dumps(data, separators=(",", ":")) + "\n").encode("ascii")


def generate(out, search):
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError(f"output directory must be empty: {out}")
    propose = None
    rounds = []
    if search:
        for key in (
            "OPENBLAS_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS",
            "OMP_NUM_THREADS",
            "MKL_NUM_THREADS",
        ):
            os.environ[key] = "1"
        from fit import propose
    else:
        rounds = load_json("data/accepted-transfers.json")
        if len(rounds) != len(PLAN):
            raise ValueError(f"expected {len(PLAN)} transfer lists, got {len(rounds)}")

    q = folded_seed()
    t = scores(q, D)
    audit = {
        "seed": SEED,
        "seed_sha256": SEED_SHA,
        "N": len(q),
        "denominator": D,
        "signed_lag_count": len(t),
        "folded_peak": str(max(t)),
        "rounds": [],
    }
    accepted = []
    for idx, (stride, gain, budget) in enumerate(PLAN):
        old = max(t)
        moves = (
            propose(q, D, t, gain, budget, stride)
            if propose is not None
            else rounds[idx]
        )
        if moves:
            candidate = apply(q, stride, moves)
            next_t = scores(candidate, D)
            if max(next_t) < old:
                q, t = candidate, next_t
            elif search:
                moves = []
            else:
                raise ValueError(
                    f"round {idx + 1}: replayed peak {max(next_t)} is not below {old}"
                )
        peak = max(t)
        lag = t.index(peak) - (len(q) - 1)
        audit["rounds"].append(
            {
                "stride": stride,
                "target_gain": gain,
                "budget": budget,
                "transfers": len(moves),
                "old_peak": str(old),
                "peak": str(peak),
                "lag": lag,
                "ties": t.count(peak),
            }
        )
        accepted.append(moves)
        print(
            f"[{idx + 1}/{len(PLAN)}] {len(moves)} transfers; peak {peak} at lag {lag}",
            flush=True,
        )

    bound = Fraction(max(t), (len(q) // 2) * D**2)
    cert = {
        "N": len(q),
        "denominator": D,
        "values": q,
        "exact_upper_bound": {
            "numerator": str(bound.numerator),
            "denominator": str(bound.denominator),
        },
    }
    raw = compact(cert)
    (out / "refined.json").write_bytes(raw)
    (out / "audit.json").write_bytes(
        (json.dumps(audit, indent=2) + "\n").encode("ascii")
    )
    if search:
        (out / "accepted-transfers.json").write_bytes(compact(accepted))
    digest = hashlib.sha256(raw).hexdigest()
    if digest != WITNESS_SHA:
        raise ValueError(
            f"output {digest} is not the published witness {WITNESS_SHA}; see {out}"
        )
    print(f"reproduced {bound}; SHA-256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new or empty output directory")
    parser.add_argument(
        "--search",
        action="store_true",
        help="fit new moves instead of reading the released lists",
    )
    args = parser.parse_args()
    generate(args.output, args.search)
