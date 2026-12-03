"""Path resolution, exact tree traversal, and Arb environment for frozen inputs."""

import hashlib
import json
import os
import sys
from fractions import Fraction as F
from importlib import import_module
from pathlib import Path

ROOT = Path(__file__).resolve().parent
EXP = Path(os.environ.get('ERDOS36_EXPERIMENT_DIR', ROOT.parents[4])).resolve()
M = EXP / '.intermediates/purity/stopped-067/mult'
C = EXP / '.results/certificates/purity/multiplier-066'
sys.path.insert(0, str(M))
HASH = '8676aa1607980b8ed093d4ccc17c99fc6f70f053f0508886b8e3db00fb6a8f0a'


def checked(path, digest):
    blob = path.read_bytes()
    assert hashlib.sha256(blob).hexdigest() == digest, path
    return json.loads(blob)


def rootbox(data):
    return {int(k): tuple(map(F, r)) for k, r in data['root'].items()}


def halve(box, split, bit):
    m, c = split
    assert c in ('E', 'O') and bit in ('0', '1')
    j = 2 if c == 'O' else 0
    row = list(box[m])
    row[j + (bit == '0')] = (row[j] + row[j + 1]) / 2
    return {**box, m: tuple(row)}


def lookup(data, path):
    b, n = rootbox(data), data['tree']
    for c in path:
        b = halve(b, n['split'], c)
        n = n['lo' if c == '0' else 'hi']
    return n, b


def walk(data, skip_window=False):
    def rec(n, b, p):
        if 'leaf' in n:
            yield p, n, b
            return
        if skip_window and n.get('window'):
            return
        assert not n.get('window')
        for c, k in [('0', 'lo'), ('1', 'hi')]:
            yield from rec(n[k], halve(b, n['split'], c), p + c)

    return rec(data['tree'], rootbox(data), '')


def init(data, target):
    v = import_module('verify_mult')  # Resolved through the bundled archive in M.
    v.ctx.threads = 1
    v.ctx.prec = v.PREC_GRAM
    n, w, mu = data['N'], F(data['omega']), data['multiplier']
    return {
        'N': n, 'omega': w, 'target': F(target),
        'Sn': [2 * v.q2arb(w * k).sin() / v.q2arb(w * k) for k in range(1, n + 1)],
        'geo': v.Geometry(n, w, list(map(F, mu['edges']))),
        'FE': [list(map(F, r)) for r in mu['FE']],
        'FO': [list(map(F, r)) for r in mu['FO']], 'stats': {'pieces': 0},
    }


def save(path, data):
    temp = ROOT / (path + '.writing')
    temp.write_text(json.dumps(data, indent=2, sort_keys=True, default=str) + '\n')
    temp.replace(ROOT / path)
