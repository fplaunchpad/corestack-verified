"""compute_spei.R and the lines of SPEI 1.8.1, TLMoments, lmomco and lmom that it reaches, in 64-bit numbers with an input of 32 bits, written from reading them, against the runner.
usage: like_r.py RUNNER SEED COUNT.  The input of the runner is the same balance in thousandths of a mm."""
import math, random, subprocess, sys, tempfile, pathlib
import numpy as np
from scipy.special import ndtri
PI = 3.141592653589793238
def one(l, xs):
    m = len(l); nan = [math.nan] * len(xs)
    if m == 0: return nan
    sd = float(np.std(np.array(l, dtype=np.longdouble), ddof=1)) if m > 1 else math.nan
    if math.isnan(sd) or sd == 0 or m < 4: return nan
    s = sorted(l); b = []
    for r in range(3):
        f = 1.0
        for k in range(m, m - r - 1, -1): f /= k
        t = 0.0
        for j in range(1, m + 1):
            w = 1.0
            for i in range(1, r + 1): w *= j - i
            t += w * s[j - 1]
        b.append(t * f)
    l1, l2, l3 = b[0], -b[0] + 2 * b[1], b[0] - 6 * b[1] + 6 * b[2]
    if l2 <= 0 or abs(l3 / l2) >= 1: return nan
    g = -(l3 / l2)
    if abs(g) <= 1e-6: xi, al, g = l1, l2, 0.0
    else: gg = g * PI / math.sin(g * PI); al = l2 / gg; xi = l1 - al * (1 - gg) / g
    out = []
    for x in xs:
        if g == 0: y = (x - xi) / al
        else: a = max(0.0, 1 - g * (x - xi) / al); y = -1 / g * (math.log(a) if a > 0 else -math.inf)
        p = 1 / (1 + (math.exp(-y) if -y < 709 else math.inf)); out.append(float(ndtri(p)))
    return out
def spei(v, first, a0, a1):
    x = [math.nan if e is None else float(np.float32(e / 1000)) for e in v]; n = len(x); Y = n // 12; out = []
    for K in (1, 3, 12):
        s = x if K == 1 else [math.nan if i < K - 1 else sum(x[i - K + 1:i + 1]) for i in range(n)]; z = [math.nan] * n
        for c in range(12):
            l = [s[i] for i in range(c, n, 12) if a0 <= first + i // 12 <= a1 and not math.isnan(s[i])]; at = [i for i in range(c, n, 12) if not math.isnan(s[i])]
            for i, w in zip(at, one(l, [s[i] for i in at])): z[i] = w
        out += z[:12 * Y] if K == 1 else [z[i] for i in range(12 * Y) if (i + 1) % 3 == 0] if K == 3 else z[17::12]
    return out
r = random.Random(int(sys.argv[2])); qs = []
for _ in range(int(sys.argv[3])):
    first = r.choice((2004, 2004, 2001, 2010)); Y = r.choice((21, 21, 10, 5)); dry = r.choice((.5, .9, 0))
    kind = r.choice(('rain', 'rain', 'rain', 'same', 'one off')); lost = r.choice((0, 0, .01, .2))
    v = [round(1000 * ((0 if r.random() < dry else r.gammavariate(.8, 120)) - r.uniform(60, 190))) for _ in range(12 * Y + 6)]
    if kind == 'same': v = [r.choice((-100, -200)) * 1000 - 1 for _ in v]
    if kind == 'one off': v = [-(100 + i % 12) * 1100 if i // 12 != 2 else 7000 + i for i in range(len(v))]
    v = [None if r.random() < lost else x for x in v]; qs.append((kind, first, v))
with tempfile.TemporaryDirectory() as t:
    i, o = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'
    i.write_text(''.join(' '.join(['M' if e is None else str(e) for e in [f, 2004, 2024, 4, 100, 1, 800, *v]]) + '\n' for _, f, v in qs)); subprocess.run([sys.argv[1], i, o], check=True, capture_output=True); got = o.read_text().splitlines()
n = {}; seen = 0
for (kind, f, v), g in zip(qs, got):
    w = g.split()[1:]; z = spei(v, f, 2004, 2024); assert len(w) == 4 * len(z)
    for j, x in enumerate(z):
        k, why, cut, m = w[4 * j:4 * j + 4]
        if k == 'M': key = 'no value in both' if math.isnan(x) else f'reason {why}, but R has a value'
        elif math.isnan(x): key = 'an index, but no value in R'
        elif math.isinf(x): key = 'infinite in R, cut here on the same side' if cut == '1' and (x > 0) == (int(k) > 0) else 'infinite in R, other here'
        else: key = 'same' if min(800, max(-800, math.floor(100 * x + .5))) == int(k) else 'one apart' if abs(100 * x - int(k)) < .51 else 'other'
        n[kind, key] = n.get((kind, key), 0) + 1
        if key in ('other',) or 'but' in key or 'other here' in key:
            seen += 1
            if seen < 12: print(kind, f, 'place', j, 'R', x, 'here', k, why, cut, m)
for k, c in sorted(n.items()): print(c, *k)
