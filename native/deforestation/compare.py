"""A test, not a proof: the rule once more in plain Python with exact fractions, on random small maps.

compare.py [CASES] [SEED]. The regions fill in Python by sorting the rates, not by rounds. Some years
lie at the ends of 64 bits. Files of a wrong length have to be refused with exit code 2."""
import pathlib, random, struct, subprocess, sys
from collections import Counter
from fractions import Fraction as Q
out = pathlib.Path(__file__).resolve().parent.parent/'build'/'deforestation'
P = 625_000_000
COLS = ('inside', 'division', 's1', 's2', 's3', 'd1', 'd2', 'd3')

def valid(m):
    t1, t2, t3 = m['years']
    if not (1 <= m['n'] <= 1 << 24 and t1 < t2 < t3 and t3 - t1 <= 100 and m['gap'] in (0, 1, 2) and 1 <= m['ahead'] <= 100): return False
    for v in m['pixels']:
        if v[0] == 0: continue
        if v[0] != 1 or not 0 <= v[1] <= 999: return False
        for s, d in zip(v[2:5], v[5:8]):
            if s not in (-1, 0, 1) or (s == 0 and d != 0) or (s == 1 and not 25 <= d <= 100_000): return False
    return True

def cls(N, d): return 1 if d >= N else next(i for i in range(1, 30) if d**29 >= N**(29-i) * 25**i) + 1

def stage(m, N, sa, sb, da, now, dn, T):
    px = [v for v in m['pixels'] if v[0] == 1]
    A, L = Counter(), Counter()
    for v in px:
        if v[sa] == 1 and v[sb] != -1:
            r = (cls(N, v[da]), v[1]); A[r] += 1; L[r] += v[sb] == 0
    regions = Counter((cls(N, v[dn]), v[1]) for v in px if v[now] == 1)
    res = {'T': T, 'table': [(*r, L[r], A[r]) for r in sorted(A)], 'region': [(*r, regions[r]) for r in sorted(regions)]}
    table = {c for c, _ in A}
    rate = {}
    for r in regions:
        c = r[0]
        if A[r]: rate[r] = (c, L[r], A[r]); continue
        if c not in table:
            higher = [e for e in table if e > c]
            if not table or m['gap'] == 0: res['status'] = 3; return res
            if m['gap'] == 1: c = min(table, key=lambda e: (abs(e - c), -e))
            else: c = min(higher) if higher else max(table)
        rate[r] = (c, sum(L[q] for q in A if q[0] == c), sum(A[q] for q in A if q[0] == c))
    if T > P * sum(regions[r] for r in regions if rate[r][1] > 0): res['status'] = 4; return res
    f = {r: Q(rate[r][1], rate[r][2]) for r in regions}
    left, weight, exact = Q(T), sum(regions[r] * f[r] for r in regions), {}
    for r in sorted(regions, key=lambda r: -f[r]):          # the highest rate fills first
        exact[r] = min(Q(P), left * f[r] / weight) if weight else Q(0)
        if exact[r] == P: left -= P * regions[r]; weight -= regions[r] * f[r]
    dens = {r: int(exact[r]) for r in regions}
    res['status'] = 0
    res['density'] = [(*r, *rate[r], dens[r]) for r in sorted(regions)]
    res['pixels'] = [-1 if v[0] == 0 or v[now] == -1 else 0 if v[now] == 0 else dens[cls(N, v[dn]), v[1]] for v in m['pixels']]
    res['rest'] = T - sum(dens[r] * regions[r] for r in regions)
    return res

def rule(m):
    if not valid(m): return {'status': 1}
    px = [v for v in m['pixels'] if v[0] == 1]
    lost = [v[5] for v in px if v[2] == 1 and v[4] == 0]
    if not lost: return {'status': 2}
    low, k = min(lost), 0
    while 1000 * sum(d < low + 25 * (k + 1) for d in lost) < 995 * len(lost): k += 1
    N = low + 25 * k + 12
    seen = sum(v[3] == 1 and v[4] == 0 for v in px)
    return {'status': 0, 'N': N, 'test': stage(m, N, 2, 3, 5, 3, 6, P * seen),
            'application': stage(m, N, 2, 4, 5, 4, 7, P * m['ahead'] * len(lost) // (m['years'][2] - m['years'][0]))}

def program(m):
    with open(out/'case.bin', 'wb') as f:
        f.write(struct.pack('<6q', m['n'], *m['years'], m['gap'], m['ahead']))
        for c in range(8): f.write(struct.pack(f'<{m["n"]}i', *(v[c] for v in m['pixels'])))
    r = subprocess.run([out/'run', out/'case.bin', out/'case.out'], capture_output=True, text=True)
    if r.returncode: return {'error': r.stderr}
    res, data, at = {}, (out/'case.out').read_bytes(), 0
    for line in r.stdout.splitlines():
        name, *v = line.split(); v = tuple(map(int, v))
        if '.' not in name: res[name] = v[0]; continue
        st, name = name.split('.'); s = res.setdefault(st, {'table': [], 'region': []})
        if name in ('table', 'region'): s[name].append(v)
        elif name == 'density': s.setdefault(name, []).append(v)
        else: s[name] = v[0]
    for st in ('test', 'application'):
        if st in res and res[st]['status'] == 0:
            res[st].setdefault('density', [])
            res[st]['pixels'] = list(struct.unpack_from(f'<{m["n"]}q', data, at)); at += 8 * m['n']
    if at != len(data): res['length'] = len(data)
    return res

def wrong_files():
    """A file with a wrong length is refused: a message, exit code 2, and nothing printed or written."""
    head = lambda n: struct.pack('<6q', n, 1, 2, 3, 0, 1)
    for data in (b'', head(1)[:47], head(1), head(1) + bytes(31), head(1) + bytes(33), head(0) + b'x', head(-1) + bytes(32), head(1 << 40), head((1 << 63) - 1)):
        (out/'case.bin').write_bytes(data); (out/'case.out').unlink(missing_ok=True)
        r = subprocess.run([out/'run', out/'case.bin', out/'case.out'], capture_output=True, text=True)
        if r.returncode != 2 or r.stdout or not r.stderr or (out/'case.out').exists(): sys.exit(f'a file of {len(data)} bytes is not refused: {r}')

def case(g):
    n = g.choice([1, 2, 5, 12, 40, 150]); divs = g.choice([1, 2, 5]); top = g.choice([26, 40, 80, 300, 100_000])
    gone, unknown = g.random(), g.choice([0, 0, .1, .4])
    def year(forest):
        if g.random() < unknown: return -1, g.choice([0, -5, 7, 10**9])
        return (1, g.randint(25, top)) if g.random() < forest else (0, 0)
    px = []
    keep = g.choice([.1, .5, .9])
    for _ in range(n):
        a = year(.8); b = year(keep if a[0] else .1); c = year(gone if b[0] else .1)
        px.append([int(g.random() < .9), g.randrange(divs) if g.random() < .9 else 999] + [a[0], b[0], c[0], a[1], b[1], c[1]])
        if not px[-1][0]: px[-1][1:] = [g.randint(-9, 2000) for _ in range(7)]
    t = g.randint(-3000, 3000); y = [t, t + g.randint(1, 40)]; y.append(y[1] + g.randint(1, 60))
    if g.random() < .1:         # years at the ends of 64 bits, and just outside 63
        t = g.choice([-1 << 63, (1 << 63) - 1 - (y[2] - y[0]), (1 << 62) - g.randint(0, 80), -(1 << 62) - g.randint(0, 80)]); y = [t + v - y[0] for v in y]
        if g.random() < .3: y[g.randrange(3)] = g.choice([-1 << 63, (1 << 63) - 1, 0])
    m = {'n': n, 'years': y, 'gap': g.randrange(3), 'ahead': g.choice([1, 1, 6, 30, 100]), 'pixels': px}
    if g.random() < .05:
        v = g.choice(px); v[g.randrange(8)] = g.choice([-2, -1, 2, 24, 1000, 100_001])
    if g.random() < .03: k = g.randrange(3); y[k] = max(-1 << 63, min((1 << 63) - 1, y[k] + g.choice([-60, 60, 1])))
    if g.random() < .02: m['gap'] = g.choice([-1, 3, 1 << 62, -1 << 63])
    if g.random() < .02: m['ahead'] = g.choice([0, 101, (1 << 63) - 1, (1 << 62) + 1])
    return m

if __name__ == '__main__':
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    wrong_files()
    g = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    seen, full, stood_in = Counter(), 0, 0
    for i in range(cases):
        m = case(g); a, b = rule(m), program(m)
        if a != b: print(m, a, b, sep='\n'); sys.exit(f'case {i} differs')
        seen[a['status']] += 1
        for st in ('test', 'application'):
            if st in a:
                seen[st, a[st]['status']] += 1
                for d in a[st].get('density', []): full += d[-1] == P; stood_in += d[0] != d[2]
    print('wrong files refused;', cases, 'cases agree;', dict(seen), 'full regions', full, 'rates from another class', stood_in)
