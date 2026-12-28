#!/usr/bin/env python3
"""Compares the programs with a slow and plain version of the rule on maps of chance: python3 -I compare.py PROGRAM [CASES] [SEED]

It is written from the text of the rule. Lengths in degrees and slopes are worked out with 60 digits, so [sure] is looked at too: where the exact
number is more than 1 / 10^6 mm or 1 / 10^9 of a degree from the line, the program has to be sure and right."""
import pathlib, random, struct, sys, tempfile
from decimal import Decimal as N, getcontext, ROUND_CEILING
from fractions import Fraction
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from forms import *
binary = sys.argv[1]; cases = int(sys.argv[2]) if len(sys.argv) > 2 else 400; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
rng = random.Random(seed); folder = pathlib.Path(tempfile.mkdtemp()); getcontext().prec = 60
def stop(what, got, want, data): (folder/'bad').write_bytes(data); sys.exit(f'{what}: {got} and not {want}; the input is {folder}/bad')

# {1 Real numbers}
def arctan(x):  # of a small number
    s, t, k = N(0), x, 1
    while abs(t) > N(10)**-58: s += t/k; t = -t*x*x; k += 2
    return s
PI = 4*(4*arctan(N(1)/5) - arctan(N(1)/239))
def sine(x):
    s, t, k = N(0), x, 1
    while abs(t) > N(10)**-58: s += t; t = -t*x*x/((k+1)*(k+2)); k += 2
    return s
FLAT = 1/N('298.257223563'); E2 = FLAT*(2-FLAT); E = E2.sqrt(); A = N(6_378_137_000); K = (N(3)/4).sqrt()/(1 - E2/4).sqrt()
def north(units):
    s = sine(N(units)/DEGREE*PI/180); return A*(1-E2)/(2*K)*(s/(1-E2*s*s) + ((1+E*s)/(1-E*s)).ln()/2/E)

# {1 Program A}
def axis(kind, start, size, n, down):
    if kind == 'metres': return [N(i*size) for i in range(n+1)]
    if down: top = north(start); return [top - north(start - i*size) for i in range(n+1)]
    return [A*K*PI/180*i*size/DEGREE for i in range(n+1)]
def moved(sides):
    """The source of each new row, and whether all of it is clear."""
    near = N(10)**-6; end = sides[-1]; count = max(1, int((end/25_000).to_integral_value(ROUND_CEILING))); clear = min(end % 25_000, 25_000 - end % 25_000) > near or end == end.to_integral_value()
    r = []
    for i in range(count):
        p = N(25_000*i + 12_500); r.append(next((k for k in range(len(sides)-1) if sides[k] <= p < sides[k+1]), -1))
        if any(abs(p-s) < near and s != s.to_integral_value() for s in sides): clear = False
    return r, clear
def and_(*v): return 0 if 0 in v else -1 if -1 in v else 1
def change(a, b): return 2 if -1 in (a, b) else a - b
def period(a, b): c = change(a, b); return c, {1: 1, 2: -1}.get(c, 0), {-1: 1, 2: -1}.get(c, 0)
def root(v):
    d = 0
    while (d+1)*(d+1) <= v: d += 1
    return d
def plain_maps(kind, h, w, m, x0, y0, dx, dy, regrown, border, blank, share):
    rows, sure1 = moved(axis(kind, y0, dy, h, True)); cols, sure2 = moved(axis(kind, x0, dx, w, False)); H, W = len(rows), len(cols)
    take = lambda k, i, j: m[k][rows[i]*w + cols[j]] if rows[i] >= 0 and cols[j] >= 0 else (0 if k < 2 else -1)
    r = {'rows': rows, 'cols': cols}; cells = {}
    for i in range(H):
        for j in range(W):
            inside, division, a, b, c = (take(k, i, j) for k in range(5)); t = (a, b, c) if regrown else (a, and_(a, b), and_(a, b, c))
            cells[i, j] = [inside, division, a, b, c, *t]
            for q in ((a, b, c), t): cells[i, j] += [*period(q[0], q[1]), *period(q[1], q[2]), *period(q[0], q[2])]
    for y in range(3):
        edge = [p for p, v in cells.items() if (border and not v[0]) or v[5+y] == 0 or (blank and v[5+y] == -1)]
        s = set(edge); far = {p: 0 if p in s else -1 if v[5+y] == -1 or not edge else root(625*min((p[0]-i)**2 + (p[1]-j)**2 for i, j in edge)) for p, v in cells.items()}
        for p in cells: cells[p] = cells[p] + [far[p]]
    lost = [v[26] for v in cells.values() if v[0] and v[5] == 1 and v[7] == 0]
    if not lost: limit = 'no loss'
    elif lost[0] == -1: limit = 'no edge'
    else:
        k = 0
        while 1000*sum(d < min(lost) + 25*(k+1) for d in lost) < share*len(lost): k += 1
        limit = f'threshold {min(lost) + 25*k + 12}'
    for k, name in enumerate(NAMES): r[name] = [[cells[i, j][k] for j in range(W)] for i in range(H)]
    return r, limit, sure1 and sure2
def one_maps():
    kind = rng.choice(('metres', 'degrees')); h, w = rng.randint(1, 9), rng.randint(1, 9); n = h*w; odd = rng.choice((0.05, 0.3))
    states = [rng.choices((1, 0, -1), (1, odd, odd/2), k=n)]
    for _ in range(2): states.append([v if rng.random() > odd else rng.choice((0, 1, -1)) for v in states[-1]])
    m = [[int(rng.random() > odd/2) for _ in range(n)], [rng.randrange(1000) for _ in range(n)], *states]
    a = dict(regrown=rng.randrange(2), border=rng.randrange(2), blank=rng.randrange(2), share=rng.choice((1, 500, 995, 1000, rng.randint(1, 1000))))
    if kind == 'metres': a |= dict(x0=rng.randint(-9, 9), y0=rng.randint(-9, 9), dx=rng.choice((25_000, 30_000, 12_500, 37_500, rng.randint(6_000, 90_000))), dy=rng.choice((25_000, 30_000, 50_000, rng.randint(6_000, 90_000))))
    else: a |= dict(x0=rng.randint(-180*DEGREE, 179*DEGREE), dx=rng.randint(6*10**10, 9*10**11), dy=rng.randint(6*10**10, 9*10**11), y0=rng.choice((60*DEGREE, 0, 10**11, rng.randint(-59*DEGREE, 60*DEGREE))))
    data = maps_file(kind, h, w, m, **a); code, page, out = run(binary, 'maps', data, folder)
    if code: stop('maps', (code, page), 'made', data)
    got = read_maps(page, out); want, limit, clear = plain_maps(kind, h, w, m, **a)
    if clear and not got['sure']: stop('maps, sure', False, True, data)
    if kind == 'metres' and not got['sure']: stop('maps, sure with metres', False, True, data)
    if got['sure']:
        for k in want:
            if got[k] != want[k]: stop(f'maps, {k}', got[k], want[k], data)
        if got['limit'] != limit: stop('maps, limit', got['limit'], limit, data)

# {1 Program B}
def one_classes():
    n = rng.choice((1, 2, 3, 30, 60, rng.randint(1, 60))); big = rng.choice((3, 100, 10**6, 10**9)); size = rng.randint(1, 30); top = rng.choice((0, big))
    risk = [rng.choice((-1, 0, big, rng.randint(0, big), rng.randint(0, big), rng.randint(0, big))) for _ in range(size)]; use = [int(rng.random() < 0.8) for _ in range(size)]
    known = [v for v, u in zip(risk, use) if u and v >= 0]; V = 0 if not known else top or max(known)
    data = classes_file(n, top, risk, use); code, page, out = run(binary, 'classes', data, folder)
    if known and V == 0:
        if (code, page) != (2, ['refused zero']): stop('classes', (code, page), 'refused zero', data)
        return
    want = [0 if not u else -1 if v < 0 else n if v == V else n + 1 - next(j for j in range(1, n+1) if 2**j * V**n >= (2*V - v)**n) for v, u in zip(risk, use)]
    if (code, page) != (0, [f'made {size} {V}']): stop('classes', (code, page), V, data)
    if list(struct.unpack(f'<{size}b', out)) != want: stop('classes', list(struct.unpack(f'<{size}b', out)), want, data)

# {1 Program C}
def tangent(x): s = sine(x); return s/(1-s*s).sqrt()
def degrees_of(q):
    """The angle in thousandths of a degree with the tangent whose square is q, by halving."""
    if q == 0: return N(0)
    t = (N(q.numerator)/N(q.denominator)).sqrt(); low, high = N(0), PI/2
    for _ in range(110):
        m = (low+high)/2
        if tangent(m) <= t: low = m
        else: high = m
    return low*180_000/PI
def one_slope():
    h, w = rng.randint(1, 5), rng.randint(1, 5); step = rng.choice((3, 1000, 1_000_000)); base = rng.choice((0, -100_000)); M = -1_000_000
    z = [[M if rng.random() < 0.15 else min(1_000_000, base + rng.randint(0, step)) for _ in range(w)] for _ in range(h)]
    sizes = lambda: [rng.choice((1000, 30_000, 1_000_000, rng.randint(1000, 1_000_000))) for _ in range(h)]; east, south = sizes(), sizes()
    data = slope_file(h, w, east, south, [v for r in z for v in r]); code, page, out = run(binary, 'slope', data, folder)
    if (code, page) != (0, [f'made {h} {w}']): stop('slope', (code, page), 'made', data)
    at = lambda r, c: z[r][c] if 0 <= r < h and 0 <= c < w and z[r][c] != M else None
    def side(a, own, b, size): return None if a is None and b is None else Fraction(10*(b-a), 2*size) if None not in (a, b) else Fraction(10*(own-a if b is None else b-own), size)
    for i, (s, sure) in enumerate(struct.iter_unpack('<ib', out)):
        r, c = divmod(i, w); own = at(r, c); x = own is not None and side(at(r, c-1), own, at(r, c+1), east[r]); y = own is not None and side(at(r-1, c), own, at(r+1, c), south[r])
        if own is None or x is None or y is None:
            if (s, sure) != (M, 1): stop('slope', (s, sure), 'missing', data)
            continue
        v = degrees_of(x*x + y*y); line = abs((v % 1) - N('0.5')) < N(10)**-6
        if s != int(v + N('0.5')) and not line: stop('slope', s, v, data)
        if not sure and not line: stop('slope, sure', sure, v, data)
for i in range(cases):
    one_maps(); one_classes(); one_slope()
print(f'{cases} maps, {cases} lists of risks and {cases} maps of heights agree with the plain version')
