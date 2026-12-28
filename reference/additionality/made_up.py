"""Made-up inputs for rule_1.py and rule_2.py.

    python made_up.py SEED [COUNT] [FILE]

Makes COUNT cases (default 1500) for each of the programs A, B, C and for rule 2, and a few
fixed ones at the limits. Prints how often each branch is reached; a name with count 0 was
not reached. FILE gets one JSON object in a line: the program, the inputs, and the answer or
the reason of the refusal.

For `degrees` and for slopes each case is computed a second time with coarser bounds, of
about the width that the rule allows. The two have to agree wherever both are sure, and
where the coarse one is not sure its number may not be the larger one.
"""
import hashlib
import json
import math
import random
import sys
from collections import Counter
from fractions import Fraction

import rule_1 as one
import rule_2 as two

D, P, M, N = one.DEGREE, two.P, two.M, one.MISSING
COARSE_GRID, COARSE_SLOPE = 19, 13          # decimal places
reached = Counter()
records = []

EXPECTED = {
    'A': '''degrees|metres|a source row used twice|a source row left out|a last row without a source
a last column without a source|a centre on a line|a row within 0.000001 mm of a line
a column within 0.000001 mm of a line|a size within 0.000001 mm of a step
coarse bounds not sure|south of the equator|across the equator|side at 180 W|side at 180 E|side at 60 N|side at 60 S
regrown 0|regrown 1|border 0|border 1|blank 0|blank 1|share 1|share 995|share 1000
no pixel inside|division 999|state changed by step 1|state 1 changed to -1|state 1 changed to 0|state -1 changed to 0
change 1|change -1|change 0|change 2|gain in the states of step 1|0 to -1|-1 to 0|-1 to -1
distance -1 not known|distance -1 no edge|distance 0 forest outside|distance 0 not known|distance 25
distance not a multiple of 25|distance above 1000|a known distance outside|forest beside a gap, blank 0
a number|no loss|no edge|exactly the share|a loss on the start of a bin|an empty bin before the threshold
threshold not in the first bin|A1 H|A1 W|A2 dx|A2 dy|A3|A4 regrown|A4 border|A4 blank|A4 share
A5 inside|A5 division|A5 s1|A5 s2|A5 s3|A6 inside|A6 division|A6 s1|A6 s2|A6 s3|A7'''
    , 'B': '''n 1|n 60|top 0|top given|top 1000000000|V is a risk with use 1|risk 0|risk is V|risk one below a limit
risk one above a limit|class 1|class n|use 0|risk not known|use 0 and above top|V 0
B1 none|B1 too many|B2|B3 n|B4 top|B5 risk|B6 use|B7|B8'''
    , 'C': '''two neighbours in the row|right only|left only|none in the row|two in the column|below only|above only
none in the column|own height missing|a gap beside|slope 0|slope 1|slope above 89990|height -100000|height 1000000
size 1000|size 1000000|sizes differ by row|within 0.000000001 degree of a half step|coarse bounds not sure
C1 H|C1 W|C2 east|C2 south|C3 east|C3 south|C4|C5'''
    , 'R': '''period 1|period 2|whole 0|whole 1|hectares 1|hectares 1000000|side odd|side even|a tie between points
no cell found|none kept|one kept|several kept|kept below full with whole 0|exactly 99.9%|above 99.9% and below top
full cell not at the corner|counted 0 in a kept cell|counted below size|residual above 0|residual below 0|residual 0
loss not known in a cell|density -1 in a cell|density -2 in a cell|density P
code 0|code 1|code 2|code 3|code -1 by late|code -1 by early|code -1 by first|late 1 and early -1
unjudged by loss|unjudged by density|not able but lost|error M|error -1000000|error 0|error above 1000000
error a half, above 0|error a half, below 0|observed share a half|predicted share a half|shares M|share 1000000
1 H|1 W|1 pixels|2 period|2 hectares|2 whole|3 inside|3 first|3 start|3 early|3 late|3 density
4 inside|4 first|4 start|4 early|4 late|4 density'''}


def hit(program, name, times=1):
    assert name in EXPECTED[program].replace('\n', '|').split('|'), (program, name)
    reached[program, name] += bool(times)


def grid(r, H, W, values, weights=None):
    return [r.choices(values, weights, k=W) for _ in range(H)]


def spoil(r, m, bad):
    """A copy with one value replaced."""
    m = [list(row) for row in m]
    y = r.randrange(len(m))
    m[y][r.randrange(len(m[y]))] = bad
    return m


def reshape(r, m):
    """A copy with another number of rows, or one row with another length."""
    m = [list(row) for row in m]
    if not m or not all(m):               # already without a row, or with an empty one
        return m + [[0]]
    how = r.randrange(4)
    if how == 0:
        m.append(list(m[0]))
    elif how == 1:
        m.pop()
    elif how == 2:
        m[r.randrange(len(m))].append(0)
    else:
        m[r.randrange(len(m))].pop()
    return m


def record(program, given, answer, keep=True):
    if keep:
        records.append(json.dumps({'program': program, **given, 'answer': answer}))


def attempt(program, f, given, keep=True):
    try:
        out = f(**given)
    except (one.Refused, two.Refused) as e:
        hit(program, e.reason)
        record(program, given, {'refused': e.reason}, keep)
        return None
    record(program, given, out, keep)
    return out


# ---------------------------------------------------------------- program A

UNIT_MM = one.width_of(1).low()


def near_line(r, y0):
    """dx, dy so that a line of the source lies within a unit or so of a centre, or of the
    end of a new pixel."""
    c, q = r.randint(1, 4), 12_500 * r.randint(1, 6)
    dx = int(q / (UNIT_MM * c)) + r.randint(0, 1)
    c, q = r.randint(1, 4), 12_500 * r.randint(1, 6)
    low, high = 1, D
    top = one.north(y0).low()
    while high - low > 1:
        mid = (low + high) // 2
        if top - one.north(y0 - c * mid).low() <= q:
            low = mid
        else:
            high = mid
    return dx, low + r.randint(0, 1)


def case_a(r):
    kind = r.choice(['metres', 'degrees'])
    H, W = r.randint(1, 7), r.randint(1, 7)
    x0 = y0 = 0
    if kind == 'metres':
        size = lambda: r.choice([30_000, 37_500, 25_000, 12_500, 10_000, 50_000, 1,
                                 r.randint(1, 60_000)])
        dx, dy = size(), size()
        if r.random() < 0.05:
            H, W, dx, dy = 1, r.randint(1, 2), 10**6, r.choice([10**6, 25_000])
        elif r.random() < 0.2:
            H, W, dx, dy = r.randint(1, 2), r.randint(30, 60), 25_000, 25_000
        if r.random() < 0.5:
            x0, y0 = r.randint(-10**20, 10**20), 10**20      # not read
    else:
        size = lambda: r.randint(5 * 10**10, 5 * 10**11)
        dx, dy = r.choice([(3 * D // 10_000,) * 2, (size(), size())])
        y0 = r.choice([27 * D // 2, 34 * D, 0, 60 * D - 1, r.randint(-59 * D, 60 * D)])
        x0 = r.choice([78 * D, r.randint(-179 * D, 179 * D)])
        if r.random() < 0.4:
            dx, dy = near_line(r, y0)
        side = r.random()
        if side < 0.05:
            x0 = -180 * D
        elif side < 0.1:
            x0 = 180 * D - W * dx
        elif side < 0.15:
            y0 = 60 * D
        elif side < 0.2:
            y0 = -60 * D + H * dy
        elif side < 0.3:
            y0 = dy * r.randint(0, H)
    p = r.choice([0.1, 0.5, 1])
    forest = r.choice([(1, 6, 1), (0, 1, 0), (0, 8, 1), (1, 1, 1), (0, 1, 1), (3, 1, 0)])
    maps = {'inside': grid(r, H, W, [1, 0], [p, 1 - p]),
            'division': grid(r, H, W, [0, 1, 999]),
            's1': grid(r, H, W, [0, 1, -1], forest)}
    for s in 's2', 's3':
        maps[s] = grid(r, H, W, [0, 1, -1], r.choice([forest, (3, 2, 1)]))
    if W >= 30:
        maps['s1'] = [[0] + [1] * (W - 1) for _ in range(H)]
        maps['inside'] = grid(r, H, W, [1, 0], [20, r.choice([0, 1])])
    g = {'kind': kind, 'H': H, 'W': W, 'x0': x0, 'y0': y0, 'dx': dx, 'dy': dy, **maps,
         'regrown': r.randint(0, 1), 'border': r.randint(0, 1), 'blank': r.randint(0, 1),
         'share': r.choice([1, 500, 500, 500, 995, 1000, r.randint(1, 1000)])}
    if r.random() < 0.25:
        for _ in range(r.choice([1, 1, 2])):
            spoil_a(r, g)
    return g


def spoil_a(r, g):
    what = r.choice(['H', 'W', 'dx', 'dy', 'side', 'side', 'arg', 'arg', 'arg'] + ['shape', 'value'] * 4)
    if what in 'HW':
        g[what] = r.choice([0, -1, 10**6 + 1])
    elif what in ('dx', 'dy'):
        g[what] = r.choice([0, -1] + [10**6 + 1] * (g['kind'] == 'metres'))
    elif what == 'side':
        g['kind'] = 'degrees'
        k, v = r.choice([('x0', -180 * D - 1), ('y0', 60 * D + 1),
                         ('x0', 180 * D - g['W'] * g['dx'] + 1), ('y0', -60 * D + g['H'] * g['dy'] - 1)])
        g[k] = v
    elif what == 'arg':
        k = r.choice(['regrown', 'border', 'blank', 'share'])
        g[k] = r.choice([-1, 1001] + [2] * (k != 'share') + [0] * (k == 'share'))
    else:
        k = r.choice(one.NAMES)
        if what == 'shape':
            g[k] = reshape(r, g[k])
        elif all(g[k]):
            low, high = one.VALUES[k]
            g[k] = spoil(r, g[k], r.choice([low - 1, high + 1]))


def check_grid(kind, H, W, y0, dx, dy, rows, columns, sure):
    """Against the coarse bounds, and how near the lines are."""
    if kind == 'metres':
        assert sure
        mids = lambda n: {25_000 * i + 12_500 for i in range(n)}
        hit('A', 'a centre on a line', bool({r * dy for r in range(H + 1)} & mids(len(rows))
                                            or {c * dx for c in range(W + 1)} & mids(len(columns))))
        return
    assert sure
    r2, c2, sure2 = one.new_grid(kind, H, W, y0, dx, dy, COARSE_GRID)
    hit('A', 'coarse bounds not sure', not sure2)
    if sure2:
        assert (r2, c2) == (rows, columns)
    assert len(r2) <= len(rows) and len(c2) <= len(columns)
    assert all(a <= b for a, b in zip(r2 + c2, rows[:len(r2)] + columns[:len(c2)]))
    L = one.Lengths(kind, y0, dx, dy, one.DIGITS)
    gap = lambda v, step: abs(v / step - round(v / step)) * step
    close = Fraction(1, 10**6)
    if H <= 7 and W <= 7:
        down, east = [L.down(i)[0] for i in range(1, H + 1)], [L.east(i)[0] for i in range(1, W + 1)]
        hit('A', 'a row within 0.000001 mm of a line', any(gap(v - 12_500, 25_000) < close for v in down))
        hit('A', 'a column within 0.000001 mm of a line', any(gap(v - 12_500, 25_000) < close for v in east))
        hit('A', 'a size within 0.000001 mm of a step', min(gap(down[-1], 25_000), gap(east[-1], 25_000)) < close)


def look_a(g, a):
    h = lambda name, times=1: hit('A', name, times)
    kind, H, W, y0, dx, dy = (g[k] for k in ('kind', 'H', 'W', 'y0', 'dx', 'dy'))
    rows, columns = a['rows'], a['columns']
    check_grid(kind, H, W, y0, dx, dy, rows, columns, a['sure'])
    h(kind)
    h('a source row used twice', any(x == y >= 0 for x, y in zip(rows, rows[1:])))
    h('a source row left out', len(set(rows) - {-1}) < H)
    h('a last row without a source', rows[-1] == -1)
    h('a last column without a source', columns[-1] == -1)
    assert -1 not in rows[:-1] + columns[:-1]
    if kind == 'degrees':
        h('south of the equator', y0 <= 0)
        h('across the equator', y0 > 0 > y0 - H * dy)
        h('side at 180 W', g['x0'] == -180 * D)
        h('side at 180 E', g['x0'] + W * dx == 180 * D)
        h('side at 60 N', y0 == 60 * D)
        h('side at 60 S', y0 - H * dy == -60 * D)
    for k in 'regrown', 'border', 'blank':
        h(f'{k} {g[k]}')
    if g['share'] in (1, 995, 1000):
        h(f'share {g["share"]}')
    inside = a['maps']['inside']
    h('no pixel inside', not any(map(any, inside)))
    h('division 999', any(999 in r for r in a['maps']['division']))
    cells = [(r, c) for r in range(len(rows)) for c in range(len(columns))]
    for given, used in zip((a['maps'][s] for s in ('s1', 's2', 's3')), a['states']):
        for r, c in cells:
            x, y = given[r][c], used[r][c]
            if x != y:
                h('state changed by step 1')
                h(f'state {x} changed to {y}')
    for name in 'changes given', 'changes':
        for period in a[name]:
            for r, c in cells:
                v = period['change'][r][c]
                h(f'change {v}')
                assert period['loss'][r][c] == (1 if v == 1 else -1 if v == 2 else 0)
                assert period['gain'][r][c] == (1 if v == -1 else -1 if v == 2 else 0)
                if name == 'changes':
                    h('gain in the states of step 1', v == -1)
                    assert g['regrown'] or v != -1
    s = [a['maps'][k] for k in ('s1', 's2', 's3')]
    for x, y in ((0, 1), (1, 2), (0, 2)):
        for r, c in cells:
            pair = s[x][r][c], s[y][r][c]
            if pair in ((0, -1), (-1, 0), (-1, -1)):
                h('{} to {}'.format(*pair))
    for state, far in zip(a['states'], a['distances']):
        edges = [(r, c) for r, c in cells if (g['border'] and not inside[r][c]) or state[r][c] == 0
                 or (g['blank'] and state[r][c] == -1)]
        for r, c in cells:
            v = far[r][c]
            # the words of section 5 once more, over all edge pixels
            if len(cells) * len(edges) < 4000:
                m = min(((r - y)**2 + (c - x)**2 for y, x in edges), default=None)
                want = 0 if (r, c) in edges else -1 if state[r][c] == -1 or m is None else \
                    max(d for d in range(0, 25 * (len(rows) + len(columns))) if d * d <= 625 * m)
                assert v == want
            if v == -1:
                h('distance -1 not known' if state[r][c] == -1 else 'distance -1 no edge')
            elif v == 0:
                h('distance 0 forest outside', state[r][c] == 1)
                h('distance 0 not known', state[r][c] == -1)
            else:
                h('distance 25', v == 25)
                h('distance not a multiple of 25', v % 25 > 0)
                h('distance above 1000', v > 1000)
                h('a known distance outside', inside[r][c] == 0)
                h('forest beside a gap, blank 0', not g['blank'] and any(
                    state[r][x] == -1 for x in (c - 1, c + 1) if 0 <= x < len(columns)))
    t = a['threshold']
    h(t if isinstance(t, str) else 'a number')
    if not isinstance(t, str):
        lost = [a['distances'][0][r][c] for r, c in cells
                if inside[r][c] and a['states'][0][r][c] == 1 and a['states'][2][r][c] == 0]
        least, k = min(lost), (t - 12 - min(lost)) // 25
        h('threshold not in the first bin', k > 0)
        h('exactly the share', 1000 * sum(d < least + 25 * k + 25 for d in lost) == g['share'] * len(lost))
        h('a loss on the start of a bin', any(d > least and (d - least) % 25 == 0 for d in lost))
        h('an empty bin before the threshold', len({(d - least) // 25 for d in lost if d < t}) < k)


def fixed_a():
    flat = lambda v, H, W: [[v] * W] * H
    base = lambda **k: {'kind': 'metres', 'x0': 0, 'y0': 0, 'regrown': 0, 'border': 1, 'blank': 0,
                        'share': 500, **k}
    maps = lambda H, W: {'inside': flat(1, H, W), 'division': flat(0, H, W), 's1': flat(1, H, W),
                         's2': flat(1, H, W), 's3': flat(0, H, W)}
    # a million rows of 1 mm, and more new pixels than are allowed
    H = 10**6
    a = attempt('A', one.maps, base(H=H, W=1, dx=25_000, dy=1, **maps(H, 1)), keep=False)
    assert a['rows'] == [25 * 1000 * i + 12_500 for i in range(40)]
    attempt('A', one.maps, base(H=1, W=524_289, dx=800_000, dy=1, **maps(1, 524_289)), keep=False)
    _, rows, columns, _ = one.grid_size('metres', 1, 524_288, 0, 800_000, 1)
    assert rows * columns == one.MOST_PIXELS
    # the whole width and the whole height, the place of the pixels only
    for g in ({'H': 1, 'W': 360, 'y0': 60 * D, 'dx': D, 'dy': 1},
              {'H': 120, 'W': 1, 'y0': 60 * D, 'dx': 1, 'dy': D},
              {'H': 10**6, 'W': 10**6, 'y0': 60 * D, 'dx': 1, 'dy': 1}):
        out = one.new_grid('degrees', **g)
        text = json.dumps(out[:2])
        record('grid', g, {'rows': len(out[0]), 'columns': len(out[1]), 'sure': out[2],
                           'sha256 of [rows, columns]': hashlib.sha256(text.encode()).hexdigest()})
        assert out[2]


# ---------------------------------------------------------------- program B

def limits(V, n):
    """The largest risks below the limits of the classes, about."""
    return [math.floor((2 - Fraction(2 ** (j / n))) * V) for j in range(1, n)]


def case_b(r):
    n = r.choice([1, 2, 30, 60, r.randint(1, 60)])
    top = r.choice([0, 0, 1000, 10**9, 1, r.randint(1, 10**9)])
    V = top or r.choice([5, 1000, 10**9])
    pool = [0, V, V, -1, max(0, V - 1), V // 2] + [r.randint(0, V) for _ in range(3)]
    pool += [min(V, max(0, v + r.randint(-1, 2))) for v in limits(V, n)]
    risk = [r.choice(pool) for _ in range(r.randint(1, 12))]
    use = [r.choice([0, 1, 1, 1]) for _ in risk]
    if r.random() < 0.05:
        risk = [r.choice([0, -1]) for _ in risk]
    risk = [min(10**9, v + 1) if u == 0 and v == V else v for v, u in zip(risk, use)]
    g = {'risk': risk, 'use': use, 'n': n, 'top': top}
    if r.random() < 0.25:
        for _ in range(r.choice([1, 1, 2])):
            what = r.randrange(7)
            i = r.randrange(len(g['risk'])) if g['risk'] else 0
            if what == 0:
                g['risk'] = []
            elif what == 1:
                g['use'] = g['use'] + [1] if r.random() < 0.5 else g['use'][:-1]
            elif what == 2:
                g['n'] = r.choice([0, -1, 61])
            elif what == 3:
                g['top'] = r.choice([-1, 10**9 + 1])
            elif g['risk'] and i < len(g['use']):
                if what == 4:
                    g['risk'][i] = r.choice([-2, 10**9 + 1])
                elif what == 5:
                    g['use'][i] = r.choice([-1, 2])
                elif g['top'] < 10**9:
                    g['top'], g['risk'][i], g['use'][i] = max(1, g['top']), max(1, g['top']) + 1, 1
    return g


def run_b(risk, use, n, top):
    try:
        return one.classes(risk, use, n, top)
    except one.Refused as e:
        if e.reason == 'B1':
            raise one.Refused('B1 too many' if len(risk) else 'B1 none')
        raise


def look_b(g, a):
    h = lambda name, times=1: hit('B', name, times)
    out, V = a
    n, top = g['n'], g['top']
    h('n 1', n == 1)
    h('n 60', n == 60)
    h('top 0' if top == 0 else 'top given')
    h('top 1000000000', top == 10**9)
    h('V 0', V == 0)
    for v, u, c in zip(g['risk'], g['use'], out):
        if u == 0:
            h('use 0')
            h('use 0 and above top', 0 < V < v)
            continue
        if v == -1:
            h('risk not known')
            continue
        h('V is a risk with use 1', top == 0 and v == V)
        h('risk 0', v == 0)
        h('risk is V', v == V)
        h('class 1', c == 1)
        h('class n', c == n)
        # class c holds the values from 3 - 2^((n + 1 - c) / n), and none from the next
        assert (2 * V - v)**n <= 2**(n + 1 - c) * V**n
        assert v == V or (2 * V - v)**n > 2**(n - c) * V**n
        if v < V:
            h('risk one below a limit', one.class_of(v + 1, V, n) > c)
            h('risk one above a limit', v > 0 and one.class_of(v - 1, V, n) < c)


# ---------------------------------------------------------------- program C

def case_c(r):
    H, W = r.choice([(r.randint(1, 5), r.randint(1, 5))] * 4 + [(1, 3), (3, 1)])
    span = r.choice([3, 100, 1000, 100_000])
    pool = [r.randint(-span, span) for _ in range(6)] + [r.choice([-100_000, 10**6, 0])]
    gaps = r.choice([0, 0, 1, 3])
    height = grid(r, H, W, pool + [N], [2] * 7 + [gaps])
    size = lambda: r.choice([1000, 10**6, 30_000, r.randint(1000, 10**6)])
    e, s = size(), size()
    east = [size() for _ in range(H)] if r.random() < 0.3 else [e] * H
    south = [size() for _ in range(H)] if r.random() < 0.3 else [s] * H
    if r.random() < 0.25:
        # two equal rows: 10 dh / east is within a hair of the tangent of a half step
        halves = 2 * r.randint(100, 88_000) + 1
        t = one.tangent2(halves).low()
        root = Fraction(math.isqrt(int(t * 10**30)), 10**15)
        f = root.limit_denominator(100_000 if root <= 10 else 10**6 // math.ceil(root))
        if f.numerator <= 1_100_000 and 1000 <= 10 * f.denominator <= 10**6:
            H, W, height = 2, 2, [[-100_000, f.numerator - 100_000]] * 2
            east, south = [10 * f.denominator] * 2, [s] * 2
    g = {'H': H, 'W': W, 'height': height, 'east': east, 'south': south}
    if r.random() < 0.2:
        for _ in range(r.choice([1, 1, 2])):
            what = r.choice(['H', 'W', 'long', 'size', 'shape', 'value'])
            k = r.choice(['east', 'south'])
            if what in 'HW':
                g[what] = r.choice([0, 40_001])
            elif what == 'long':
                g[k] = g[k] + [1000] if r.random() < 0.5 else g[k][:-1]
            elif what == 'size' and g[k]:
                g[k] = list(g[k])
                g[k][r.randrange(len(g[k]))] = r.choice([999, 10**6 + 1, 0])
            elif what == 'shape':
                g['height'] = reshape(r, g['height'])
            elif all(g['height']) and g['height']:
                g['height'] = spoil(r, g['height'], r.choice([-100_001, 10**6 + 1, N + 1, N - 1]))
    return g


def look_c(g, a):
    h = lambda name, times=1: hit('C', name, times)
    slopes, sure = a
    H, W, z = g['H'], g['W'], g['height']
    assert all(map(all, sure))
    coarse, sure2 = one.slope(**g, digits=COARSE_SLOPE)
    h('sizes differ by row', len(set(g['east'])) > 1)
    for k in 'east', 'south':
        h('size 1000', 1000 in g[k])
        h('size 1000000', 10**6 in g[k])
    there = lambda r, c: 0 <= r < H and 0 <= c < W and z[r][c] != N
    for r in range(H):
        for c in range(W):
            s = slopes[r][c]
            assert coarse[r][c] == s or not sure2[r][c] and coarse[r][c] < s
            h('coarse bounds not sure', not sure2[r][c])
            h('height -100000', z[r][c] == -100_000)
            h('height 1000000', z[r][c] == 10**6)
            if not there(r, c):
                h('own height missing')
                continue
            row = there(r, c - 1), there(r, c + 1)
            column = there(r - 1, c), there(r + 1, c)
            h({(1, 1): 'two neighbours in the row', (0, 1): 'right only', (1, 0): 'left only',
               (0, 0): 'none in the row'}[row])
            h({(1, 1): 'two in the column', (0, 1): 'below only', (1, 0): 'above only',
               (0, 0): 'none in the column'}[column])
            h('a gap beside', any(0 <= y < H and 0 <= x < W and z[y][x] == N
                                  for y, x in ((r, c - 1), (r, c + 1), (r - 1, c), (r + 1, c))))
            if s != N:
                assert 0 <= s < 90_000
                h('slope 0', s == 0)
                h('slope 1', s == 1)
                h('slope above 89990', s > 89_990)
                gx = one.part(z[r][c - 1] if row[0] else None, z[r][c], z[r][c + 1] if row[1] else None, g['east'][r])
                gy = one.part(z[r - 1][c] if column[0] else None, z[r][c], z[r + 1][c] if column[1] else None, g['south'][r])
                t = gx**2 + gy**2
                for halves in (2 * s - 1, 2 * s + 1):
                    if halves > 0:
                        # angle = difference of the squares / (2 tan (1 + tan^2)), in radians
                        u = one.tangent2(halves).low()
                        off = abs(float(t - u)) / (2 * math.sqrt(u) * float(1 + u))
                        h('within 0.000000001 degree of a half step', math.degrees(off) < 1e-9)


# ---------------------------------------------------------------- rule 2

def case_r(r):
    hectares = r.choice([1, 1, 1, 2, 2, 3, 4, 10**6, r.randint(1, 12)])
    H, W = r.randint(1, 16), r.randint(1, 16)
    p = r.choice([1, 1, 0.97, 0.9, 0.5, 0])
    inside = grid(r, H, W, [1, 0], [p, 1 - p])
    if r.random() < 0.3:
        inside = [[int(v and r_ + c >= 4) for c, v in enumerate(row)] for r_, row in enumerate(inside)]
    gap = r.choice([0, 0, 1, 10])
    state = lambda: grid(r, H, W, [0, 1, -1], [5, r.choice([0, 1, 5, 50]), gap])
    pool = r.choice([[0], [0, 1, 100, P, P // 2], [P], [r.randint(0, P) for _ in range(9)]])
    density = grid(r, H, W, pool + [-1, -2], [5] * len(pool) + [gap, gap])
    g = {'H': H, 'W': W, 'inside': inside, 'first': state(), 'start': state(), 'early': state(),
         'late': state(), 'density': density, 'period': r.randint(1, 2), 'hectares': hectares,
         'whole': r.randint(0, 1)}
    if r.random() < 0.1:
        for k in 'early', 'late':
            g[k] = [[-1] * W] * H
    if r.random() < 0.2:
        for _ in range(r.choice([1, 1, 2])):
            what = r.choice(['H', 'W', 'arg', 'arg', 'shape', 'shape', 'shape', 'value', 'value', 'value'])
            k = r.choice(two.NAMES)
            if what in 'HW':
                g[what] = r.choice([0, -1])
            elif what == 'arg':
                k, v = r.choice([('period', 0), ('period', 3), ('hectares', 0), ('hectares', 10**6 + 1),
                                 ('whole', -1), ('whole', 2)])
                g[k] = v
            elif what == 'shape':
                g[k] = reshape(r, g[k])
            elif all(g[k]) and g[k]:
                low, high = two.VALUES[k]
                g[k] = spoil(r, g[k], r.choice([low - 1, high + 1]))
    return g


def look_r(g, a):
    h = lambda name, times=1: hit('R', name, times)
    H, W, side = g['H'], g['W'], a['g']
    loss = g['early'] if g['period'] == 1 else g['late']
    h(f'period {g["period"]}')
    h(f'whole {g["whole"]}')
    h('hectares 1', g['hectares'] == 1)
    h('hectares 1000000', g['hectares'] == 10**6)
    h('side odd' if side % 2 else 'side even')
    h('a tie between points', side % 2 and max(H, W) > side // 2)
    kept, sizes = a['kept'], {}
    for r in range(H):
        for c in range(W):
            # the nearest point by the words, the southern and eastern one of equal ones
            near = lambda i: max(range(i // side, i // side + 2),
                                 key=lambda k: (-abs(2 * k * side - 2 * i - 1), k))
            if g['inside'][r][c]:
                ab = near(r), near(c)
                sizes[ab] = sizes.get(ab, 0) + 1
                k = a['numbers'][r][c]
                assert (kept[k - 1][1:3] == ab) if k else ab not in [x[1:3] for x in kept]
            else:
                assert a['numbers'][r][c] == 0
    top = max(sizes.values(), default=0)
    assert a['found'] == len(sizes) and all(sizes[x[1:3]] == x[3] for x in kept)
    h('no cell found', not sizes)
    h('none kept', sizes and not kept)
    h('one kept', len(kept) == 1)
    h('several kept', len(kept) > 1)
    h('kept below full with whole 0', any(x[3] < side**2 for x in kept))
    h('full cell not at the corner', any(x[1:] == (1, 2, side**2) for x in kept))
    h('exactly 99.9%', any(1000 * v == 999 * top for v in sizes.values()))
    h('above 99.9% and below top', any(999 * top < 1000 * v < 1000 * top for v in sizes.values()))
    for x, (n, _, _, d) in zip(kept, a['residuals']):
        h('counted 0 in a kept cell', n == 0)
        h('counted below size', n < x[3])
        h('residual above 0' if d > 0 else 'residual below 0' if d < 0 else 'residual 0')
    for r in range(H):
        for c in range(W):
            f, s, e, l, j, d, i = (m[r][c] for m in (g['first'], g['start'], g['early'], g['late'],
                                                     loss, g['density'], g['inside']))
            if a['numbers'][r][c]:
                h('loss not known in a cell', j == -1)
                if d < 0:
                    h(f'density {d} in a cell')
            h('density P', d == P)
            v = a['codes'][r][c]
            h(f'code {v}' if v >= 0 else 'code -1 by ' + ('late' if l == -1 else 'early' if e == -1 else 'first'))
            h('late 1 and early -1', l == 1 and e == -1)
            if i and s == 1:
                h('unjudged by loss', j == -1)
                h('unjudged by density', d < 0)
            else:
                h('not able but lost', j == 1)
    x = a['district']
    E, O, Q, diff = (x[k] for k in ('eligible', 'observed', 'predicted', 'difference'))
    h('error M', x['error'] == M)
    h('shares M', x['observed_share'] == M)
    h('error -1000000', x['error'] == -10**6)
    h('error 0', x['error'] == 0)
    h('error above 1000000', x['error'] > 10**6)
    half = lambda a, b: b > 0 and 2 * a % b == 0 and 2 * a // b % 2 == 1
    h('error a half, above 0', diff > 0 and half(10**6 * diff, O))
    h('error a half, below 0', diff < 0 and half(10**6 * diff, O))
    h('observed share a half', half(10**6 * O, E))
    h('predicted share a half', half(10**6 * Q, E))
    h('share 1000000', x['observed_share'] == 10**6)


def fixed_r():
    def full(H, W, **k):
        g = {n: [[1 if n in ('inside', 'start', 'first') else 0] * W for _ in range(H)] for n in two.NAMES}
        return {'H': H, 'W': W, **g, 'period': 2, 'hectares': 1, 'whole': 0, **k}
    # cells of 32 by 32: sizes 1000 with 999, and 1024 with 1023
    for out_1, out_2 in ((24, 25), (0, 1)):
        g = full(48, 80, hectares=64)
        for i in range(out_1):
            g['inside'][16 + i][20] = 0
        for i in range(out_2):
            g['inside'][16 + i][60] = 0
        yield g
    # halves: two lost pixels and 625 or -625 mm2 of difference, and 1 lost of 128
    for density in ([[P, P - 625]], [[P, P - 1875]], [[0, 625]]):
        yield full(1, 2, density=density, late=[[1, 1]])
    yield full(1, 3, density=[[P, P, 625]], late=[[1, 1, 0]])
    g = full(8, 16)
    g['late'][3][3] = 1
    yield g
    # sizes: refused before the maps are looked at
    yield {**full(1, 1), 'H': 4096, 'W': 4097}
    yield {**full(1, 1), 'H': two.MOST_PIXELS + 1}
    # one lost pixel, and all the others expected in full
    yield full(100, 100, density=[[P] * 100] * 100, late=[[1] + [0] * 99] + [[0] * 100] * 99,
               hectares=10**6)


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    for program, make, f, look in (('A', case_a, one.maps, look_a), ('B', case_b, run_b, look_b),
                                   ('C', case_c, one.slope, look_c), ('R', case_r, two.compare, look_r)):
        r = random.Random(f'{seed} {program}')
        for _ in range(count):
            g = make(r)
            a = attempt(program, f, g)
            if a is not None:
                look(g, a)
    fixed_a()
    attempt('B', run_b, {'risk': range(10**9 + 1), 'use': range(10**9 + 1), 'n': 1, 'top': 0}, keep=False)
    for g in fixed_r():
        a = attempt('R', two.compare, g)
        if a is not None:
            look_r(g, a)
    for program, names in EXPECTED.items():
        print({'A': 'rule 1, program A', 'B': 'rule 1, program B', 'C': 'rule 1, program C',
               'R': 'rule 2'}[program])
        for name in names.replace('\n', '|').split('|'):
            print(f'  {reached[program, name]:7}  {name}')
    missed = [f'{p}: {n}' for p, names in EXPECTED.items()
              for n in names.replace('\n', '|').split('|') if not reached[p, n]]
    print('not reached:', '; '.join(missed) or 'nothing of this list')
    if len(sys.argv) > 3:
        with open(sys.argv[3], 'w') as out:
            out.write('\n'.join(records) + '\n')


if __name__ == '__main__':
    main()
