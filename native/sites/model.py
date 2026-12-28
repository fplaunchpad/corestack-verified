"""Sections 2 to 7 of the rule in Python, written from its words and the format in README.md, for runner_test.py. A test and no proof.
`model(l)` is what OUT has to be for the row of numbers l: text, or for the directions a list with the right answers of each pixel."""
import math, struct
from decimal import Decimal, getcontext
from fractions import Fraction as Q
getcontext().prec = 60
M, FLAT = -10 ** 18, 10 ** 18
TOP = {1: 'Coarse', 2: 'Medium', 3: 'Fine'}
SUB = dict(enumerate(['Clay (heavy)', 'Silty clay', 'Clay', 'Silty clay loam', 'Clay loam', 'Silt', 'Silt loam', 'Sandy clay', 'Loam', 'Sandy clay loam', 'Sandy loam', 'Loamy sand', 'Sand'], 1))
WATER = {1: '150', 2: '125', 3: '100', 4: '75', 5: '50', 6: '15', 7: '0'}
DRAINS = ['Excessively drained', 'Somewhat excessively drained', 'Well drained', 'Moderately well drained', 'Imperfectly drained', 'Poorly drained', 'Very poorly drained']
def drainage(drains): return {{0: j, 1: j + 1, 2: 7 - j}[drains]: n for j, n in enumerate(DRAINS)}
TABLES = [None, TOP, SUB, WATER, drainage(0), drainage(1), drainage(2)]
LAND = {'Forest': [6], 'Grassland': [12], 'Flooded vegetation': [6], 'Cropland': [5, 8, 9, 10, 11], 'Shrub and scrub': [12], 'Bare ground': [7], 'Snow and ice': []}
ASPECT = {n: [k] for k, n in enumerate(['North', 'Northeast', 'East', 'Southeast', 'South', 'Southwest', 'West', 'Northwest'])}
def nearest(v): return math.floor(v + Q(1, 2))
def shown(v): return '-' if v is None else str(v)
def known(values, void): return [None if v == M or (void and v == 0) else v for v in values]
def mean(v, w):
    k = sum(b for a, b in zip(v, w) if a is not None); return nearest(Q(sum(a * b for a, b in zip(v, w) if a is not None), 100 * k)) if k else None
def share(v, w): return nearest(Q(10 ** 6 * sum(b for a, b in zip(v, w) if a is not None), sum(w))) if v else None
def least(v, unit): return min((nearest(Q(a, unit)) for a in v if a is not None), default=None)
def percentile(v, p):
    s = sorted(a for a in v if a is not None)
    if not s: return None
    at = Q((len(s) - 1) * p, 100); q = math.floor(at); return nearest((s[q] + (s[min(q + 1, len(s) - 1)] - s[q]) * (at - q)) / 100)
def winner(v, w, table=None):
    """The code with the largest sum, and before the count only those of the table when there is one."""
    sums = {}
    for a, b in zip(v, w):
        if a is not None and (table is None or a in table): sums[a] = sums.get(a, 0) + b
    return min(sums, key=lambda c: (-sums[c], c)) if sums else None
def named(v, w, table, before): return table.get(winner(v, w, table if before else None))
def way(v, w):
    sums = winner(v, w, range(8)); return sums if sums is not None else 'flat' if FLAT in v else None
VALUE, CODE, SECTOR = range(3)
def in_range(kind, v): return v == M or (abs(v) <= 10 ** 13 if kind == VALUE else abs(v) <= 10 ** 6 if kind == CODE else 0 <= v <= 7 or v == FLAT)
def model(l, length=None):
    """`length` is that of the file in bytes when it has some behind the last whole number."""
    length = 8 * len(l) if length is None else length; at = lambda i: l[i] if i < len(l) else 0
    if at(0) == 7: return faces(l, length)
    if at(0) == 6: return codes(l, length)
    one = lambda *v: ' '.join(map(str, v))
    a, c, d = at(1), at(2), at(3); weighted = True
    if at(0) == 1 and a in (0, 1): head, maps, kinds = 3, 1, [VALUE]
    elif at(0) == 2 and a in (0, 1) and 1 <= c <= 6 and d in (0, 1): head, maps, kinds = 4, 1, [CODE]
    elif at(0) == 3 and a in (0, 1, 2) and c in (0, 1): head, maps, kinds, weighted = 3, 12, [VALUE] * 8 + [CODE] * 4, False
    elif at(0) == 4: head, maps, kinds, weighted = 1, 5, [VALUE] * 5, False
    elif at(0) == 5 and a in (0, 1, 2): head, maps, kinds = 2, 22, [VALUE] * 14 + [CODE] * 4 + [SECTOR] + [VALUE] * 3
    else: return '1\n'
    n = l[head:head + maps]
    if len(n) < maps or min(n) < 0: return '1\n'
    if max(n) > 10 ** 9: return '10\n'
    if length != 8 * (head + maps + sum(n) * (2 if weighted else 1)): return '2\n'
    p = head + maps; V, W = [], []
    for k in n:
        V.append(l[p:p + k]); p += k
        if weighted: W.append(l[p:p + k]); p += k
        else: W.append([1] * k)
    if any(not 1 <= w <= 10 ** 12 for m in W for w in m): return '11\n'
    if any(not in_range(k, v) for k, m in zip(kinds, V) for v in m): return '12\n'
    if at(0) == 1 and (c % 10 ** 6 or not 0 <= c <= 100 * 10 ** 6): return '13\n'
    if at(0) == 1:
        v, w = known(V[0], a), W[0]; out = [sum(x is not None for x in v), share(v, w), mean(v, w), least(v, 1), percentile(v, c // 10 ** 6)]
    elif at(0) == 2:
        v = known(V[0], a); k = winner(v, W[0], TABLES[c] if d == 0 else None); out = [k if k in TABLES[c] else None]
    elif at(0) == 3:
        out = [mean(known(v, True), w) for v, w in zip(V[:8], W)]
        out += [named(known(V[8 + j], True), W[8 + j], t, c == 0) for j, t in enumerate((TOP, SUB, WATER))] + [named(known(V[11], a > 0), W[11], drainage(a), c == 0)]
    elif at(0) == 4:
        out = []
        for v, w in zip(V, W): v = known(v, False); out += [sum(x is not None for x in v), share(v, w), mean(v, w)] + [percentile(v, p) for p in (5, 10, 20, 30, 40, 50, 60, 70, 80, 90, 95)]
    else:
        out = []
        for k in range(14): v = known(V[k], k >= 6); out += [mean(v, W[k]), share(v, W[k])]
        out += [named(known(V[14], True), W[14], TOP, True), named(known(V[15], True), W[15], SUB, True), named(known(V[16], a > 0), W[16], drainage(a), True), named(known(V[17], True), W[17], WATER, True)]
        out += [way(V[18], W[18])] + [least(known(v, False), 1000) for v in V[19:]]
    return ''.join(shown(v) + '\n' for v in [0, *out])
def codes(l, length):
    if len(l) < 4 or l[1] not in (0, 1, 2) or l[2] < 0 or l[3] < 0: return '1\n'
    _, drains, m, n = l[:4]
    if n > 10_000: return '30\n'
    if length != 8 * (4 + m + n): return '2\n'
    word = tuple(l[4:4 + m]); of = lambda t: {n: [c] for c, n in t.items()}; spelled = lambda s: tuple(map(ord, s))
    table = {spelled(v): t for v, t in {'topsoil': of(TOP), 'subsoil': of(SUB), 'water': of(WATER), 'drainage': of(drainage(drains)), 'land': LAND, 'aspect': ASPECT}.items()}.get(word)
    if table is None: return '31\n'
    pieces = [[]]
    for c in l[4 + m:]: pieces.append([]) if c == 44 else pieces[-1].append(c)
    names = []
    for p in pieces:
        while p and p[0] == 32: p = p[1:]
        while p and p[-1] == 32: p = p[:-1]
        if p: names.append(tuple(p))
    if not names: return '32\n'
    table = {spelled(k): v for k, v in table.items()}
    for k, w in enumerate(names, 1):
        if w not in table: return f'33 {k}\n'
    every = range(5, 13) if word == spelled('land') else sorted({c for v in table.values() for c in v}); found = {c for w in names for c in table[w]}
    return '0\n' + ''.join(f'{c} {int(c in found)}\n' for c in every)
# {1 Directions}
def atan(t):
    """The angle in radians of a tangent from 0 to 1, with more than 50 digits."""
    halved = 0
    while t > Decimal('0.01'): t = t / (1 + (1 + t * t).sqrt()); halved += 1
    s, term, k = t, t, 1
    while abs(term) > Decimal(10) ** -58: term = -term * t * t; k += 2; s += term / k
    return s * 2 ** halved
PI = 4 * atan(Decimal(1))
def degrees(x, y):
    """From north, clockwise, to (x, y)."""
    a, b = abs(x), abs(y); part = lambda n, d: atan(Decimal(n) / Decimal(d)) * 180 / PI
    v = part(a, b) if a <= b else 90 - part(b, a)
    return v if x >= 0 and y > 0 else 180 - v if x >= 0 else 180 + v if y <= 0 else 360 - v
SMALL = Decimal(10) ** -9
def one_way(x, y):
    """The right answers for the direction (x, y), two whole numbers: sector, sure, and aspect."""
    v = degrees(x, y) if x and y else {(0, 1): 0, (1, 0): 90, (0, -1): 180, (-1, 0): 270}[(x > 0) - (x < 0), (y > 0) - (y < 0)]
    v = Decimal(v); right = int((v * 1000 + Decimal('0.5')).to_integral_value('ROUND_FLOOR')); under = int((v * 1000).to_integral_value('ROUND_FLOOR')); sector = int((v + Decimal('22.5')) // 45) % 8
    good = [(sector, 1, right % 360_000)]
    if abs(v - (Decimal(under) + Decimal('0.5')) / 1000) < SMALL: good.append((sector, 0, under))
    return good
def faces(l, length):
    if len(l) < 7: return '1\n'
    _, H, W, e, s, r, c = l[:7]
    if not (1 <= H <= 40_000 and 1 <= W <= 40_000): return '20\n'
    if (e, s) != (H, H): return '21\n'
    if len(l) < 7 + 2 * H: return '2\n'
    if any(not 1000 <= v <= 10 ** 6 for v in l[7:7 + 2 * H]): return '22\n'
    if (r, c) != (H, W): return '23\n'
    if length != 8 * (7 + 2 * H + H * W): return '2\n'
    h = l[7 + 2 * H:]
    if any(v != M and not -100_000 <= v <= 10 ** 6 for v in h): return '24\n'
    there = lambda r, c: h[r * W + c] if 0 <= r < H and 0 <= c < W and h[r * W + c] != M else None
    def down(back, own, front, side):
        if back is not None and front is not None: return Q(back - front, 2 * side)
        return Q(own - front, side) if front is not None else Q(back - own, side) if back is not None else None
    out = []
    for r in range(H):
        for c in range(W):
            own = there(r, c); x = y = None
            if own is not None: x, y = down(there(r, c - 1), own, there(r, c + 1), l[7 + r]), down(there(r + 1, c), own, there(r - 1, c), l[7 + H + r])
            if x is None or y is None: out.append([(9, 2, 2 ** 32 - 1)])
            elif x == y == 0: out.append([(8, 2, 2 ** 32 - 1)])
            else: out.append(one_way(x.numerator * y.denominator, y.numerator * x.denominator))
    return out
def pixels(out): return [struct.unpack_from('<BBI', out, 2 + 6 * i) for i in range((len(out) - 2) // 6)]
def agrees(want, out):
    """OUT is what `model` asks for."""
    if isinstance(want, str): return out == want.encode()
    return out[:2] == b'0\n' and len(out) == 2 + 6 * len(want) and all(g in w for g, w in zip(pixels(out), want))

# {1 Made-up questions}
def made(r):
    """A question with short maps, often near a limit of the rule, and sometimes with something wrong."""
    kind = r.choice([1, 1, 1, 2, 2, 2, 3, 4, 5, 6, 6, 7, 7, 7]); wrong = r.random() < .15
    def value(kind): return r.choice([M, 0, 1, -1, r.randrange(-300, 300), 50 * r.randrange(-9, 9), r.randrange(10 ** 8), r.randrange(-10 ** 13, 10 ** 13), 10 ** 13]) if kind == VALUE else r.choice([M, 0, 1, 2, 3, r.randrange(1, 14), r.randrange(8), r.randrange(-9, 20)]) if kind == CODE else r.choice([M, FLAT, r.randrange(8), r.randrange(8), 7, 0])
    small = r.random() < .6; weight = lambda: r.choice([1, 2, 3]) if small else r.choice([1, 10 ** 12, r.randrange(1, 10 ** 12)])
    def maps(kinds, weighted):
        n = [r.choice([0, 1, 2, 3, 5, 12]) for _ in kinds]; out = []
        for k, m in zip(kinds, n): out += [value(k) for _ in range(m)] + ([weight() for _ in range(m)] if weighted else [])
        return n + out
    if kind == 1: l = [1, r.randrange(2), 10 ** 6 * r.choice([0, 5, 50, 100, r.randrange(101)]), *maps([VALUE], True)]
    elif kind == 2: l = [2, r.randrange(2), r.randrange(1, 7), r.randrange(2), *maps([CODE], True)]
    elif kind == 3: l = [3, r.randrange(3), r.randrange(2), *maps([VALUE] * 8 + [CODE] * 4, False)]
    elif kind == 4: l = [4, *maps([VALUE] * 5, False)]
    elif kind == 5: l = [5, r.randrange(3), *maps([VALUE] * 14 + [CODE] * 4 + [SECTOR] + [VALUE] * 3, True)]
    elif kind == 6:
        drains = r.randrange(3); v, t = r.choice([('topsoil', TOP), ('subsoil', SUB), ('water', WATER), ('drainage', drainage(0)), ('land', LAND), ('aspect', ASPECT)]); every = list(t) if v in ('land', 'aspect') else list(t.values())
        piece = lambda: ' ' * r.choice([0, 0, 1, 2]) + r.choice(every if r.random() < .95 else ['', '', 'x', every[0].upper() + 'q', every[0] + '\t', 'Clay loam ,', 'Sand']) + ' ' * r.choice([0, 0, 1])
        text = ','.join(piece() for _ in range(r.choice([0, 1, 2, 3, 9]))); v = v if r.random() < .95 else v + 's'; l = [6, drains, len(v), len(text), *map(ord, v + text)]
    else:
        H, W = r.randrange(1, 6), r.randrange(1, 6); top = r.choice([2, 5, 100, 10 ** 6]); side = lambda: r.choice([1000, 30000, r.randrange(1000, 10 ** 6 + 1), 10 ** 6])
        l = [7, H, W, H, H, H, W, *[side() for _ in range(2 * H)], *[M if r.random() < .15 else r.randrange(top) for _ in range(H * W)]]
    if wrong:
        j = r.randrange(len(l)); l[j] = r.choice([l[j] + 1, l[j] - 1, 0, -1, 10 ** 13 + 1, 10 ** 12 + 1, 10 ** 6 + 1, 10 ** 9 + 1, 2 ** 62, -2 ** 63, 999])
        if r.random() < .3: l = l[:-1]
    return l
