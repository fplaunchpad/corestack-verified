"""Rule 11 as a program: places from stored grids, the cells from stored blocks, the zone from outlines. Fractions are exact; the cosine has bounds from 60 digits, which is no proof of them. The author of a second program should not open this file."""
import importlib.util, pathlib, sys
from fractions import Fraction as F
from math import floor
sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent
def load(name, path): s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
places = load('places_11', HERE / 'places_11b.py'); nine = load('nine', HERE.parent / '9' / 'rule.py'); eight, need, whole, nearest, windows, between, Refused = nine.eight, nine.need, nine.whole, nine.nearest, nine.windows, nine.between, nine.Refused
M = None; DAY = 86_400_000
# ---- 2. the position of a pixel
def position(form):
    """longitude and latitude in degrees, exact. ('point', lon, lat, under), or ('grid', west, north, size, under, column, row): all over `under`"""
    kind, *x = form
    if kind == 'point': lon, lat, under = x; need('Position', all(isinstance(v, int) for v in x), 1 <= under <= 10**18); a = F(lon, under), F(lat, under)
    else: west, north, size, under, c, r = x; need('Position', all(isinstance(v, int) for v in x), 1 <= under <= 10**18, size >= 1, whole(c, 0, 10**7), whole(r, 0, 10**7)); a = F(2 * west + (2 * c + 1) * size, 2 * under), F(2 * north - (2 * r + 1) * size, 2 * under)
    need('Position', -180 <= a[0] <= 180, -60 <= a[1] <= 60); return a
# ---- 3. between four cells
def split(v): k = floor(v); return k, v - k
def column(lon, lat):
    """two bounds of the column in the grid of MODIS, counted between centres"""
    if lon == 0: c = (F(1), F(1))
    elif lat == 0: c = (F(1), F(1))
    elif abs(lat) == 60: c = (F(1, 2), F(1, 2))
    else: v = F(places.cos(places.num(lat) * places.PI / 180)); e = F(1, 10**40); c = (v - e, v + e)
    return sorted((180 + lon * v) * 240 - F(1, 2) for v in c)
def used(right, down): return [((1 - right) * down, 0, 1), (right * down, 1, 1), ((1 - right) * (1 - down), 0, 0), (right * (1 - down), 1, 0)]     # lower left, lower right, upper left, upper right
def inside(block, c, r): return 0 <= c - block[0] < block[2] and 0 <= r - block[1] < block[3]
def pick(block, values, c, r): return values[(r - block[1]) * block[2] + c - block[0]]
def good_block(block, wide, high): need('Block', *(isinstance(v, int) for v in block), 0 <= block[0], 0 <= block[1], 1 <= block[2] <= 400, 1 <= block[3] <= 400, block[0] + block[2] <= wide, block[1] + block[3] <= high)
def pet(way, form, block, images, lo=0, hi=32700, short='leave', by='start', what='mean', least=1, a=1, b=1):
    """images: (first day, span, the numbers of the block row by row from the north). For each window: figure, reason, n, C. Then left column and upper row"""
    ws = windows(way); need('Size', len(images) <= 1000); lon, lat = position(form); good_block(block, 86_400, 43_200)
    need('Image', *(whole(d, 0, nine.LAST) and whole(s, 1, 8) for d, s, _ in images), *(p[0] + p[1] <= q[0] for p, q in zip(images, images[1:])))
    need('Value', *(v is M or whole(v, -10**6, 10**6) for i in images for v in i[2]), whole(lo, -10**9, 10**9), whole(hi, lo, 10**9)); need('Least', whole(least, 1, 366)); nine.good(a, b)
    ends = column(lon, lat); (r, down) = split((90 - lat) * 240 - F(1, 2)); k = floor(ends[0]); exact = ends[0] == ends[1]
    if not exact and (floor(ends[1]) != k or ends[0] == k): return [(M, 5, M, M) for _ in ws], M, r
    need('Cells', *(inside(block, k + x, r + y) for e in ends for p, x, y in used(e - k, down) if p)); out = []
    for w in ws:
        n = C = seen = 0; low = high = F(0)
        for d, s, v in images:
            c = (s if w[0] <= d < w[1] else 0) if by == 'start' else max(0, min(d + s, w[1]) - max(d, w[0]))
            if not c: continue
            seen += 1; two = []
            for e in ends: u = used(e - k, down); four = [pick(block, v, k + x, r + y) if p else M for p, x, y in u]; two.append(between([z if z is not M and lo <= z <= hi else M for z in four], [p for p, *_ in u], short))
            if two[0] is not M: n += 1; C += c; low += min(two) * c / s; high += max(two) * c / s
        if not n: out.append((M, 2 if seen else 1, 0, 0)); continue
        if by == 'days' and C < least: out.append((M, 3, n, C)); continue
        f = [nearest(t / (1 if what == 'total' else 8 * n if by == 'start' else C) * a / b) for t in (low, high)]; out.append((f[0], 0, n, C) if f[0] == f[1] else (M, 5, n, C))
    return out, k, r
# ---- 4. the weather at a pixel
WEIGHT = {'code': {1: 64, 2: 128, 3: 191, 4: 255}, 'alike': {1: 1, 2: 2, 3: 3, 4: 4}}
def degree_cell(block, values, c, r, parts):
    """the number of a whole-degree cell whose north-west cell of 0.25 degrees is (c, r)"""
    top = under = F(0)
    for y in (0, 2):
        for x in (0, 2):
            v = [z for j in (0, 1) for i in (0, 1) for z in [pick(block, values, c + x + i, r + y + j)] if z is not M]
            if v: p = WEIGHT[parts][len(v)]; top += p * F(sum(v), len(v)); under += p
    return top / under if under else M
def weather(form, block, images, cells='degree', parts='code', short='leave'):
    """images: lists of quantities, each the numbers of the block. The quantities at the pixel, in the unit of the numbers"""
    lon, lat = position(form); per = 1 if cells == 'degree' else 4; k, right = split((180 + lon) * per - F(1, 2)); r, down = split((90 - lat) * per - F(1, 2)); u = used(right, down); side = 4 // per
    need('Cells', *(inside(block, side * (k + x), side * (r + y)) and inside(block, side * (k + x) + side - 1, side * (r + y) + side - 1) for p, x, y in u if p)); out = []
    for q in range(len(images[0]) if images else 0):
        four = []
        for p, x, y in u:
            v = [] if not p else [z for i in images for z in [degree_cell(block, i[q], 4 * (k + x), 4 * (r + y), parts) if side == 4 else pick(block, i[q], k + x, r + y)] if z is not M]; four.append(F(sum(v)) / len(v) if v else M)
        out.append(between(four, [p for p, *_ in u], short))
    return out
# ---- 5. the zone
def cross(o, a, b): return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
def on(p, a, b): return cross(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])
def meet(a, b, c, d):
    if any((on(a, c, d), on(b, c, d), on(c, a, b), on(d, a, b))): return True
    s = lambda v: (v > 0) - (v < 0); return s(cross(a, b, c)) * s(cross(a, b, d)) < 0 and s(cross(c, d, a)) * s(cross(c, d, b)) < 0
def sides(ring): return list(zip(ring, ring[1:] + ring[:1]))
def held(p, part): return sum((a[1] > p[1]) != (b[1] > p[1]) and (cross(a, b, p) > 0) == (b[1] > a[1]) for ring in part for a, b in sides(ring)) % 2 == 1
def touch(one, two):
    e, f = ([s for part in o for ring in part for s in sides(ring)] for o in (one, two)); return any(meet(*s, *t) for s in e for t in f) or any(held(ring[0], q) for o, w in ((one, two), (two, one)) for part in o for ring in part if ring for q in w)
def first_zone(area, zones):
    """zones: (number, outline) in the order of the table. The numbers that the area touches"""
    need('Outline', *(whole(x, -180 * 10**15, 180 * 10**15) and whole(y, -90 * 10**15, 90 * 10**15) for o in [area, *(z[1] for z in zones)] for part in o for ring in part for x, y in ring)); need('Zone', len(zones) <= 100, len({z for z, _ in zones}) == len(zones), *(whole(z, 1, 100) for z, _ in zones))
    return [z for z, o in zones if touch(area, o)]
# ---- 6. one pixel on one day
def aet(time, scene, form, block, images, area, zones, forests, cells='degree', parts='code', short='leave', a=1, b=1):
    """images: (time, 17 blocks in billionths). forests: (zone, trees). figure, reason, zone"""
    need('Size', len(images) <= 100, len(zones) <= 100, sum(len(g) for o in [area, *(z[1] for z in zones)] for q in o for g in q) <= 10**6); need('Scene', *(v is M or whole(v, 0, 65535) for v in scene)); need('Time', whole(time, 0, 10**13), *(whole(t, 0, 10**13) for t, _ in images), *(p[0] < q[0] for p, q in zip(images, images[1:])))
    position(form); good_block(block, 1440, 600); need('Weather', *(v is M or whole(v, -10**18, 10**18) for _, i in images for q in i for v in q)); near = [q for t, q in images if time - DAY // 2 <= t < time + DAY // 2]; sky = weather(form, block, near or [[[M] * (block[2] * block[3])]], cells, parts, short)
    z = first_zone(area, zones)
    try: eight.forest([0] * 8, 0, [], [0, 1, 0, 1, 0, 0], [1], forests)
    except eight.Refused as x: need(str(x), False)
    nine.good(a, b); trees = dict(forests)
    if not z: return M, 1, M
    if z[0] not in trees: return M, 2, z[0]
    if M in scene: return M, 3, z[0]
    if not near: return M, 4, z[0]
    if M in sky: return M, 5, z[0]
    test, _ = eight.features(tuple(scene), [v / 10**9 for v in sky], M); total = 0
    for tree in trees[z[0]]:
        k = 0
        while len(tree[k]) > 1: f, limit, left, right = tree[k]; k = left if test(f, F(limit, 10**9)) else right
        total += tree[k][0]
    return nearest(F(total * a, len(trees[z[0]]) * b)), 0, z[0]
