"""touching.py PROGRAM COUNT SEED: pairs of outlines, exact. A common point is looked for on every piece of the plane that the edges of both make: each height of a corner or a crossing
and one between each two; at a height each place of an edge, and one between each two. Whether a point belongs to an outline is the same all over a piece, so nothing is missed.
It is compared with `touch` and `area` of the program (section 7, both ways round), and with section 5."""
import sys, random, subprocess, tempfile, pathlib, collections
from fractions import Fraction as F
PROG, COUNT, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(SEED)
def edges(o): return [(q[i], q[(i + 1) % len(q)]) for p in o for q in p for i in range(len(q))]
def odd(q, x, y):
    n = 0
    for i in range(len(q)):
        (ax, ay), (bx, by) = q[i], q[(i + 1) % len(q)]
        if (ay > y) != (by > y) and ax + F(bx - ax) * (y - ay) / (by - ay) > x: n += 1
    return n % 2
def inside(o, x, y): return any(sum(odd(q, x, y) for q in p) % 2 for p in o)
def on(e, x, y): (ax, ay), (bx, by) = e; return (bx - ax) * (y - ay) == (by - ay) * (x - ax) and min(ax, bx) <= x <= max(ax, bx) and min(ay, by) <= y <= max(ay, by)
def belongs(o, x, y): return inside(o, x, y) or any(on(e, x, y) for e in edges(o))
def oracle(o, p):
    es = edges(o) + edges(p); ys = {F(c[1]) for e in es for c in e}
    for i, ((ax, ay), (bx, by)) in enumerate(es):
        for (cx, cy), (dx, dy) in es[:i]:
            t = (bx - ax) * (dy - cy) - (by - ay) * (dx - cx)
            if t:
                s = F((cx - ax) * (dy - cy) - (cy - ay) * (dx - cx), t); u = F((cx - ax) * (by - ay) - (cy - ay) * (bx - ax), t)
                if 0 <= s <= 1 and 0 <= u <= 1: ys.add(ay + s * (by - ay))
    ys = sorted(ys); common = area = False; where = None
    for y, flat in [(y, True) for y in ys] + [((a + b) / 2, False) for a, b in zip(ys, ys[1:])]:
        xs = set()
        for (ax, ay), (bx, by) in es:
            if ay == by:
                if ay == y: xs |= {F(ax), F(bx)}
            elif min(ay, by) <= y <= max(ay, by): xs.add(ax + F(bx - ax) * (y - ay) / (by - ay))
        xs = sorted(xs); l = [(x, False) for x in xs] + [((a + b) / 2, True) for a, b in zip(xs, xs[1:])]
        for x, between in l:
            if not common and belongs(o, x, y) and belongs(p, x, y): common, where = True, (x, y)
            if between and not flat and not area and inside(o, x, y) and inside(p, x, y): area = True
    return common, area, where
def box(a, b, c, d): l = [(a, b), (c, b), (c, d), (a, d)]; k = r.randrange(4); l = l[k:] + l[:k]; return l if r.random() < .5 else l[::-1]
def poly(n=8):
    a = [(r.randint(0, n), r.randint(0, n)) for _ in range(r.choice((1, 2, 3, 3, 4, 5, 6)))]; return a
def move(o, dx, dy): return [[[(x + dx, y + dy) for x, y in q] for q in p] for p in o]
def star(n=8): return [[poly(n) for _ in range(r.choice((1, 1, 2, 3)))] for _ in range(r.choice((1, 1, 2)))]
def pair():
    k = r.choice(('corner', 'side', 'part of a side', 'in a hole', 'hole and its corner', 'hole filled', 'T', 'any', 'any', 'crossed', 'nested', 'thin gap', 'point', 'second part', 'around', 'even'))
    if k == 'corner':
        o = star(); p = star(); a, b = r.choice(edges(o))[0], r.choice(edges(p))[0]; return k, o, move(p, a[0] - b[0], a[1] - b[1])
    if k == 'side': w, h = r.randint(1, 5), r.randint(1, 5); return k, [[box(0, 0, w, h)]], [[r.choice((box(w, 0, w + 3, h), box(0, h, w, h + 2), box(-2, 0, 0, h)))]]
    if k == 'part of a side': return k, [[box(0, 0, 6, 6)]], [[r.choice((box(6, 2, 9, 4), box(2, 6, 4, 8), box(6, -2, 8, 9), box(6, 6, 8, 8), box(6, -3, 7, 0)))]]
    if k == 'in a hole':
        t = r.randint(0, 2); return k, [[box(0, 0, 12, 12), box(2, 2, 10, 10)]], [[box(2 + t, 2 + r.randint(0, 2), 10 - r.randint(0, 2), 10 - t)]]
    if k == 'hole and its corner': a = [(4, 4), (8, 4), (6, 9)]; return k, [[box(0, 0, 12, 12), a]], [[r.choice(([(6, 9), (6, 7), (5, 6)], [(4, 4), (6, 5), (6, 6)], [(6, 5), (6, 6), (5, 5)], [(6, 4), (6, 6), (5, 5)]))]]
    if k == 'hole filled': return k, [[box(0, 0, 12, 12), box(2, 2, 10, 10), box(4, 4, 8, 8)]], [[box(*r.choice(((3, 3, 9, 9), (5, 5, 7, 7), (4, 4, 8, 8), (2, 2, 4, 4), (3, 5, 3, 6), (8, 5, 10, 6))))]]
    if k == 'T': a = (r.randint(1, 5), r.randint(1, 5)); return k, [[[(0, 0), (2 * a[0], 2 * a[1])]]], [[[a, (a[0] + r.randint(-3, 3), a[1] + r.randint(-3, 3)), (r.randint(5, 9), 0)]]]
    if k == 'crossed': return k, [[[(0, 0), (6, 6), (6, 0), (0, 6)]]], [[[(r.randint(0, 6), r.randint(0, 6)) for _ in range(3)]]]
    if k == 'nested': a = r.randint(0, 3); return k, [[box(0, 0, 9, 9)]], [[box(a, a, 9 - r.randint(0, 3), 9 - a)]]
    if k == 'thin gap': return k, [[[(0, 0), (1000, 1), (0, 2)]]], [[[(1000, r.choice((0, 1, 2))), (2000, r.choice((0, 1))), (1000, 3)]]]
    if k == 'point': return k, star(), [[[(r.randint(0, 8), r.randint(0, 8))]]]
    if k == 'second part': o = [[box(20, 20, 22, 22)], [box(0, 0, 9, 9), box(3, 3, 6, 6)]]; return k, o, [[box(40, 40, 41, 41)], [box(*r.choice(((1, 1, 2, 2), (4, 4, 5, 5), (3, 4, 5, 5), (7, 7, 8, 8), (9, 9, 10, 10))))]]
    if k == 'around': return k, [[box(3, 3, 6, 6)]], [[box(0, 0, 9, 9), box(*r.choice(((1, 1, 8, 8), (3, 3, 6, 6), (3, 1, 8, 8), (4, 4, 5, 5), (1, 1, 2, 2))))]]
    if k == 'even': b = box(0, 0, 6, 6); return k, [[b + b]], [[box(*r.choice(((1, 1, 2, 2), (6, 6, 7, 7), (5, 5, 7, 7), (-1, -1, 7, 7))))]]
    return k, star(), move(star(), r.randint(-6, 6), r.randint(-6, 6))
def out(o): return [len(o), *(v for p in o for v in [len(p), *(w for q in p for w in [len(q), *(c for a in q for c in a)])])]
U = 1 if SEED % 2 else 10 ** 12 + 7
def big(o): return [[[(x * U, y * U) for x, y in q] for q in p] for p in o]
P = [pair() for _ in range(COUNT)]; L = []
for k, o, p in P:
    o, p = big(o), big(p)
    for m in (0, 1): L += [[7, m, 1, 1, *out(o), 1, *out(p)], [7, m, 1, 1, *out(p), 1, *out(o)], [5, m, 1, *out(o), 1, 1, 97, *out(p), -1]]
with tempfile.TemporaryDirectory() as t:
    i, u = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; i.write_text(''.join(' '.join(map(str, l)) + '\n' for l in L)); c = subprocess.run([PROG, i, u]); assert c.returncode == 0; G = [list(map(int, l.split())) for l in u.read_text().split('\n')[:-1]]
assert len(G) == len(L); bad = 0; n = collections.Counter()
for j, (k, o, p) in enumerate(P):
    common, area, where = oracle(o, p); g = G[6 * j:6 * j + 6]
    got = [g[0][1] == 1, g[1][1] == 1, g[2][1:6] == [3, 97, 95, 48, 1], g[3][1] == 1, g[4][1] == 1, g[5][1:6] == [3, 97, 95, 48, 1]]
    n[k, 'touch' if common else 'apart', 'area' if area else 'no area'] += 1
    if got != [common] * 3 + [area] * 3: bad += 1; bad < 6 and print('DIFFERS', k, o, p, common, area, where, got, ' '.join(map(str, L[6 * j])))
for k, v in sorted(n.items()): print(f'{v:6}', *k)
print(COUNT, 'pairs,', bad, 'differ, unit', U)
