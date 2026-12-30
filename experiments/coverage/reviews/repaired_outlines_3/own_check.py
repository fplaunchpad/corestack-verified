"""own_check.py PROGRAM SEED COUNT: made-up outlines, each with all three `fill`, and a check of each reply for conditions 5 to 9 and the order.
Written from the words of section 6 of the rule and the table of the format alone. The edges are worked out here from the sides that are cut at each point they share."""
import collections, math, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F

def sides(ring): return [(ring[i], ring[(i + 1) % len(ring)]) for i in range(len(ring))]
def cross(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def common(e, f):
    """The points at which the side e has to be cut because of the side f."""
    (a, b), (c, d) = e, f; r = (b[0] - a[0], b[1] - a[1]); s = (d[0] - c[0], d[1] - c[1]); den = r[0] * s[1] - r[1] * s[0]; q = (c[0] - a[0], c[1] - a[1])
    if den == 0: return [p for p in f if cross(a, b, p) == 0]
    t, u = F(q[0] * s[1] - q[1] * s[0], den), F(q[0] * r[1] - q[1] * r[0], den)
    return [(a[0] + t * r[0], a[1] + t * r[1])] if 0 <= t <= 1 and 0 <= u <= 1 else []
def pieces(outline):
    l = {tuple(sorted(e)) for part in outline for ring in part for e in sides(ring) if e[0] != e[1]}; out = set()
    for e in l:
        at = {(F(x), F(y)) for f in l for x, y in common(e, f)} | {tuple(map(F, p)) for p in e}
        at = sorted(p for p in at if min(e[0][0], e[1][0]) <= p[0] <= max(e[0][0], e[1][0]) and min(e[0][1], e[1][1]) <= p[1] <= max(e[0][1], e[1][1])); out |= set(zip(at, at[1:]))
    return out

# A place is the middle of a piece and a side of it. It is moved a little off the piece and far less along it, so it is on no line. For a level piece x and y change places.
def round_(ring, place):
    """How often the ring goes round the place, against the clock."""
    (mx, my), level, east = place; n = 0
    for p, q in sides(ring):
        if level: p, q = p[::-1], q[::-1]
        if (p[1] > my) == (q[1] > my): continue
        x = p[0] + F(q[0] - p[0]) * F(my - p[1]) / F(q[1] - p[1])
        if x > mx or (x == mx and not east): n += 1 if q[1] > p[1] else -1
    return -n if level else n
def direction(ring): return 1 if sum(p[0] * q[1] - q[0] * p[1] for p, q in sides(ring)) > 0 else -1
def in_s(outline, fill, place):
    t = [[round_(r, place) for r in p] for p in outline]
    if fill == 0: return any(sum(v % 2 for v in p) % 2 for p in t)
    if fill == 1: return any(p and p[0] and not any(p[1:]) for p in t)
    return sum((1 if j == 0 else -1) * direction(r) * v for p, q in zip(outline, t) for j, (r, v) in enumerate(zip(p, q))) >= 1
def places(a, b):
    """The two places beside a piece: on its left and on its right, seen from a to b."""
    level = a[1] == b[1]; m = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
    if level: m = m[::-1]; north = b[0] > a[0]; return (m, True, north), (m, True, not north)
    up = b[1] > a[1]; return (m, False, not up), (m, False, up)
def edges(outline, fill, cut):
    out = []
    for a, b in cut:
        l, r = (in_s(outline, fill, p) for p in places(a, b))
        if l != r: out.append((a, b) if l else (b, a))
    while True:
        ends, begins = collections.defaultdict(list), collections.defaultdict(list)
        for e in out: begins[e[0]].append(e); ends[e[1]].append(e)
        assert all(len(begins[c]) == len(ends[c]) for c in set(begins) | set(ends))
        for c in begins:
            if len(begins[c]) == 1 == len(ends[c]) and cross(ends[c][0][0], c, begins[c][0][1]) == 0:
                e, f = ends[c][0], begins[c][0]; out.remove(e); out.remove(f); out.append((e[0], f[1])); break
        else: return out

def key(c): return c[1], c[0]
def first(ring): return key(ring[0]), key(ring[1 % len(ring)])
def tree(rings):
    """Whether an order as in condition 9 exists: from the last ring to the first, take away one that has at most one corner in common with the rest."""
    l = [set(r) for r in rings]
    while l:
        for i, r in enumerate(l):
            if len(r & set().union(*l[:i], *l[i + 1:])) <= 1: del l[i]; break
        else: return False
    return True
def read(words):
    """The replies to the outlines, by the format, with nothing left at the end."""
    v = [int(w) for w in words]; i = 0; bad = []; out = []
    def take():
        nonlocal i
        i += 1; return v[i - 1]
    def number():
        n, d = take(), take()
        if d < 1 or math.gcd(n, d) != 1: bad.append('lowest terms')
        return F(n, d) if d else F(0)
    if take() != 0: return None, ['refused']
    while i < len(v): out.append((take(), [[[(number(), number()) for _ in range(take())] for _ in range(take())] for _ in range(take())]))
    return out, bad
def faults(outline, fill, reply, cut=None):
    reason, parts = reply; bad = []
    if outline is None: return [] if reply == (1, []) else ['M']
    cut = pieces(outline) if cut is None else cut; want = edges(outline, fill, cut)
    if not want: return [] if reply == (2, []) else ['no edge, and reason %d' % reason]
    if reason == 3: return ['reason 3'] + (['parts with it'] if parts else [])
    if reason != 0: return ['reason %d, but there are edges' % reason]
    if not parts or any(not p or any(not r for r in p) for p in parts): return ['something is empty']
    got = [e for p in parts for r in p for e in sides(r)]
    if collections.Counter(got) != collections.Counter(want): bad.append('5')
    if any(len(set(r)) != len(r) for p in parts for r in p): bad.append('6')
    for place in {q for a, b in cut for q in places(a, b)}:
        t = [[round_(r, place) for r in p] for p in parts]
        if any(p[0] not in (0, 1) or any(h not in (0, -1) for h in p[1:]) for p in t): bad.append('7')
        if any(any(p[1:]) and p[0] == 0 or sum(h != 0 for h in p[1:]) > 1 for p in t): bad.append('8, holes')
        inside = [p[0] != 0 and not any(p[1:]) for p in t]
        if sum(inside) > 1: bad.append('8, parts')
        if any(inside) != in_s(outline, fill, place): bad.append('S')
    if not all(tree(p) for p in parts): bad.append('9')
    if any(key(r[0]) != min(map(key, r)) for p in parts for r in p): bad.append('first corner')
    if any(first(a) >= first(b) for p in parts for a, b in zip(p[1:], p[2:])): bad.append('order of holes')
    if any(first(a[0]) >= first(b[0]) for a, b in zip(parts, parts[1:])): bad.append('order of parts')
    return sorted(set(bad))

def box(x, y, w, h, back=False): r = [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]; return r[::-1] if back else r
def outlines(seed, count):
    """Kinds of my own: rings by chance on a small grid, squares of a board, triangles of a board, frames with holes that touch, rings of diamonds, spikes and runs to and fro, stars, combs, and uneven numbers of any size."""
    g = random.Random(seed)
    def chance(n, k): return [(g.randint(0, n), g.randint(0, n)) for _ in range(k)]
    def board():
        n = g.randint(2, 5); return [[box(x, y, 1, 1, g.random() < .5)] for x in range(n) for y in range(n) if g.random() < .55]
    def pierced():
        n = g.randint(3, 6); return [[box(0, 0, n, n)] + [box(x, y, 1, 1, g.random() < .5) for x in range(n) for y in range(n) if g.random() < .35]]
    def triangles():
        n = g.randint(2, 4); l = []
        for x in range(n):
            for y in range(n):
                a, b, c, d = box(x, y, 1, 1); two = [(a, b, c), (a, c, d)] if g.random() < .5 else [(a, b, d), (b, c, d)]; l += [list(t) for t in two if g.random() < .5]
        return [[t] for t in l] if g.random() < .5 else [[box(-g.randint(0, 1), 0, n + 1, n)] + l]
    def diamonds():
        n = g.randint(2, 4); l = [[(2 * x + 1, 2 * y), (2 * x + 2, 2 * y + 1), (2 * x + 1, 2 * y + 2), (2 * x, 2 * y + 1)] for x in range(n) for y in range(n) if g.random() < .7]
        return [[box(0, 0, 2 * n, 2 * n)] + l] if g.random() < .6 else [[r] for r in l]
    def spikes():
        r = box(0, 0, 4, 4)
        for _ in range(g.randint(1, 4)): i = g.randrange(len(r)); r[i:i + 1] = [r[i], (g.randint(-1, 5), g.randint(-1, 5)), r[i]]
        return [[r]]
    def star():
        n = g.choice((5, 7, 8, 9)); s = g.randint(2, 3); p = [(round(50 * math.cos(2 * math.pi * i / n)), round(50 * math.sin(2 * math.pi * i / n))) for i in range(n)]
        return [[[p[i * s % n] for i in range(n)]]]
    def mixed(): return [[chance(g.randint(2, 5), g.randint(0, 6)) for _ in range(g.randint(0, 3))] for _ in range(g.randint(0, 3))]
    def nested():
        l = []; a, b = 0, 14
        while b - a > 1: l.append(box(a, a, b - a, b - a, g.random() < .5)); a += g.randint(0, 2); b -= g.randint(0, 2)
        return [l] if g.random() < .5 else [l[i:i + 2] for i in range(0, len(l), 2)]
    def twice():
        o = mixed(); return o + [[list(r) for r in p] for p in o[:g.randint(0, 2)]] + ([[r[::-1] for r in p] for p in o[:1]])
    kinds = [lambda: [[chance(g.randint(2, 7), g.randint(3, 9))]], board, pierced, triangles, diamonds, spikes, star, mixed, nested, twice]
    for i in range(count):
        o = kinds[i % len(kinds)]()
        how = g.randrange(4)
        if how == 1: a, b, c, d = g.choice(((0, -1, 1, 0), (1, 1, 0, 1), (2, 1, -1, 3), (1, 0, 0, -1), (3, -2, 5, 7))); o = [[[(a * x + b * y, c * x + d * y) for x, y in r] for r in p] for p in o]
        if how == 2: k, dx, dy = g.choice((1, 10 ** 11 + 7, 10 ** 12)), g.randint(-10 ** 16, 10 ** 16), g.randint(-10 ** 16, 10 ** 16); o = [[[(k * x + dx, k * y + dy) for x, y in r] for r in p] for p in o]
        if how == 3 and len({c for p in o for r in p for c in r}) < 60: e = {c: (c[0] * 1000 + g.choice((0, 0, 0, g.randint(-9, 9))), c[1] * 1000 + g.choice((0, 0, 0, g.randint(-9, 9)))) for p in o for r in p for c in r}; o = [[[e[c] for c in r] for r in p] for p in o]
        yield o
def words(o): return ['M'] if o is None else [len(o), *(w for p in o for w in (len(p), *(v for r in p for v in (len(r), *(n for c in r for n in c)))))]
def run(program, lines):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t / 'in').write_text(''.join(' '.join(map(str, l)) + '\n' for l in lines)); r = subprocess.run([program, t / 'in', t / 'out'], capture_output=True)
        if r.returncode: raise SystemExit(f'exit code {r.returncode} {r.stderr[:300]}')
        return (t / 'out').read_text().split('\n')[:-1]
def main(program, seed, count, show=6):
    l = list(outlines(seed, count)); asked = [(o, f) for o in l for f in range(3)]; got = run(program, [[6, f, 3, *words(None), *words(o), *words(o)] for o, f in asked]); n = collections.Counter(); shown = 0; cuts = {}
    assert len(got) == len(asked)
    for i, ((o, f), line) in enumerate(zip(asked, got)):
        out, bad = read(line.split())
        if out is None or len(out) != 3 or out[0] != (1, []) or out[1] != out[2]: its = ['format']
        else:
            if i % 3 == 0: cut = pieces(o)
            its = sorted(set(bad + faults(o, f, out[1], cut))); reason, parts = out[1]; n['asked'] += 1; n['reason %d' % reason] += 1; n['parts'] += len(parts); n['holes'] += sum(len(p) - 1 for p in parts); n['with two rings that touch'] += any(set(a) & set(b) for p in parts for j, a in enumerate(p) for b in p[:j])
        for b in its: n['WRONG ' + b] += 1
        if its and shown < show: shown += 1; print(its, 'asked', ' '.join(map(str, [6, f, 1, *words(o)]))[:500], 'got', line[:300])
    print(dict(n)); return any(k.startswith('WRONG') for k in n)
if __name__ == '__main__': sys.exit(main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])))
