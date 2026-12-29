"""A program of my own from section 3 of rule_8.md, against the runner: own.py RUNNER SEED COUNT
Written before reading model.py closely enough to follow it; differs on purpose: a tree is folded from its last node to its first, feature 0 uses an integer root of
a scaled number, the weather is interpolated along x and then y when nothing is missing, and the nodes are marked in an array."""
import sys, random, subprocess, tempfile, pathlib, collections
from fractions import Fraction as F
from math import isqrt, floor
H = 43_200_000; G = 10**9
def rel(u, v): return F(0) if u == v == 0 else F(u - v, u + v)
def simple(b):                      # features 1..8
    b1, b2, b3, b4, b5, b6, b7, t = b
    return {1: rel(b5, b6), 2: rel(b5, b4), 3: rel(b3, b5), 4: F(3, 2) * (b5 - b4) / (F(1, 2) + b4 + b5), 5: rel(b6, b5), 6: rel(b5, b7),
            7: (F(356, 1000)*b1 + F(13, 100)*b2 + F(373, 1000)*b3 + F(85, 1000)*b4 + F(72, 1000)*b5 - F(18, 1000)) / F(1016, 1000), 8: F(341802, 10**8) * t + 149}
def f0_le(b4, b5, lim):             # (2n+1 - sqrt(D))/2 <= lim/1e9  <=>  sqrt(D)*1e9 >= (2n+1)*1e9 - 2 lim ; integers: ceil test on isqrt
    D = (2*b5 + 1)**2 - 8*(b5 - b4); need = (2*b5 + 1)*G - 2*lim
    return isqrt(D * G * G) >= need # need whole: sqrt(X) >= n  <=>  isqrt(X) >= n
def quantity(cells, place, x, y, leave):
    x1, x2, y1, y2 = place; ax = F(x - x1, x2 - x1); ay = F(y - y1, y2 - y1)
    if None not in cells:
        lo = cells[0] + (cells[1] - cells[0]) * ax; hi = cells[2] + (cells[3] - cells[2]) * ax; return lo + (hi - lo) * ay
    use = [(c, (ax if i & 1 else 1 - ax) * (ay if i & 2 else 1 - ay)) for i, c in enumerate(cells)]; use = [(c, w) for c, w in use if w > 0]
    if not leave and any(c is None for c, _ in use): return None
    use = [(c, w) for c, w in use if c is not None]
    return sum(c * w for c, w in use) / sum(w for _, w in use) if use else None
def bad_tree(t):
    n = len(t)
    if not 1 <= n <= 100000: return True
    seen = bytearray(n); seen[0] = 1
    for i, v in enumerate(t):
        if len(v) == 1:
            if abs(v[0]) > 10**12: return True
            continue
        f, lim, p, q = v
        if f not in range(26) or abs(lim) > 10**18: return True
        for k in (p, q):
            if k <= i or k >= n or seen[k]: return True
            seen[k] = 1
    return 0 in seen
def refused(q):
    if len(q['images']) > 100 or len(q['zones']) > 20 or len(q['forests']) > 20: return 11
    if any(b is not None and not 0 <= b <= 65535 for p in q['pixels'] for b in p[2:]): return 12
    ts = [t for t, _ in q['images']]
    if any(abs(t) > 10**14 for t in ts + [q['time']]) or ts != sorted(set(ts)): return 13
    if any(v is not None and abs(v) > 10**18 for _, l in q['images'] for c in l for v in c): return 14
    x1, x2, y1, y2 = q['place']
    if max(map(abs, q['place'])) > 10**12 or not (x1 < x2 and y1 < y2) or any(not (x1 <= p[0] <= x2 and y1 <= p[1] <= y2) for p in q['pixels']): return 15
    fz = [z for z, _ in q['forests']]
    if any(z not in range(1, 101) for z in q['zones'] + fz) or len(set(q['zones'])) != len(q['zones']) or len(set(fz)) != len(fz): return 16
    if any(not 1 <= len(ts) <= 1000 or any(bad_tree(t) for t in ts) for _, ts in q['forests']): return 17
    if not (1 <= q['a'] <= G and 1 <= q['b'] <= G): return 18
    return 0
def one(q, p):
    x, y, *b = p
    if not q['zones']: return [None, 1, None]
    z = q['zones'][0]; mine = [t for w, t in q['forests'] if w == z]
    if not mine: return [None, 2, z]
    if None in b: return [None, 3, z]
    day = [l for t, l in q['images'] if -H <= t - q['time'] < H]
    if not day: return [None, 4, z]
    feats = simple(b)
    for k in range(17):
        cells = []
        for c in range(4):
            known = [l[k][c] for l in day if l[k][c] is not None]; cells.append(F(sum(known), len(known)) if known else None)
        v = quantity(cells, q['place'], x, y, q['leave'])
        if v is None: return [None, 5, z]
        feats[9 + k] = v / G
    total = 0
    for t in mine[0]:
        val = [None] * len(t)
        for i in range(len(t) - 1, -1, -1):
            v = t[i]
            if len(v) == 1: val[i] = v[0]
            else: val[i] = val[v[2] if (f0_le(b[3], b[4], v[1]) if v[0] == 0 else feats[v[0]] * G <= v[1]) else v[3]]
        total += val[0]
    return [floor(F(total, len(mine[0])) * q['a'] / q['b'] + F(1, 2)), 0, z]
def answer(q):
    r = refused(q); return [r] if r else [0] + [w for p in q['pixels'] for w in one(q, p)]
def words(q):
    l = [q['leave'], q['a'], q['b'], q['time'], *q['place'], len(q['zones']), *q['zones'], len(q['images'])]
    for t, c in q['images']: l += [t] + [v for f in c for v in f]
    l += [len(q['forests'])]
    for z, ts in q['forests']:
        l += [z, len(ts)]
        for t in ts: l += [len(t)] + [w for n in t for w in ((0, *n) if len(n) == 1 else (1, *n))]
    return l + [len(q['pixels'])] + [v for p in q['pixels'] for v in p]
# ---- made-up questions
def limit_near(r, q, p, f):
    """A limit at, or one step from, the largest whole number of billionths that decides feature f of pixel p."""
    b = p[2:]
    if None in b: return r.randint(-10**10, 10**10)
    if f == 0:
        D = (2*b[4] + 1)**2 - 8*(b[4] - b[3]); v = ((2*b[4] + 1)*G - isqrt(D*G*G)) // 2
    elif f < 9: v = floor(simple(b)[f] * G)
    else:
        day = [l for t, l in q['images'] if -H <= t - q['time'] < H]; cells = []
        for c in range(4):
            k = [l[f-9][c] for l in day if l[f-9][c] is not None]; cells.append(F(sum(k), len(k)) if k else None)
        v = quantity(cells, q['place'], p[0], p[1], True); v = 0 if v is None else floor(v)
    return max(-10**18, min(10**18, v + r.choice((-1, 0, 0, 1))))
def made_tree(r, q, splits):
    # children are placed anywhere behind: grow by turning a leaf into a split, then number by a random order that keeps a parent before its children
    kids = {0: None}; n = 1
    for _ in range(splits):
        k = r.choice([i for i in kids if kids[i] is None]); kids[k] = (n, n + 1); kids[n] = kids[n + 1] = None; n += 2
    order = []; ready = [0]
    while ready: k = ready.pop(r.randrange(len(ready))); order.append(k); ready += kids[k] or ()
    at = {k: i for i, k in enumerate(order)}; out = []
    for k in order:
        if kids[k] is None: out.append((r.choice((10**12, -10**12, r.randint(-9, 9), r.randint(-10**7, 10**8))),))
        else:
            f = r.randrange(26); p = r.choice(q['pixels']) if q['pixels'] else [0, 0] + [None]*8
            c = [at[kids[k][0]], at[kids[k][1]]]; r.random() < .5 and c.reverse(); out.append((f, limit_near(r, q, p, f), *c))
    return out
def made(r):
    e = lambda *l: r.choice(l)
    T = e(0, 10**14, -10**14, 1672117505749, r.randint(-10**6, 10**6)); x1 = e(-10**12, 0, -3, r.randint(-10**11, 0)); y1 = e(-10**12, 0, 5, r.randint(-10**11, 0)); x2 = e(10**12, x1 + 1, x1 + r.randint(2, 9)); y2 = e(10**12, y1 + 1, y1 + r.randint(2, 9))
    top = e(10, 300, 65535); band = lambda: e(0, 65535, r.randint(0, top), r.randint(0, top), r.randint(0, top)) if r.random() < .985 else None
    pixels = [[e(x1, x2, r.randint(x1, x2)), e(y1, y2, r.randint(y1, y2))] + [band() for _ in range(8)] for _ in range(e(0, 1, 1, 2, 3, 5))]
    ts = sorted({t for t in (T + e(-H-1, -H, -H+1, 0, H-1, H, H+1, r.randint(-2*H, 2*H)) for _ in range(e(0, 1, 2, 3, 6))) if abs(t) <= 10**14})
    miss = e(0, 0, .02, .2); size = e(3, 10**9, 10**18); num = lambda: None if r.random() < miss else e(r.randint(-size, size), r.randint(-size, size), size, -size, 0)
    images = [(t, [[num() for _ in range(4)] for _ in range(17)]) for t in ts]
    if images and r.random() < .1: images[r.randrange(len(images))] = (images[0][0] if len(images) == 1 else images[-1][0], [[None]*4 for _ in range(17)]); images = sorted(dict(images).items())
    zones = r.sample(range(1, 101), e(0, 1, 1, 2, 3, 20)); q = dict(leave=r.randrange(2), a=e(1, G, r.randint(1, 1000)), b=e(1, 2, G, 10**4, 10**6), time=T, place=[x1, x2, y1, y2], zones=zones, images=images, pixels=pixels, forests=[])
    fz = zones[:e(1, 1, 1, 2)] if r.random() < .9 else []; fz += r.sample([z for z in range(1, 101) if z not in fz and z not in zones], e(0, 0, 1, 2)); r.shuffle(fz)
    q['forests'] = [(z, [made_tree(r, q, e(0, 1, 2, 3, 6, 12)) for _ in range(e(1, 2, 3, 4))]) for z in fz]
    return q
def faults(r, q):
    """One or more faults, each in place. Returns their names."""
    def tree(): 
        ts = [(i, j) for i, (_, l) in enumerate(q['forests']) for j in range(len(l))]
        return r.choice(ts) if ts else None
    def pix(i, v):
        if q['pixels']: r.choice(q['pixels'])[i] = v
    def damage():
        at = tree()
        if at is None: return
        t = list(q['forests'][at[0]][1][at[1]]); sp = [i for i, n in enumerate(t) if len(n) == 4]; k = r.randrange(16)
        if not sp: t = [[], [(10**12+1,)], t + [(1,)], [(-10**12-1,)]][k % 4]
        else:
            i = r.choice(sp); n = list(t[i])
            if k == 0: n[2] = i
            elif k == 1: n[3] = i
            elif k == 2: n[2] = n[3]
            elif k == 3: n[3] = len(t)
            elif k == 4: n[2] = 0
            elif k == 5: n[2] = -1
            elif k == 6: n[0] = r.choice((26, -1))
            elif k == 7: n[1] = r.choice((10**18+1, -10**18-1))
            elif k == 8: t = t + [(5,)]
            elif k == 9: t = t[:-1]
            elif k == 10: t = t + [(0, 0, len(t)+1, len(t)+2), (1,), (2,)]
            elif k == 11: j = r.choice(sp); n[2] = t[j][2]          # two splits, one node
            elif k == 12: t[-1], t[i] = t[i], t[-1]; n = list(t[i])
            elif k == 13: n[2], n[3] = n[3], n[2]                    # still a tree: another answer
            elif k == 14: n = [7]                                    # a split turned into a leaf: its part is cut off
            elif k == 15: t.reverse(); n = list(t[i])
            t[i] = tuple(n)
        l = list(q['forests'][at[0]][1]); l[at[1]] = t; q['forests'][at[0]] = (q['forests'][at[0]][0], l)
    def image():
        if q['images']:
            i = r.randrange(len(q['images'])); t, c = q['images'][i]; c = [list(f) for f in c]; c[r.randrange(17)][r.randrange(4)] = r.choice((10**18+1, -10**18-1)); q['images'][i] = (t, c)
    def times():
        if len(q['images']) > 1: q['images'].reverse()
        elif q['images']: q['images'] *= 2
    def moved(i, v): q['place'][i] = v
    all_ = [lambda: q.update(images=[(i, [[0]*4]*17) for i in range(101)]), lambda: q.update(zones=list(range(1, 22))), lambda: q.update(forests=[(i, [[(1,)]]) for i in range(1, 22)]), lambda: pix(r.randrange(2, 10), r.choice((-1, 65536))),
            times, lambda: q.update(time=r.choice((10**14+1, -10**14-1))), image, lambda: moved(r.randrange(4), r.choice((10**12+1, -10**12-1))), lambda: moved(1, q['place'][0]), lambda: moved(3, q['place'][2]), lambda: pix(0, q['place'][1]+1), lambda: pix(0, q['place'][0]-1),
            lambda: pix(1, q['place'][3]+1), lambda: pix(1, q['place'][2]-1), lambda: q.update(zones=q['zones'] + [r.choice((0, 101, -5))]), lambda: q.update(zones=q['zones'] + q['zones'][:1]), lambda: q.update(forests=q['forests'] + q['forests'][:1]),
            lambda: q.update(forests=q['forests'] + [(r.choice((0, 101)), [[(1,)]])]), lambda: q.update(forests=[(5, [])]), damage, damage, damage, damage, lambda: q.update(a=r.choice((0, 10**9+1, -1))), lambda: q.update(b=r.choice((0, 10**9+1, -1)))]
    for f in r.sample(all_, r.choice((1, 1, 2, 2, 3))): f()
def main():
    run, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); qs = []; seen = collections.Counter()
    for i in range(count):
        q = made(r)
        if i % 3 == 2: q['place'] = list(q['place']); faults(r, q)
        qs.append(q)
    want = [answer(q) for q in qs]
    with tempfile.TemporaryDirectory() as d:
        a, b = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; a.write_text(''.join(' '.join('M' if v is None else str(v) for v in words(q)) + '\n' for q in qs)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    assert len(got) == len(want); wrong = 0
    for q, w, g in zip(qs, want, got):
        g = [None if v == 'M' else int(v) for v in g.split()]
        if w[0]: seen[f'refused {w[0]}'] += 1
        for y in w[2::3]: seen[f'reason {y}'] += 1
        if g != w: wrong += 1; wrong < 4 and print('question', str(q)[:1500], '\n mine', w, '\n runner', g)
    print(dict(sorted(seen.items())), wrong, 'of', count, 'differ'); sys.exit(wrong > 0)
if __name__ == '__main__': main()
