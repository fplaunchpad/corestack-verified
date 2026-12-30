#!/usr/bin/env python3
"""quest.py SEED NUMBER   questions about repaired outlines, one in a line."""
import random, sys
R = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); LX, LY = 180 * 10**15, 60 * 10**15
def grid(n, k): return [(R.randint(0, k), R.randint(0, k)) for _ in range(n)]
def rect(x, y, a, b, r=0): c = [(x, y), (x + a, y), (x + a, y + b), (x, y + b)]; k = R.randrange(4); c = c[k:] + c[:k]; return c[::-1] if r else c
def rr(k): return rect(R.randint(0, k), R.randint(0, k), R.randint(0, k), R.randint(0, k), R.random() < .4)
def star():                                   # many sides through one point
    c = []; 
    for _ in range(R.randint(2, 6)):
        a, b, m, n = R.randint(-4, 4), R.randint(-4, 4), R.randint(1, 3), R.randint(1, 3); c += [(20 + a * m, 20 + b * m), (20 - a * n, 20 - b * n)]
    return c
def corners_on(r):                            # corners in the middle of sides, corners twice
    o = []
    for p, q in zip(r, r[1:] + r[:1]):
        o.append(p)
        if R.random() < .3: o.append(p)
        if R.random() < .4 and (p[0] + q[0]) % 2 == 0 == (p[1] + q[1]) % 2: o.append(((p[0] + q[0]) // 2, (p[1] + q[1]) // 2))
        if R.random() < .1: o += [grid(1, 6)[0], p]        # a spike
    return o
def ring():
    k = R.randrange(9)
    if k == 0: return grid(R.randint(0, 2), 5)
    if k == 1: return rr(5)
    if k == 2: r = grid(R.randint(3, 5), 5); return r * R.choice([2, 2, 3])
    if k == 3: r = grid(R.randint(2, 5), 5); return r + r[::-1]
    if k == 4: return star()
    if k == 5: return corners_on(rr(6) if R.random() < .5 else grid(R.randint(3, 5), 6))
    if k == 6: return grid(R.randint(3, 9), R.choice([2, 3, 7, 50]))
    if k == 7: r = rr(6); return r + rr(6)
    return grid(R.randint(3, 6), 10)
def outline():
    k = R.randrange(8)
    if k == 0: return [[ring()]]
    if k == 1: return [[ring()] for _ in range(R.randint(2, 3))]
    if k == 2: return [[ring() for _ in range(R.randint(0, 3))] for _ in range(R.randint(0, 3))]
    if k == 3: return [[rect(0, 0, 9, 9, R.random() < .5)] + [rect(R.randint(0, 8), R.randint(0, 8), R.randint(1, 4), R.randint(1, 4), R.random() < .5) for _ in range(R.randint(1, 3))]]
    if k == 4: n = R.randint(2, 4); return [[rect(3 * i, 3 * R.randint(0, 1), 3, 3, R.random() < .5)] for i in range(n)]   # common sides and corners
    if k == 5: a = [rect(i, i, 12 - 2 * i, 12 - 2 * i, R.random() < .5) for i in range(R.randint(2, 5))]; return [a] if R.random() < .5 else [[r] for r in a]
    if k == 6: r = ring(); return [[r], [r[::-1]]] if R.random() < .5 else [[r, r]]
    return [[star()], [ring()]] if R.random() < .5 else [[star()]]
def move(o):                                  # other sizes and places, also at the ends of the range
    k = R.randrange(7); f = lambda g: [[[g(*p) for p in r] for r in t] for t in o]
    if k == 0:
        xs = sorted({p[0] for t in o for r in t for p in r}); ys = sorted({p[1] for t in o for r in t for p in r})
        if not xs: return o
        X, Y = sorted(R.choice([-LX, LX, R.randint(-LX, LX)]) for _ in xs), sorted(R.choice([-LY, LY, R.randint(-LY, LY)]) for _ in ys)
        X[0], X[-1], Y[0], Y[-1] = -LX, LX, -LY, LY; a, b = dict(zip(xs, X)), dict(zip(ys, Y)); return f(lambda x, y: (a[x], b[y]))
    if k == 1: a, b, c, d = [R.randint(-3, 3) for _ in range(4)]; return f(lambda x, y: (a * x + b * y, c * x + d * y))
    if k == 2: s = R.randint(1, 10**15); u, v = R.randint(-10**17, 10**17), R.randint(-10**16, 10**16); return f(lambda x, y: (u + s * x, v + s * y))
    if k == 3: return f(lambda x, y: (LX - x, LY - y))
    if k == 4: return f(lambda x, y: (-y, x))
    return o
def line(fill, os): return ' '.join(map(str, [6, fill, len(os)] + [w for o in os for w in (['M'] if o is None else [len(o)] + [v for t in o for v in [len(t)] + [z for r in t for z in [len(r)] + [c for p in r for c in p]]])]))
def main():
    for _ in range(N):
        os = [None if R.random() < .1 else move(outline()) for _ in range(R.choice([1, 1, 1, 2, 3, 0] if R.random() < .3 else [1]))]; fill = R.choice([0, 1, 2, 2]); k = R.random()
        if k < .02: fill = R.choice([-1, 3, 7, 10**20])
        if k > .97 and os and os[-1] and os[-1][-1:] and os[-1][-1][-1:]: os[-1][-1][-1].append(R.choice([(LX + 1, 0), (-LX - 1, 0), (0, LY + 1), (0, -LY - 1), (LX, LY)]))
        l = line(fill, os)
        if .02 < k < .04: w = l.split(); j = R.randrange(len(w)); w[j] = R.choice(['M', '-1', '5', '', 'x', '1.0', '7']); l = ' '.join(w)
        if .04 < k < .045: l += R.choice([' 0', ' M'])
        print(l)
if __name__ == '__main__': main()
