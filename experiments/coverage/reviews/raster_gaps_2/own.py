"""The gaps of a raster, from the words of section 2 of rule_8.md alone. own.py PROGRAM SEED COUNT compares it with the proved program.
The value is worked out with decimals. Close to a whole number the roots are split into square-free parts, which decides an exact half."""
import json, random, subprocess, sys, tempfile, pathlib, collections
from decimal import Decimal as D, getcontext, localcontext
from fractions import Fraction as F
import math
M15 = 10**15; seen = collections.Counter()
def free(n):
    r = 1; p = 2
    while p*p <= n:
        while n % (p*p) == 0: n //= p*p; r *= p
        p += 1
    return r, n
def exactly(parts, x):
    d = collections.defaultdict(F)
    for v, n in parts: r, s = free(n); d[s] += (v-x)*F(r, n)
    return not any(d.values())
def root_round(parts, a, b):
    parts = [(v*F(a, b), n) for v, n in parts]
    for digits in (80, 900):
        with localcontext() as c:
            c.prec = digits
            w = [1/D(n).sqrt() for _, n in parts]
            z = sum(D(v.numerator)/D(v.denominator)*u for (v, _), u in zip(parts, w))/sum(w) + D('0.5')
            near = int(z.to_integral_value()); k = math.floor(z)
            if abs(z-near) > D(10)**(-(digits-45)): return k
            if exactly(parts, F(2*near-1, 2)): seen['exact half'] += 1; return near
    raise SystemExit('undecided')
def answer(q):
    c = q['cells']; H = len(c); W = len(c[0]) if c else 0
    if not (1 <= H <= 4000 and 1 <= W <= 4000): return {'refused': 'Size'}
    if q['reach'] != 'size' and not 1 <= q['reach'] <= 10000: return {'refused': 'Reach'}
    if abs(q['low']) > M15: return {'refused': 'Low'}
    if any(v is not None and abs(v) > M15 for r in c for v in r): return {'refused': 'Value'}
    if not (1 <= q['a'] <= 10**9 and 1 <= q['b'] <= 10**9): return {'refused': 'Scale'}
    R = max(H, W) if q['reach'] == 'size' else q['reach']
    ok = lambda y, x: c[y][x] is not None and c[y][x] >= q['low']
    values, marks = [], []
    for j in range(H):
        vs, ms = [], []
        for i in range(W):
            if ok(j, i): vs.append((2*c[j][i]*q['a']+q['b'])//(2*q['b'])); ms.append(0); continue
            quarters = collections.defaultdict(list)
            for y in range(H):
                for x in range(W):
                    if ok(y, x): quarters[x > i, y > j].append(((x-i)**2+(y-j)**2, abs(x-i), abs(y-j), c[y][x]))
            parts = []
            for l in quarters.values():
                n = min(l)[0]
                if n > R*R: seen['out of reach'] += 1; continue
                l = [e for e in l if e[0] == n]; seen[f'tie of {len(l)}'] += len(l) > 1
                v = F(sum(e[3] for e in l), len(l)) if q['tie'] == 'mean' else F(min(l, key=lambda e: e[1 if q['tie'] == 'column' else 2])[3])
                parts.append((v, n))
            if parts: vs.append(root_round(parts, q['a'], q['b'])); ms.append(1)
            else: vs.append(None); ms.append(2)
        values.append(vs); marks.append(ms)
    return {'values': values, 'marks': marks}
def run(program, qs):
    with tempfile.TemporaryDirectory() as d:
        i, o = pathlib.Path(d)/'i', pathlib.Path(d)/'o'; i.write_text(''.join(json.dumps(q)+'\n' for q in qs)); subprocess.run([program, i, o], check=True, capture_output=True)
        return [json.loads(l) for l in o.read_text().splitlines()]
def made(r):
    kind = r.random(); W, H = (1, r.randint(1, 40)) if kind < .12 else (r.randint(1, 40), 1) if kind < .24 else (r.randint(1, 12), r.randint(1, 12))
    fill = r.choice([0, .02, .05, .1, .3, .5, .9, 1]); big = r.choice([1, 3, 10, 1000, M15])
    q = {'question': 'gaps', 'cells': [[r.choice([-big, big, r.randint(-big, big)]) if r.random() < fill else None for _ in range(W)] for _ in range(H)],
         'low': r.choice([-M15, -M15, 0, 1, big, -big, M15]), 'reach': r.choice(['size', 1, 2, 3, 4, 5, 6, 10, 9999, 10000]), 'tie': r.choice(['mean', 'column', 'row']),
         'a': r.choice([1, 1, 2, 3, 10, 7, 10**9]), 'b': r.choice([1, 1, 2, 3, 12, 60, 10**9, 999999937])}
    for _ in range(r.choice([0, 0, 0, 0, 0, 1, 2, 2])):
        f = r.randrange(6)
        if f == 0: q['reach'] = r.choice([0, -1, 10001, -5])
        elif f == 1: q['low'] = r.choice([M15+1, -M15-1])
        elif f == 2 and q['cells'] and q['cells'][-1]: q['cells'][-1][-1] = r.choice([M15+1, -M15-1])
        elif f == 3: q['a'] = r.choice([0, 10**9+1, -1])
        elif f == 4: q['b'] = r.choice([0, 10**9+1, -1])
        elif f == 5: q['cells'] = r.choice([[], [[]], [[], []], [[None]*4001], [[1]]*4001])
    return q
if __name__ == '__main__':
    r = random.Random(int(sys.argv[2])); qs = [made(r) for _ in range(int(sys.argv[3]))]; bad = 0
    for q, g in zip(qs, run(sys.argv[1], qs), strict=True):
        w = answer(q); seen[w.get('refused', 'answered')] += 1
        for m in w.get('marks', []):
            for x in m: seen[f'mark {x}'] += 1
        if w != g:
            bad += 1
            if bad < 4: print(json.dumps(q)[:600], '\n own', str(w)[:300], '\n got', str(g)[:300])
    print(dict(seen)); print(bad, 'differ of', len(qs)); sys.exit(bool(bad))
