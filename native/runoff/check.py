"""Compare the program with exact fractions, on chosen edges and random input.

Usage: python3 check.py RUNOFF_PROGRAM [LIST]
LIST is the output of `retention list` in ../../spec, to test the lookup of retentions."""
import json, math, pathlib, random, subprocess, sys
from decimal import Decimal, getcontext
from fractions import Fraction as F
random.seed(1); getcontext().prec = 40
program = sys.argv[1]
seen = []
def ask(lines):
    out = [[int(x) for x in l.split()] for l in subprocess.run([program], input='\n'.join(lines)+'\n', capture_output=True, text=True, check=True).stdout.splitlines()]
    seen.extend(zip(lines, out)); return out
row = lambda xs: ' '.join(map(str, xs))

# The definition, in millimetres and exact.
def scs(P, S): return F(0) if P < S/5 or P == S == 0 else (P - S/5)**2 / (P - S/5 + S)
def day(rain, s, d):
    """Exact runoff in micrometres, or None."""
    past = rain[max(d-5, 0):d+1]
    if d < 5 or -1 in past: return None
    P5 = F(sum(past[:-1]), 1000)
    S = s[0] if P5 <= 35 else s[1] if P5 <= F(105, 2) else s[2]
    return 1000*scs(F(rain[d], 1000), F(S, 1000))
down = lambda x: -1 if x is None else math.floor(x)

EDGE = [0, 1, 2, 200, 7000, 35000, 35001, 34999, 52500, 52501, 52499, 100000, 1999999, 2000000]
def rain(n, gaps=0.05):
    kind = random.random()
    def one():
        if random.random() < gaps: return -1
        if kind < .4: return random.choice(EDGE)
        if random.random() < .5: return 0
        return random.randint(0, 2000000) if kind < .5 else int(random.expovariate(1/15000))
    return [min(one(), 2000000) for _ in range(n)]
def hold():
    x = random.random()
    return 0 if x < .1 else 10000000 if x < .15 else random.randint(0, 10000000) if x < .3 else 5*random.choice(EDGE) if x < .45 else random.randint(0, 400000)

# Five days that add up to each limit, then a storm.
cases = []
for five in (0, 34999, 35000, 35001, 52499, 52500, 52501):
    for P in (0, 1, 19999, 20000, 20001, 80000, 2000000):
        for s in ((100000, 50000, 20000), (0, 0, 0), (400004, 400000, 399999), (10000000,)*3):
            cases.append(([five//5]*4 + [five - 4*(five//5), P], s))
cases += [(r, (50000, 20000, 10000)) for r in ([], [5], [1]*5, [1]*6, [-1]*9, [0, 0, 0, 0, 0, -1, 9, 9, 9, 9, 9, 90000])]
cases += [(rain(random.randint(0, 60)), (hold(), hold(), hold())) for _ in range(4000)]
got = ask([f'unit|{row(r)}|{s[0]}|{s[1]}|{s[2]}' for r, s in cases])
for (r, s), g in zip(cases, got): assert g == [0] + [down(day(r, s, d)) for d in range(len(r))], (r, s, g)
print('units:', len(cases), 'series,', sum(len(r) for r, _ in cases), 'days equal')

cases = []; worst = F(0)
for _ in range(1500):
    n = random.randint(1, 12); big = random.random() < .2
    areas = [0 if random.random() < .1 else random.randint(0, 2*10**12//n if big else 10**6) for _ in range(n)]
    if sum(areas): cases.append((rain(random.randint(6, 40), .02), [(hold(), hold(), hold()) for _ in range(n)], areas))
got = ask([f'watershed|{row(r)}|{row(x[0] for x in s)}|{row(x[1] for x in s)}|{row(x[2] for x in s)}|{row(a)}' for r, s, a in cases])
days = 0
for (r, s, a), g in zip(cases, got):
    want = [0]
    for d in range(len(r)):
        q = [day(r, x, d) for x in s]
        if q[0] is None: want.append(-1); continue
        whole = sum(math.floor(x)*y for x, y in zip(q, a))//sum(a); want.append(whole)
        gap = sum(x*y for x, y in zip(q, a))/sum(a) - whole
        assert 0 <= gap < 2 and whole <= r[d]; worst = max(worst, gap); days += 1
    assert g == want, (r, s, a)
print('watersheds:', len(cases), 'series,', days, 'days equal, at most', f'{float(worst):.2f}', 'micrometres below the exact mean')

BAD = [('unit|0 0 -2|1|1|1', 1), ('unit|2000001|1|1|1', 1), ('unit|0|-1|1|1', 2), ('unit|0|1|1|10000001', 2),
       ('watershed|0|1|1|1|1 2', 4), ('watershed|0|1 2|1|1|1', 4), ('watershed|0|1|1|1|0', 5), ('watershed|0||||', 5),
       ('watershed|0|1 1|1 1|1 1|2000000000000 1', 5), ('watershed|0|1|1|1|-1', 3), ('watershed|0|1|1|1|2000000000001', 3),
       ('watershed|4611686018427387903|1|1|1|1', 1), ('watershed|0|1|-7|1|1', 2),
       ('retentions|true|8|0|0', 6), ('retentions|true|0|4|0', 6), ('retentions|true|0|0|-1', 6), ('retentions|true|-1|0|0', 6)]
for (q, why), g in zip(BAD, ask([q for q, _ in BAD])): assert g[0] == why and not any(g[1:]), (q, g)
print('refused:', len(BAD))

# The table against the exponential itself, not Lean's approximation of it.
if len(sys.argv) > 2:
    N = {0: (30, 55, 70, 77), 1: (39, 61, 74, 80), 2: (39, 61, 74, 80), 3: (49, 69, 79, 84), 4: (64, 75, 82, 85), 5: (82, 88, 91, 93)}
    rows = [l.split() for l in open(sys.argv[2])]; ask_, want = [], []; far = Decimal(0)
    for w, k, g, b, *v in rows:
        b = int(b); v = [int(x) for x in v]
        for slope in ({50*b, 50*b+49} if b < 100 else {5000, 5001, 10**15}): ask_.append(f'retentions|{w}|{k}|{g}|{slope}'); want.append([0]+v)
        if int(k) < 6:
            c = Decimal(N[int(k)][int(g)]); s = Decimal(2*b+1)/400 if b < 100 else Decimal('.5')
            c = c*((Decimal('.00673')*(100-c)).exp()-1)/3*(1-2*(Decimal('-13.86')*s).exp())+c
            for x, y in zip((Decimal('4.2')*c/(10-Decimal('.058')*c), c, 23*c/(10+Decimal('.13')*c)), v):
                far = max(far, abs(1000*(25400/x-254)-y))
    assert ask(ask_) == want; assert far <= Decimal('.500001')
    print('retentions:', len(want), 'lookups equal to Lean, at most', f'{far:.4f}', 'micrometres from the formula')
    # What a bin of slopes costs: one storm on crops and trees, at the ends of the bins.
    T = {(int(k), int(g), int(b)): [int(x) for x in v] for w, k, g, b, *v in rows if w == 'true'}
    for k, name in ((4, 'crops'), (0, 'trees')):
        d = max((float(abs(scs(F(P), F(T[k, g, b][i], 1000)) - scs(F(P), F(T[k, g, b+1][i], 1000)))), P) for P in range(5, 300, 5) for g in range(4) for b in range(99) for i in range(3))
        print(f'{name}: between the middles of two neighbouring bins, a day differs by at most {d[0]:.2f} mm, at {d[1]} mm of rain')

# For web/test-stages.mjs, which asks the same in WebAssembly: 1 and the numbers, or 0 if refused.
def parts(line):
    kind, *xs = line.split('|'); ints = lambda x: [int(v) for v in x.split()]
    if kind == 'unit': return [kind, ints(xs[0]), [int(x) for x in xs[1:]]]
    if kind == 'watershed': return [kind, *map(ints, xs)]
    return [kind, xs[0] == 'true', *map(int, xs[1:])]
out = pathlib.Path(__file__).parent.parent/'build/cases'; out.mkdir(parents=True, exist_ok=True)
(out/'runoff.json').write_text(json.dumps([[parts(q) for q, _ in seen], [[0] if a[0] else [1]+a[1:] for _, a in seen]]))
