"""Independent oracle for section 4 of rule_10: fractions, cosine by halving a Taylor sum in Fractions at 50+ digits. oracle.py PROG COUNT SEED"""
import sys, random, subprocess, datetime, pathlib, collections, math
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec = 90
def mkpi():
    # Gauss-Legendre
    a, b, t, p = D(1), 1/D(2).sqrt(), D('0.25'), D(1)
    for _ in range(8): an = (a+b)/2; b = (a*b).sqrt(); t -= p*(a-an)**2; a = an; p *= 2
    return (a+b)**2/(4*t)
PI = mkpi(); cache = {}
def cos2(lat):
    if lat not in cache:
        x = D(lat.numerator)/D(lat.denominator)*PI/180/16; term = s = D(1); k = 0
        while abs(term) > D(10)**-88: k += 2; term = -term*x*x/(k*(k-1)); s += term
        for _ in range(4): s = 2*s*s-1
        cache[lat] = s*s
    return cache[lat]
def d(f): return D(f.numerator)/D(f.denominator)
near = [D(1)]
def steep(own, w, e, s, n, per, edge, row, deg, top, und):
    if None in (own, w, e, s, n): return None, 1
    lat = F(edge) - F(2*row+1, 2*per); span = F(2*deg, 1000*per); X = F(e-w)**2; Y = F(n-s)**2; T = F(top, und)*span**2
    if X == 0: return int(Y >= T), 0
    if T <= Y: return 1, 0
    q = d(X/(T-Y)); c = cos2(lat); g = abs(q-c); assert g > D(10)**-30; near[0] = min(near[0], g)
    return int(c <= q), 0
def bad(v, a, b): return v is not None and (v < a or v > b)
def fault(h, per, edge, row, deg, top, und):
    if any(bad(v, -1000, 10000) for v in h): return 31
    if bad(per, 1, 10**6) or bad(deg, 1, 112*10**6): return 33
    if bad(edge, -59, 60) or bad(row, 0, (edge+60)*per-1): return 32
    if bad(top, 1, 10**9) or bad(und, 1, 10**9): return 34
def rnd(num, den): return (2*num+den)//(2*den)
def nd(p, q):
    if p is None or q is None or p < 0 or q < 0: return None
    return 0 if p+q == 0 else rnd((p-q)*10**6, p+q)
def ans(q):
    h, g = q[1:6], q[6:12]; f = fault(h, *g)
    if q[0] == 1: return [f] if f else [0, *steep(*h, *g)]
    start, y, zone, cloud, n = q[12:17]; sc = [q[17+6*i:23+6*i] for i in range(n)]
    if f: return [f]
    if bad(start, 0, 255): return [27]
    if bad(y, 1970, 2199): return [30]
    if bad(zone, -720, 840): return [12]
    if n > 10000: return [13]
    if any(bad(s[0], 0, 10**13) for s in sc): return [14]
    if bad(cloud, 0, 10**8) or any(bad(s[1], 0, 10**8) or bad(s[2], 0, 65535) or any(bad(b, -10**9, 10**9) for b in s[3:]) for s in sc): return [15]
    e = datetime.datetime(1970, 1, 1); ms = lambda *a: int((datetime.datetime(*a)-e)/datetime.timedelta(milliseconds=1)); a, b = ms(y, 7, 1), ms(y+1, 6, 30)
    wet = []; gr = []
    for t, sh, qa, b3, b4, b8 in sc:
        if not a <= t+zone*60000 < b or sh is None or sh >= cloud or qa is None or qa & 1024 or qa & 2048: continue
        wet.append(nd(b3, b8)); gr.append(nd(b8, b4))
    mx = lambda l: max([v for v in l if v is not None], default=None); wet, gr = mx(wet), mx(gr); st, why = steep(*h, *g)
    lab, last, out = start, 0, []
    for i, (fr, v, test, lim, to) in enumerate([(5, st, lambda v: v == 1, 1, 6), (5, gr, lambda v: v < 150000, 150000, 7), (6, gr, lambda v: v < 300000, 300000, 7)], 1):
        if lab is None: out += [5, None]
        elif lab != fr: out += [0, None]
        elif v is None: out += [3, None]
        else:
            k = test(v); out += [2 if k else 1, v-lim]
            if k: lab, last = to, i
    return [0, st, why, wet, gr, lab, 0, last, *out]
def make(r):
    kind = r.choice([1, 1, 2, 2, 2]); per = r.choice([1200, 1200, 1, 2, 3, 7, 3600, 10**6, r.randint(1, 10**6)]); edge = r.choice([60, 60, -59, 0, 1, 30, 45, r.randint(-59, 60)]); m = (edge+60)*per
    row = r.choice([0, m-1, r.randrange(m), r.randrange(m), max(0, min(m-1, (edge-r.choice([0, 30, -30, 45, -45]))*per-r.randint(0, 1)))])
    deg = r.choice([111195052, 111195052, 1, 112000000, 2500, r.randint(1, 112*10**6)]); top, und = r.choice([(1, 3), (1, 3), (1, 1), (132474, 10**6), (10**9, 1), (1, 10**9), (r.randint(1, 10**9), r.randint(1, 10**9))])
    if r.random() < .15: per, deg, top, und = r.choice([(1, 2500, 1, 1), (1, 2500, 4, 25), (1, 5000, 9, 100), (2, 10**7, 1, 10**8 // 10**4)]) ; m = (edge+60)*per; row = r.randrange(m)
    T = d(F(top, und)*F(2*deg, 1000*per)**2); most = int(min(D(11000), T.sqrt())); how = r.random(); c = cos2(F(edge)-F(2*row+1, 2*per))
    if how < .1: x, y = 0, 0
    elif how < .3: x, y = 0, r.choice([-1, 1])*min(11000, most+r.randint(-1, 1))
    elif how < .8: y = r.randint(-most, most); x = int(((T-y*y)*c).sqrt()) if T > y*y else 0; x = r.choice([1, -1])*min(11000, x+r.randint(0, 1))
    else: x, y = r.randint(-11000, 11000), r.randint(-11000, 11000)
    w = r.randint(max(-1000, -1000-x), min(10000, 10000-x)); s = r.randint(max(-1000, -1000-y), min(10000, 10000-y)); h = [r.choice([0, -1000, 10000, w]), w, w+x, s, s+y]
    if r.random() < .12: h[r.randrange(5)] = None
    if how < .5 and r.random() < .3 and x:   # nearest limit of nine digits to the slope itself
        sp = d(F(2*deg, 1000*per)); t = (D(x)**2/c+D(y)**2)/sp**2
        if D(10)**-8 < t < D(10)**8:
            f = F(int(t*10**40), 10**40).limit_denominator(10**9 if t < 1 else int(10**9/t)); 
            if 0 < f.numerator <= 10**9: top, und = f.numerator, f.denominator
    q = [kind, *h, per, edge, row, deg, top, und]
    if kind == 2:
        y = r.choice([1970, 2199, 2022, 2016, 2019, r.randint(1970, 2199)]); zone = r.choice([0, 330, -720, 840, r.randint(-720, 840)]); cloud = r.choice([10**7, 10**7, 0, 1, 10**8, r.randint(0, 10**8)]); n = r.choice([0, 1, 1, 2, 3, 8]); sc = []
        a = int((datetime.datetime(y, 7, 1)-datetime.datetime(1970, 1, 1)).total_seconds())*1000-zone*60000; b = int((datetime.datetime(y+1, 6, 30)-datetime.datetime(1970, 1, 1)).total_seconds())*1000-zone*60000
        for _ in range(n):
            t = min(10**13, max(0, r.choice([a-1, a, b-1, b, r.randint(a, b), r.randint(a, b), r.randint(a, b), r.randint(a, b)])))
            if r.random() < .6:   # near a limit
                tot = r.choice([2000, 20000, 200, 4000, 2*10**6, 2*10**9//3, r.randint(1, 9000)]); lim = r.choice([150000, 300000]); df = tot*lim//10**6+r.choice([-1, 0, 0, 1]); b8 = (tot+df)//2; b4 = tot-b8
            else: b8, b4 = r.choice([0, -1, 1, 10**9, r.randint(-5, 9000)]), r.choice([0, -1, 1, 10**9, r.randint(-5, 9000)])
            b3 = r.choice([0, -1, 10**9, r.randint(0, 9000)]); v = [t, r.choice([0, max(0, cloud-1), cloud, r.randint(0, 10**8), max(0, cloud-1)]), r.choice([0, 0, 0, 1023, 1024, 2048, 3072, 4096, 65535]), b3, b4, b8]
            if r.random() < .1: v[r.randint(1, 5)] = None
            sc.append(v)
        q += [r.choice([5, 5, 5, 6, 6, 7, None, r.randint(0, 255)]), y, zone, cloud, n, *sum(sc, [])]
    if r.random() < .08:  # a fault or the end of a range
        i, (lo, hi) = r.choice([(k, (-1000, 10000)) for k in range(1, 6)]+[(6, (1, 10**6)), (7, (-59, 60)), (8, (0, m-1)), (9, (1, 112*10**6)), (10, (1, 10**9)), (11, (1, 10**9))]+([(12, (0, 255)), (13, (1970, 2199)), (14, (-720, 840)), (15, (0, 10**8))]+([(17, (0, 10**13)), (18, (0, 10**8)), (19, (0, 65535)), (20, (-10**9, 10**9)), (21, (-10**9, 10**9)), (22, (-10**9, 10**9))] if q[16] else []) if kind == 2 else [])); q[i] = r.choice([lo-1, hi+1])
    return q
if __name__ == '__main__':
    prog, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); qs = []; n = 0
    while len(qs) < count: qs.append(make(r))
    # every label with each kind of slope and green, and the special latitudes; every start 0..255
    for start in [*range(256), None]:
        for st in (106, 107, None):
            for g in ((1150, 850), (1149, 850), (1300, 700), (1299, 700), (None, 1)): qs.append([2, 0, 0, st, 0, 0, 1200, 60, 72000, 111195052, 1, 3, start, 2022, 0, 10**7, 1, 1662000000000, 0, 0, 5, g[1], g[0]])
    txt = lambda q: ' '.join('M' if v is None else str(v) for v in q); f = pathlib.Path(prog).parent/f'q{seed}'; f.write_text('\n'.join(map(txt, qs))+'\n'); subprocess.run([prog, f, str(f)+'.out'], check=True, stdout=subprocess.DEVNULL)
    got = pathlib.Path(str(f)+'.out').read_text().splitlines(); assert len(got) == len(qs); wrong = [(txt(q), txt(ans(q)), g) for q, g in zip(qs, got) if txt(ans(q)) != g]; c = collections.Counter(g.split()[0]+(':'+g.split()[1]+':'+g.split()[2] if g[:2] == '0 ' else '') for g in got)
    print(len(qs), 'questions', len(wrong), 'differ', dict(c), 'closest', f'{near[0]:.2e}'); [print(*w, sep=' | ') for w in wrong[:8]]
