"""Runs the program and the rule written once more in exact Python on made-up watersheds, with gaps, ties,
short lists and all arguments. A test, not a proof. Both were written by the same author. Needs `build.sh` first.

    compare.py [WATERSHEDS] [SEED]"""
import pathlib, random, subprocess, sys
from fractions import Fraction as F
from math import floor
M = -10**12
run = pathlib.Path(__file__).resolve().parent.parent/'build/indicators/run'
R = lambda q: floor(F(q) + F(1, 2))
here = lambda x: [v for v in x if v != M]
DAYS = [0, 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

def mean(x, least): x = here(x); return R(F(sum(x), len(x))) if x and len(x) >= least else M
def trend(x, crit):
    x = here(x); c = len(x)
    if c < 5: return M
    s = sum((b > a) - (b < a) for j, b in enumerate(x) for a in x[:j]); f = lambda t: t*(t-1)*(2*t+5)
    v = f(c) - sum(f(x.count(u)) for u in set(x))
    return 0 if s == 0 or 18*(abs(s)-1)**2*10**8 <= crit*v else 1 if s > 0 else -1
def slope(x):
    p = [(i, v) for i, v in enumerate(x) if v != M]
    q = sorted(F(b-a, j-i) for n, (j, b) in enumerate(p) for i, a in p[:n]); m = len(q)
    return M if m == 0 else R(100*q[m//2]) if m % 2 else R(50*(q[m//2-1]+q[m//2]))
def onset(v): return v == M or (0 <= v and 3 <= v//100 <= 12 and 1 <= v % 100 <= DAYS[v//100])

def rule(w):
    n, k = w['n'], w['k']; least = w['least']; fits = lambda x, a, b: all(v == M or a <= v <= b for v in x)
    limits = dict(n=(1, 100), k=(0, 260), least=(1, 100), drop=(0, 99), crit=(0, 10**9), level=(0, 1), weeks=(1, 53), sure=(0, 1), peak=(0, 1), by=(0, 1), dates=(1, 27))
    if any(not a <= w[x] <= b for x, (a, b) in limits.items()): return 'refused'
    lists = dict(rain=(0, 10**8), kharif=(0, 10**8), runoff=(0, 10**8), storage=(-10**8, 10**8), intensity=(0, 30000), one=(0, 10**14), two=(0, 10**14), three=(0, 10**14), spell=(0, 53))
    if any(len(w[x]) != n or not fits(w[x], a, b) for x, (a, b) in lists.items()) or not fits([w['farmland']], 0, 10**14): return 'refused'
    if len(w['labels']) != n or any(len(l) > 53 for l in w['labels']) or len(w['onset']) != n or not all(map(onset, w['onset'])): return 'refused'
    s, x = w['season'], w['ndvi']
    if len(x) != k or len(s) != k or not fits(x, -10**6, 10**6) or not all(1 <= y <= n for y in s) or s != sorted(s): return 'refused'
    r = {a+'_mean': mean(w[a], least) for a in ('rain', 'runoff', 'storage', 'intensity')}
    r['rain_trend'] = trend(w['rain'], w['crit']); part = w['intensity'][:max(0, n - w['drop'])]
    r['intensity_trend'], r['intensity_slope'] = trend(part, w['crit']), slope(part)
    total = [M if M in w['storage'][:i+1] else sum(w['storage'][:i+1]) for i in range(n)]
    r['ground_trend'] = trend(total if w['level'] else w['storage'], w['crit'])
    both = [(a, b) for a, b in zip(w['kharif'], w['rain']) if a != M and b != M]; whole = sum(b for a, b in both)
    r['kharif_share'] = M if len(both) < least or whole == 0 else R(F(10**4*sum(a for a, b in both), whole))
    for a in ('one', 'two', 'three'):
        y = here(w[a]); r[a+'_share'] = M if len(y) < least or w['farmland'] in (M, 0) else R(F(10**6*sum(y), len(y)*w['farmland']))
    known = [(l.count(2), l.count(3)) for l in w['labels'] if l and all(0 <= c <= 3 for c in l)]
    d = sum(m + s >= w['weeks'] for m, s in known); u = n - len(known); few = len(known) < least
    r['drought_category'] = M if few or (w['sure'] and min(2, d) != min(2, d+u)) else min(2, d)
    r['drought_weeks'] = M if few else max(m+s for m, s in known) if w['peak'] else max(m for m, s in known) + max(s for m, s in known)
    y = here(w['spell']); r['spell_mean'], r['spell_max'] = (M, M) if len(y) < least else (R(F(10**4*sum(y), len(y))), max(y))
    y = here(w['onset']); day = lambda v: sum(DAYS[:v//100]) + v % 100
    r['onset_range'], r['onset_first'], r['onset_last'] = (M,)*3 if len(y) < least else (day(max(y, key=day)) - day(min(y, key=day)), min(y, key=day), max(y, key=day))
    r['ndvi_mean'] = mean(x, 1)
    z = [mean([v for v, t in zip(x, s) if t == y+1], w['dates']) for y in range(n)] if w['by'] else x
    r['ndvi_trend'], r['ndvi_slope'] = trend(z, w['crit']), slope(z)
    return r

def made(g):
    n = g.choice([1, 2, 3, 5, 6, 8, 9, 12, 30]); k = g.choice([0, 1, 2, 7, 20, 60, 209 if g.random() < .1 else 40]); gap = g.choice([0, 0, .1, .4, 1])
    def l(a, b, m=n):
        wide = g.random(); a, b = (a, b) if wide < .5 else (max(a, -3), min(b, max(a, -3)+4)) if wide < .8 else (g.choice([a, b]),)*2
        return [M if g.random() < gap else g.randint(a, b) for _ in range(m)]
    months = [100*m+d for m in range(3, 13) for d in range(1, DAYS[m]+1)]; small = g.choice([0, 1])
    w = dict(n=n, k=k, least=g.choice([1, 1, 2, 4, 100]), drop=g.choice([0, 0, 1, 3, 99]), crit=g.choice([384145882, 384145882, 270554345, 0, 10**9]), level=g.randint(0, 1), weeks=g.choice([1, 3, 5, 6, 53]),
             sure=g.randint(0, 1), peak=g.randint(0, 1), by=g.randint(0, 1), dates=g.choice([1, 2, 5, 20]), farmland=g.choice([M, 0, 1, 7, 10**6, 10**14, g.randint(1, 10**14)]),
             rain=l(0, 10**8), kharif=l(0, 10**8), runoff=l(0, 10**8), storage=l(-10**8, 10**8), intensity=l(0, 30000), one=l(0, 10**14), two=l(0, 10**14), three=l(0, 10**14),
             labels=[[g.choice([0, 1, 2, 3]) if g.random() > gap/20 else g.choice([-1, 4, M]) for _ in range(g.choice([0, 1, 8, 20, 53]))] for _ in range(n)],
             spell=l(0, 53), onset=[M if g.random() < gap else g.choice(months) for _ in range(n)], ndvi=l(-10**6, 10**6, k), season=sorted(g.randint(1, n) for _ in range(k)))
    if g.random() < .15:  # one fault, or a value at a limit
        x = g.choice(list(w)); v = g.choice([-1, 0, 1, 101, 261, M, M-1, 10**9+1, 10**14+1, 54, 332, 1232])
        if not isinstance(w[x], list): w[x] = v
        elif x == 'labels': w[x] = w[x][1:] if small else w[x][:-1] + [[0]*54]
        elif w[x] and small: w[x][g.randrange(len(w[x]))] = v
        else: w[x] = w[x] + [v]
    return w

def words(w):
    line = lambda l: ' '.join(map(str, [len(l), *l]))
    head = [w[x] for x in ('n', 'k', 'least', 'drop', 'crit', 'level', 'weeks', 'sure', 'peak', 'by', 'dates', 'farmland')]
    return '\n'.join([' '.join(map(str, head)), *(line(w[x]) for x in ('rain', 'kharif', 'runoff', 'storage', 'intensity', 'one', 'two', 'three')),
                      str(len(w['labels'])), *map(line, w['labels']), *(line(w[x]) for x in ('spell', 'onset', 'ndvi', 'season'))])

def answers(text):
    out = subprocess.run([run], input=text, capture_output=True, text=True, check=True).stdout; r = []
    for l in out.splitlines():
        a, *b = l.split()
        if a == 'watershed': r.append({})
        elif a == 'refused': r[-1] = 'refused'
        else: r[-1][a] = int(b[0])
    return r

if __name__ == '__main__':
    count, seed = (int(a) for a in (sys.argv[1:] + ['3000', '1'][len(sys.argv)-1:])); g = random.Random(seed)
    ws = [made(g) for _ in range(count)]; want = [rule(w) for w in ws]; got = answers('\n'.join(map(words, ws)))
    bad = [i for i in range(count) if want[i] != got[i]]
    for i in bad[:5]: print(i+1, {x: (want[i][x], got[i].get(x)) for x in want[i] if want[i][x] != got[i].get(x)} if isinstance(want[i], dict) and isinstance(got[i], dict) else (want[i], got[i]))
    shown = {x: len({w[x] for w in want if w != 'refused'}) for x in want[0]} if want[0] != 'refused' else {}
    print(f'{count} watersheds, {want.count("refused")} refused, {len(bad)} differ' + (f', distinct answers {min(shown.values())} or more for each result' if shown else ''))
    sys.exit(bool(bad) or len(got) != count)
