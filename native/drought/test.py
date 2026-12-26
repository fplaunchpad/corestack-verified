"""The drought program against exact arithmetic in Python, with inputs on every limit."""
import pathlib, random, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent))
from stage_test import answers, report
rnd = random.Random(1)

from fractions import Fraction as F
CALL = '''  let o = int () in let r = ints () in let m = ints () in let s = ints () in let v = ints () in
  let a = ints () in let w = int () in let u = int () in let x = Drought_entry.run o r m s v a w u in
  if not x.accepted then line [0] else line (1 :: x.dry_spell :: x.labels @ x.windows)'''
NO_SPI = -10**6
def want(o, r, m, s, v, a, w, u):
    n = len(r); k = n-3
    if not 4 <= n <= 60 or len(m) != n or {len(s), len(v), len(a)} != {k} or not -1 <= o < n: return [0]
    if any(not -1 <= x <= 10**9 for x in r+m) or any(x != NO_SPI and abs(x) > 10**5 for x in s): return [0]
    if any(not -1 <= x <= 10**4 for x in v) or any(not -1 <= x <= 10**5 for x in a) or any(not -1 <= x <= 10**17 for x in (w, u)): return [0]
    num = lambda x, scale=1: None if x == -1 else F(x, scale)
    dry = [None not in (num(r[i]), num(m[i])) and num(r[i]) < num(m[i])/2 for i in range(n)]
    level = lambda x, severe, moderate: 0 if x is None else 2 if severe(x) else 1 if moderate(x) else 0
    share = F(w, u)*100 if w >= 0 and u > 0 else None
    sown = level(share, lambda x: x <= 75, lambda x: x < 85); classes = []
    for i in range(k):
        rain, normal = r[i:i+4], m[i:i+4]; dev = None
        if -1 not in rain+normal and sum(normal): dev = F(sum(rain)-sum(normal), sum(normal))*100
        t = all(dry[i:i+4]) or (dev is not None and dev <= -60) or (s[i] != NO_SPI and F(s[i], 1000) < F(-3, 2))
        ls = [level(num(v[i], 100), lambda x: x < 40, lambda x: x < 60), level(num(a[i], 100), lambda x: x <= 50, lambda x: x <= 75), sown]
        severe, affected = ls.count(2), 3-ls.count(0)
        classes.append(0 if o < 0 or i < o or not t else 3 if severe >= 2 and affected == 3 else 2 if affected >= 2 else 1)
    labels = [max([c for i, c in enumerate(classes) if i <= j <= i+3]) for j in range(n)]
    runs = ''.join('d' if o >= 0 and i >= o and dry[i] else '-' for i in range(n)).split('-'); longest = max(map(len, runs))
    return [1, longest if longest >= 4 else 0, *labels, *classes]
def pick(n, edges, lo, hi, gap, gaps): return [gap if rnd.random() < gaps else rnd.choice(edges) if rnd.random() < .5 else rnd.randint(lo, hi) for _ in range(n)]
cases = []
for _ in range(20000):
    n = rnd.choice([4, 5, 25, 25, 25, 60]); gaps = rnd.choice([0, 0, .03, .2]); scale = rnd.choice([1, 1, 1000, 10**7])
    m = [-1 if rnd.random() < gaps else 10*rnd.randint(0, 10)*scale for _ in range(n)]; wet = rnd.choice([1, 2, 4])
    r = [-1 if rnd.random() < gaps else min(10**9, max(0, x)*rnd.choice([0, 1, 2, 4, 5, 10])//(10*rnd.choice([1, wet]))+rnd.choice([0, 0, 1])) for x in m]
    u = rnd.choice([-1, 0, 100, 7, 10**17, rnd.randint(1, 10**14)]); w = min(10**17, max(0, u)*rnd.choice([75, 85, 80, 100, 10])//100+rnd.choice([0, 0, 1])) if rnd.random() > gaps else -1
    c = [rnd.choice([-1, 0, 0, 1, rnd.randrange(n)]), r, m, pick(n-3, [-1500, -1501, 0], -3000, 3000, NO_SPI, gaps), pick(n-3, [3999, 4000, 5999, 6000], 0, 10**4, -1, gaps), pick(n-3, [5000, 5001, 7500, 7501], 0, 12000, -1, gaps), w, u]
    if rnd.random() < .06:
        k = rnd.randrange(8)
        if isinstance(c[k], list): c[k].append(0) if rnd.random() < .5 else c[k].__setitem__(rnd.randrange(len(c[k])), rnd.choice([-2, 10**9+1, -10**6-1, 2**62-1]))
        else: c[k] = rnd.choice([-2, 60, 10**17+1, -2**62])
    cases.append(c)
want_ = [want(*c) for c in cases]
print('labels 0 to 3:', [sum(l[2:2+len(c[1])].count(k) for l, c in zip(want_, cases) if l != [0]) for k in range(4)], ' dry spells:', sum(l != [0] and l[1] > 0 for l in want_))
report('drought', cases, answers('drought', CALL, cases), want_)
