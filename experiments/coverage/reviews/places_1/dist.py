"""Section 8 against the haversine distance of the rule with 60 digits: poles, 180 degrees, antipodes, 0, halves."""
from ask import *
import random, tempfile, collections, sys
from decimal import Decimal as D, getcontext
getcontext().prec = 70; r = random.Random(3); R = D('6371008.8')
def atan(x):   # halved until small
    k = 0
    while abs(x) > D('0.01'): x = x / (1 + (1 + x * x).sqrt()); k += 1
    s = t = x; n = 1
    while abs(t) > D(10)**-72: t = -t * x * x; n += 2; s += t / n
    return s * 2**k
PI = 4 * atan(D(1))
def sin(x):
    s = t = x; n = 1
    while abs(t) > D(10)**-72: t = -t * x * x / ((n + 1) * (n + 2)); n += 2; s += t
    return s
def cos(x): return sin(PI / 2 - x)
def d(p, q):
    a, b, c, e = [D(v) / DEG * PI / 180 for v in (*p, *q)]; h = sin((e - b) / 2)**2 + cos(b) * cos(e) * sin((c - a) / 2)**2
    return R * PI if h >= 1 else 2 * R * atan((h / (1 - h)).sqrt())
def whole(x): return int((x + D('0.5')).to_integral_value('ROUND_FLOOR'))
P = [(0, 0), (180, 0), (-180, 0), (180, 60), (-180, 60), (0, 60), (0, -60), (180, -60), (90, 45), (-90, -45), (77, 60)]
pairs = [((a*DEG, b*DEG), (c*DEG, e*DEG)) for a, b in P for c, e in P]
for _ in range(1500):
    p = (r.randint(-180*DEG, 180*DEG), r.randint(-60*DEG, 60*DEG)); k = r.choice((1, 10**3, 10**10, 10**13, DEG))
    clip = lambda v, m: max(-m, min(m, v))
    pairs += [(p, (clip(p[0] + r.randint(-k, k), 180*DEG), clip(p[1] + r.randint(-k, k), 60*DEG))), (p, (p[0] - 180*DEG if p[0] > 0 else p[0] + 180*DEG, clip(-p[1] + r.randint(-k, k), 60*DEG)))]
s = collections.Counter(); worst = 1
with tempfile.TemporaryDirectory() as t:
    for p, q in pairs:
        a = ask(sys.argv[1], question(8, 1, one=[(None, [], p)], two=[(1, [], q)]), t).split(); x = d(p, q); f = abs(x - int(x) - D('0.5')); s[a[0], a[1] if len(a) > 1 else ''] += 1
        if len(a) > 3 and a[1] == '1' and int(a[3]) != whole(x): print('WRONG', p, q, a, x)
        if len(a) > 1 and a[1] == '4': print('state 4', p, q, f'{f:.3e}')
print(s)
