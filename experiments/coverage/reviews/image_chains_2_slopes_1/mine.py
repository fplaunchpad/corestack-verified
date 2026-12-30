"""Reviewer's own program for section 4 of rule_10, written from the words (rule_10 s.4, rule_4 s.4/6/8b, rule_1 s.1-3,6) before opening model.py.
Cosine: mpmath-free; Decimal with 130 digits, own pi (Gauss-Legendre) and cos by halving + doubling formula."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import lru_cache
import datetime, sys
getcontext().prec = 130
def _pi():
    a, b, t, p = D(1), 1/D(2).sqrt(), D(1)/4, D(1)
    for _ in range(9):
        n = (a+b)/2; b = (a*b).sqrt(); t -= p*(a-n)**2; a = n; p *= 2
    return (a+b)**2/(4*t)
PI = _pi()
@lru_cache(None)
def cos2(lat):
    """cos^2 of lat billionths of a degree, error far below 1e-100"""
    a = PI*D(lat)/D(180*10**9)/D(2)**20
    # versine doubling: v = 1-cos a; v(2a) = 2v(2-v)
    v, term, k = D(0), D(1), 0
    while abs(term) > D(10)**-128 or k < 4:
        term = -term*a*a/((2*k+1)*(2*k+2)); v -= term; k += 1
        if term == 0: break
    for _ in range(20): v = 2*v*(2-v)
    return (1-v)**2
EXACT = {0: F(1), 30*10**9: F(3,4), 45*10**9: F(1,2), 60*10**9: F(1,4)}
def steep(own, w, e, s, n, lat, per, deg, top, under):
    if None in (own, w, e, s, n): return None
    x, y = e-w, n-s; S = F(2*deg, 1000*per); K = F(top, under)*S*S - y*y
    if abs(lat) in EXACT: return int(EXACT[abs(lat)]*K <= x*x)
    if K <= 0: return 1
    if x == 0: return 0
    r = F(x*x)/K; q = D(r.numerator)/D(r.denominator); c = cos2(abs(lat))
    assert abs(q-c) > D(10)**-38, 'reason 5 possible'
    return int(c <= q)
def refuse_place(q):
    own, w, e, s, n, lat, per, deg, top, under = q
    if any(h is not None and not -1000 <= h <= 10000 for h in q[:5]): return 31
    if not -60*10**9 <= lat <= 60*10**9: return 32
    if not 1 <= per <= 10**6 or not 1 <= deg <= 112_000_000: return 33
    if not 1 <= top <= 10**9 or not 1 <= under <= 10**9: return 34
def index(p, q):
    if p is None or q is None or p < 0 or q < 0: return None
    if p+q == 0: return 0
    v = F(10**6*(p-q), p+q)+F(1,2); return v.numerator//v.denominator
def label(q, start, year, zone, cloud, scenes):
    r = refuse_place(q)
    if r: return [r]
    if start is not None and not 0 <= start <= 255: return [27]
    if not 1970 <= year <= 2199: return [30]
    if not -720 <= zone <= 840: return [12]
    if len(scenes) > 10000: return [13]
    if any(not 0 <= i[0] <= 10**13 for i in scenes): return [14]
    out = lambda v, a, b: v is not None and not a <= v <= b
    if not 0 <= cloud <= 10**8: return [15]
    for t, sh, qa, b3, b4, b8 in scenes:
        if out(sh, 0, 10**8) or out(qa, 0, 65535) or any(out(b, -10**9, 10**9) for b in (b3, b4, b8)): return [15]
    ep = datetime.date(1970,1,1)
    a, b = ((d-ep).days*86400000 - zone*60000 for d in (datetime.date(year,7,1), datetime.date(year+1,6,30)))
    green = wet = None
    for t, sh, qa, b3, b4, b8 in scenes:
        if not a <= t < b or sh is None or sh >= cloud or qa is None or (qa//1024) % 4: continue
        g, u = index(b8, b4), index(b3, b8)
        if g is not None: green = g if green is None else max(green, g)
        if u is not None: wet = u if wet is None else max(wet, u)
    st = steep(*q); lab = start; last = 0; tail = []
    for k, (frm, fig, test, lim, to) in enumerate(((5, st, 'eq', 1, 6), (5, green, 'lt', 150000, 7), (6, green, 'lt', 300000, 7)), 1):
        if lab is None: tail += [5, None]
        elif lab != frm: tail += [0, None]
        elif fig is None: tail += [3, None]
        elif (fig == lim if test == 'eq' else fig < lim): lab, last = to, k; tail += [2, fig-lim]
        else: tail += [1, fig-lim]
    return [0, st, 0, wet, green, lab, last]+tail
def answer(line):
    v = [None if x == 'M' else int(x) for x in line.split()]
    if v[0] == 1: r = refuse_place(v[1:]); return [r] if r else [0, steep(*v[1:]), 0]
    n = v[15]; im = v[16:]; assert len(im) == 6*n
    return label(v[1:11], *v[11:15], [im[6*i:6*i+6] for i in range(n)])
def text(a): return ' '.join('M' if x is None else str(x) for x in a)
