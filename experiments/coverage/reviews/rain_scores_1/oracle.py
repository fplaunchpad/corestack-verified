"""The rule of rule_7 section 2 (gamma) and rule_10 section 5, from its words, with 50 digits. Gamma: a series below, a continued fraction above; ln Gamma by Stirling.
The score is found by inverting N (Newton), then rounded; no search over edges."""
from decimal import Decimal as D, getcontext, ROUND_FLOOR
from fractions import Fraction as F
getcontext().prec = 50
PI = D('3.14159265358979323846264338327950288419716939937510582097494')
B = [F(1,6),F(-1,30),F(1,42),F(-1,30),F(5,66),F(-691,2730),F(7,6),F(-3617,510),F(43867,798),F(-174611,330),F(854513,138),F(-236364091,2730)]
def d(f): return D(f.numerator) / D(f.denominator)
def lngamma(a):
    s = D(1)
    while a < 60: s *= a; a += 1
    r = (a - D('0.5')) * a.ln() - a + (2 * PI).ln() / 2
    for i, b in enumerate(B): n = 2 * (i + 1); r += d(b) / (n * (n - 1) * a ** (n - 1))
    return r - s.ln()
EPS = D(10) ** -45
def P(a, x):
    front = (a * x.ln() - x - lngamma(a + 1)).exp()
    if x < a + 1:
        t = s = D(1); n = 0
        while t > s * EPS: n += 1; t = t * x / (a + n); s += t
        return front * s
    # Lentz for Q = x^a e^-x / Gamma(a) * 1/(x+1-a- 1(1-a)/(x+3-a- ...
    b = x + 1 - a; tiny = D(10) ** -80; c = 1 / tiny; h = dd = 1 / b; i = 0
    while True:
        i += 1; an = -i * (i - a); b += 2; dd = an * dd + b; dd = dd if dd else tiny; c = b + an / c; c = c if c else tiny; dd = 1 / dd; m = dd * c; h *= m
        if abs(m - 1) < EPS: break
    return 1 - front * a * h
ROOT = (2 * PI).sqrt()
def phi(z): return (-z * z / 2).exp() / ROOT
def N(z):
    if abs(z) > 12: return D(0) if z < 0 else D(1)
    s = t = z; n = 0
    while abs(t) > EPS and z: n += 1; t = -t * z * z / (2 * n); s += t / (2 * n + 1)
    return D('0.5') + s / ROOT
def inverse(h):
    from statistics import NormalDist
    z = D(NormalDist().inv_cdf(float(h)))
    for _ in range(4): z -= (N(z) - h) / phi(z)
    return z
def nearest(v): return int((v + D('0.5')).to_integral_value(rounding=ROUND_FLOOR))
LOW, HIGH = D('0.000001'), D('0.999999')
def height(x, past):
    """H, the shape (None without rain)"""
    n = len(past); wet = [p for p in past if p > 0]; w = len(wet); q = D(n - w) / n; al = None; G = D(0)
    if x > 0:
        m = D(sum(wet)) / w; logs = {}
        g = m.ln() - sum(D(p).ln() for p in wet) / w; al = (1 + (1 + 4 * g / 3).sqrt()) / (4 * g)
        if al > 10002: return None, al
        G = P(al, al * D(x) / m)
    return min(max(q + (1 - q) * G, LOW), HIGH), al
def score(x, past, least, a, b):
    """(k or None, reason, there, wet, may5: whether reason 5 is allowed, shape, distance of N at the nearest edge to H)"""
    there = [p for p in past if p is not None]; w = sum(p > 0 for p in there); tail = (len(there), w)
    if x is None: return (None, 1, *tail, False, None, None)
    if len(there) < len(past): return (None, 2, *tail, False, None, None)
    if w < least: return (None, 3, *tail, False, None, None)
    if len({p for p in there if p > 0}) == 1: return (None, 4, *tail, False, None, None)
    h, al = height(x, past)
    if h is None: return (None, 5, *tail, True, al, None)
    z = inverse(h); k = nearest(z * a / b)
    near = min(abs(N(D((2 * j - 1) * b) / (2 * a)) - h) for j in (k, k + 1))
    return (k, 0, *tail, near <= D(10) ** -12 or (al is not None and not 1 <= al <= 10000), al, near)
def total(win, cells, days, only=None):
    t = 0; by = dict(days)
    for q in range(win[0], win[1]):
        if q not in by: return None
        for c, w in enumerate(cells):
            if only is not None and c != only: continue
            v = by[q][c]
            if v is None: return None
            t += v * (w if only is None else 1)
    return t
def refusal(q):
    if not (1 <= len(q['cells']) <= 1000 and len(q['days']) <= 84005 and 1 <= len(q['past']) <= 200): return 11
    if any(not (0 <= s <= 84005 and 0 <= e <= 84005 and 1 <= e - s <= 366) for s, e in [q['now'], *q['past']]): return 12
    ds = [t for t, _ in q['days']]
    if any(not 0 <= t <= 84004 for t in ds) or any(b <= a for a, b in zip(ds, ds[1:])): return 13
    if any(v is not None and not 0 <= v <= 10**7 for _, r in q['days'] for v in r): return 14
    if any(not 1 <= w <= 10**9 for w in q['cells']): return 17
    if not 2 <= q['least'] <= 200: return 18
    a, b = q['a'], q['b']
    if not (1 <= a <= 10**9 and 1 <= b <= 10**9 and a <= 1000 * b) or (q['kind'] == 5 and not 1 <= q['fine'] <= 1000): return 19
    return 0
def line(q):
    head = [4, q['least'], q.get('spread', 0), q.get('flat', 0), q['a'], q['b']] if q['kind'] == 4 else [5, q['least'], q['short'], q['fine'], q['a'], q['b']]
    out = head + [*q['now'], len(q['past'])] + [v for w in q['past'] for v in w] + [len(q['cells']), *q['cells'], len(q['days'])]
    for t, r in q['days']: out += [t, *r]
    return ' '.join('M' if v is None else str(v) for v in out)
def check(q, got):
    """'' or what is wrong; and notes [(what, shape, near)]"""
    why = refusal(q)
    if why: return ('' if got == [why] else f'refusal {why}'), []
    if q['kind'] == 4:
        s = score(total(q['now'], q['cells'], q['days']), [total(w, q['cells'], q['days']) for w in q['past']], q['least'], q['a'], q['b'])
        if got[:1] != [0] or len(got) != 5 or got[3:] != list(s[2:4]): return f'form {s}', []
        if got[2] == 5: return ('' if s[4] and got[1] is None else f'open and not allowed {s}'), [(5, s[5], s[6])]
        return ('' if got[1:3] == list(s[:2]) else f'other {s}'), [(got[2], s[5], s[6])]
    notes = []; rest = got[4:]; K = S = 0; opened = lack = False
    if len(rest) != 2 * len(q['cells']) or got[0] != 0: return 'form', []
    for c, w in enumerate(q['cells']):
        s = score(total(q['now'], q['cells'], q['days'], c), [total(p, q['cells'], q['days'], c) for p in q['past']], q['least'], q['fine'], 1); k, y = rest[2 * c:2 * c + 2]
        if y == 5:
            if not s[4] or k is not None: return f'cell open and not allowed {s}', notes
        elif [k, y] != list(s[:2]): return f'cell {c} {s}', notes
        notes.append((y, s[5], s[6])); opened |= y == 5; lack |= y != 0
        if y == 0: K += w; S += w * k
    if opened: want = [None, 3]
    elif K == 0: want = [None, 1]
    elif q['short'] and lack: want = [None, 2]
    else: v = F(S * q['a'], q['fine'] * K * q['b']) + F(1, 2); want = [v.numerator // v.denominator, 0]
    return ('' if got[1:4] == [*want, K] else f'mean {want} {K}'), notes
