"""Compactness and divergence with 220 digits of my own, near ties and limits. digits.py PROGRAM"""
import random, subprocess, sys, pathlib, math
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 220; O = pathlib.Path(__file__).resolve().parent; random.seed(7)
def ask(lines):
    (O/'tmp/d.in').write_text('\n'.join(lines) + '\n'); subprocess.run([sys.argv[1], O/'tmp/d.in', O/'tmp/d.out'], check=True, capture_output=True); return [l.split() for l in (O/'tmp/d.out').read_text().splitlines()]
def atan_inv(n):  # arctan(1/n) in units of 10^-230
    u = 10**230; t = u//n; s = t; k = 1
    while t: t //= n*n; s += (-1 if k % 2 else 1)*(t//(2*k+1)); k += 1
    return s
PI = 4*(4*atan_inv(5)-atan_inv(239)); print('pi', str(PI)[:55]); U = 10**230   # Machin
def comp(p, a):  # largest k with (2k-1)^2 pi a <= 100 p^2
    k = math.isqrt(100*p*p*U//(PI*a)); return (k+1)//2
# near ties: for odd m = 2k-1 the area nearest to 100 p^2 / (m^2 pi), and the perimeter nearest to m sqrt(pi a) / 10
cases = [(10**10, 1), (10**10, 10**14), (0, 1), (1, 10**14), (10**10, 2)]
for _ in range(20000):
    k = random.randint(1, 400); m = 2*k-1
    if _ % 2: p = random.randint(1, 10**random.randint(1, 10)); a = 100*p*p*U//(m*m*PI)
    else: a = random.randint(1, 10**random.randint(1, 14)); p = math.isqrt(m*m*PI*a//(100*U))
    for da in (0, 1): 
        q = (p, a+da) if _ % 2 else (p+da, a)
        if 0 <= q[0] <= 10**10 and 1 <= q[1] <= 10**14: cases.append(q)
ans = ask([f'4 {p} 0 {a} 0' for p, a in cases]); near = min(abs(F(100*p*p*U, PI*a) - (2*comp(p, a)+s)**2) for p, a in cases[:4000] for s in (-1, 1) if p); bad = [(c, x) for c, x in zip(cases, ans) if x != ['0', str(comp(*c)), '0']]
print('compactness', len(cases), 'wrong', len(bad), bad[:3], 'nearest to a limit, relative to 1: %.2e' % float(near))
def div(a, b):
    s, t = sum(a), sum(b); d = D(0)
    for x, y in zip(a, b):
        p, q = D(x)/s, D(y)/t; m = (p+q)/2
        if x: d += p*(p/m).ln()/2
        if y: d += q*(q/m).ln()/2
    return d
# near a limit: move a share until D crosses t^2 or t, then compare on both sides
L, want, gap = [], [], []
for _ in range(400):
    b = [random.randint(0, 10**6) for _ in range(5)]; a = [random.randint(0, 10**6) for _ in range(5)]; on = random.randint(0, 1); lim = random.randint(1, 1000) if on == 0 else random.randint(1, 690); t = D(lim*lim)/10**6 if on == 0 else D(lim)/1000
    if on == 1 and lim > 300: a = [random.randint(0, 9)*(i < 2)*10**5+1*(i < 2) for i in range(5)]; b = [random.randint(1, 10**6)*(i > 1) for i in range(5)]
    f = lambda v: div([v]+a[1:], b); lo, hi = 0, 10**6
    if sum(a[1:]) == 0 or sum(b) == 0: continue
    s0, s1 = f(lo) > t, f(hi) > t
    if s0 != s1:
        while hi-lo > 1:
            m = (lo+hi)//2
            if (f(m) > t) == s0: lo = m
            else: hi = m
        tries = [lo, hi]
    else: tries = [a[0]]
    for v in tries: d = f(v); L.append(f'7 {on} {lim} 5 5 ' + ' '.join(f'{x} 0' for x in [v]+a[1:]+b)); want.append(int(d > t)); gap.append(abs(d-t))
ans = ask(L); print('divergence', len(L), 'at a crossing', sum(g < D('1e-5') for g in gap), 'wrong', sum(x[1] != str(w) for x, w in zip(ans, want)), 'nearest %.2e' % min(gap), 'ones', sum(want))
