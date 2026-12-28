"""Looks for a 2 by 2 map whose first pixel has a slope that is not sure: python3 -I unsure_slope.py PROGRAM"""
import math, pathlib, random, struct, subprocess, sys, time
from decimal import Decimal as N, getcontext
getcontext().prec = 90
def arctan(x):
    s, t, k = N(0), x, 1
    while abs(t) > N(10)**-88: s += t/k; t = -t*x*x; k += 2
    return s
PI = 4*(4*arctan(N(1)/5) - arctan(N(1)/239))
def sine(x):
    s, t, k = N(0), x, 1
    while abs(t) > N(10)**-88: s += t; t = -t*x*x/((k+1)*(k+2)); k += 2
    return s
ONE = 1 << 100; SQ = 1 << 200; rng = random.Random(5); start = time.time(); tried = 0
exe, folder = sys.argv[1], pathlib.Path(sys.argv[2]); found = 0
while time.time() - start < 900 and found < 5:
    s = rng.randrange(5000, 80000); x = (N(s) + N('0.5'))/1000*PI/180; sn = sine(x); q = sn*sn/(1-sn*sn); T = int(q*SQ); t = float(q.sqrt()); c = math.cos(float(x)); e = 6100/2**80
    dT = 2*e*float(q)*(1/float(sn) + 1/c)
    for _ in range(20000):
        F = rng.randrange(100_000, 1_000_001); D2 = int(t*F/10)
        if D2 > 1_000_000: continue
        A2 = T - ((100*D2*D2) << 200)//(F*F)
        if A2 <= 0: continue
        b = math.isqrt(A2)//10; alpha = 10*b/ONE; w = dT/(20*alpha)*ONE; tried += 1
        r0, r1, q0, q1 = ONE, b, 0, 1   # |q1 b - p1 ONE| = r1
        while r1 and q1 <= 1_000_000:
            if r1 < w*q1:
                E = q1*max(1, -(-1000//q1)); D = round(b*E/ONE)
                if 0 < D <= 1_000_000 and E <= 1_000_000:
                    data = struct.pack('<10q', 2, 2, 2, 2, 2, 2, E, E, F, F) + struct.pack('<4i', 0, D, D2, 0)
                    (folder/'u.in').write_bytes(data); subprocess.run([exe, 'slope', folder/'u.in', folder/'u.out'], check=True, capture_output=True)
                    got = struct.unpack_from('<ib', (folder/'u.out').read_bytes()); print('s', s, 'east', E, 'south', F, 'heights 0', D, D2, '0 ->', got, f'{time.time()-start:.0f} s, {tried} tried', flush=True); found += got[1] == 0
            k = r0//r1; r0, r1, q0, q1 = r1, r0 - k*r1, q1, k*q1 + q0
print(tried, 'tried', found, 'not sure')
