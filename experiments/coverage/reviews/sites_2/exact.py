"""exact.py: the unchanged program against our own reading of section 2 with mpmath-free arithmetic: decimal, 60 digits. Hard directions: beside half steps
(continued fractions of tan) and beside the limits of the sectors (continued fractions of tan 22.5 degrees), all signs, small and large maps."""
import inputs, random, itertools, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 70
def atan(x):  # 0<=x<=1
    n = 0
    while x > D('0.01'): x = x/(1+(1+x*x).sqrt()); n += 1
    s = t = x; k = 1; x2 = x*x
    while abs(t) > D(10)**-68: t = -t*x2; k += 2; s += t/k
    return s*2**n
PI = 4*atan(D(1))
def turn(x, y):
    a, b = abs(x), abs(y); t = atan(D(a)/D(b)) if a <= b else PI/2 - atan(D(b)/D(a)); t = t*180/PI
    return t if x >= 0 and y > 0 else 180-t if x > 0 or (x == 0 and y < 0) else 180+t if y < 0 else 360-t
def tan(deg):
    t = D(deg)*PI/180; s = u = t; k = 1
    while abs(u) > D(10)**-68: u = -u*t*t/((k+1)*(k+2)); k += 2; s += u
    c = u = D(1); k = 0
    while abs(u) > D(10)**-68: u = -u*t*t/((k+1)*(k+2)); k += 2; c += u
    return s/c
def want(x, y):
    if x == 0 and y == 0: return 8
    d = turn(x, y); s = int((d + D('22.5'))//45) % 8; m = d*1000; k = int((m + D('.5'))//1); return s, k % 360000, abs(m + D('.5') - (m + D('.5')).to_integral_value())
def near(v, top):
    """Fractions beside v whose parts are a height difference times twice a side."""
    r = F(int(v*10**60), 10**60); out = []; a, b, c, d = 0, 1, 1, 0; x = r
    while True:
        q = x.numerator//x.denominator; p, s = q*c + a, q*d + b
        if p > top or s > top: break
        out.append((p, s)); 
        for j in (1, 2, 3): 
            if p*j+c <= top and s*j+d <= top: out.append((p*j+c, s*j+d))
        a, b, c, d = c, d, p, s
        if x == q: break
        x = 1/(x - q)
    return out
def main():
    rng = random.Random(7); todo = []   # (drop east, side east, drop north, side north)
    for deg in [D('22.5'), D('67.5'), D(45)]*3 + [D(rng.randrange(90000))/1000 + D('.0005') for _ in range(1500)]:
        if deg < 90:
            for p, q in near(tan(deg), 1_100_000)[-5:]: todo.append((p, 1000, q, 1000))
            # x/y = de*sn/(dn*se): sides from the fraction as well
            for _ in range(3):
                se, sn = rng.randint(1000, 10**6), rng.randint(1000, 10**6)
                for p, q in near(tan(deg)*se/sn, 1_100_000)[-4:]: todo.append((p, se, q, sn))
    for _ in range(3000): todo.append((rng.choice([0, 1, 2, 1_100_000, rng.randint(0, 1_100_000)]), rng.choice([1000, 10**6, rng.randint(1000, 10**6)]), rng.choice([0, 1, 1_100_000, rng.randint(0, 1_100_000)]), rng.choice([1000, 10**6, rng.randint(1000, 10**6)])))
    def one(a):  # a list of maps 1 pixel in the middle of 3 by 3; many rows at once: maps of 3 columns, blocks of 3 rows
        H = 3*len(a); e = []; s = []; h = []
        for de, se, dn, sn in a:
            w, ea = (100_0000 - abs(de) if de < 0 else 10**6, 0); 
            W, E = (de - 100_000, -100_000) if de >= 0 else (-100_000, -de - 100_000); S, N = (dn - 100_000, -100_000) if dn >= 0 else (-100_000, -dn - 100_000)
            e += [se]*3; s += [sn]*3; h += [0, N, 0, W, 5, E, 0, S, 0]
        return [7, H, 3, H, H, H, 3] + e + s + h, [3*3*i + 4 for i in range(len(a))]
    bad = n = unsure = 0; closest = D(9)
    todo = [(de*i, se, dn*j, sn) for de, se, dn, sn in todo for i, j in (rng.choice([(1, 1), (1, -1), (-1, 1), (-1, -1)]),)]
    for block in (100, 400):
        for i in range(0, len(todo), block):
            a = todo[i:i+block]; q, at = one(a); r = inputs.run(inputs.good, q)
            for (de, se, dn, sn), k in zip(a, at):
                w = want(de*sn, dn*se); got = r[k]; n += 1
                if w == 8: bad += got[0] != 8; continue
                closest = min(closest, w[2]); off = w[2]/1000
                if got[1] == 0: unsure += 1; good = off < D(10)**-9 and got[0] == w[0]
                else: good = got[0] == w[0] and got[2] == w[1] and got[1] == 1
                if not good: bad += 1; print('WRONG', de, se, dn, sn, got, w)
    print(n, 'directions,', bad, 'wrong,', unsure, 'not sure, closest to a half step', '%.1e' % (closest/1000), 'degrees')

if __name__ == '__main__': main()
