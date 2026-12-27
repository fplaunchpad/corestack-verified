"""Compares the proved areas with those that native/areas/run.ml works out in floating point, for every row of the
Chintamani rasters, and with a calculation of 60 digits, for them and for made-up grids. Needs build.sh first.
Usage: test.py [MADE-UP GRIDS]"""
import math, pathlib, random, struct, subprocess, sys
from collections import Counter
from decimal import Decimal as D, ROUND_FLOOR, getcontext
from fractions import Fraction as F
getcontext().prec = 60
native = pathlib.Path(__file__).resolve().parents[1]; PI = D('3.14159265358979323846264338327950288419716939937510582097494459')

# The area by the closed formula, with 60 digits.
def sin(x):
    t = s = x; k = 1
    while abs(t) > D(10)**-58: t = -t*x*x/((k+1)*(k+2)); k += 2; s += t
    return s
f = 1/D('298.257223563'); e2 = f*(2-f); e = e2.sqrt(); a = D(637813700)
def zone(v):
    s = sin(D(v.numerator)/D(v.denominator)*PI/180)
    return (s/(1-e2*s*s)+((1+e*s)/(1-e*s)).ln()/(2*e))/2
def exact(north, south, wide): return D(wide.numerator)/D(wide.denominator)*PI/180*a*a*(1-e2)*(zone(north)-zone(south))
def nearest(x): return int((x+D('0.5')).to_integral_value(ROUND_FLOOR))

# The area in floating point: `ellipsoid` and `sphere` of native/areas/run.ml, in square centimetres.
def in_use(y, dx, dy, r, sphere=False):
    rad = lambda v: v*(math.pi/180); b, e = 6356752.314245179, 0.0818191908426215
    def q(lat): s = math.sin(rad(lat)); return b*b/2*(s/(1-e*e*s*s)+math.atanh(e*s)/e)
    lat = y-r*dy
    m2 = 6378137.**2*rad(dx)*abs(math.sin(rad(lat))-math.sin(rad(lat-dy))) if sphere else rad(dx)*abs(q(lat)-q(lat-dy))
    return math.floor(m2*1e4+.5)

def grid(path):
    """Rows, west, north, width and height of a pixel of a GeoTIFF."""
    s = path.read_bytes(); o = {b'II': '<', b'MM': '>'}[s[:2]]
    at, = struct.unpack_from(o+'I', s, 4); n, = struct.unpack_from(o+'H', s, at)
    tag = {}
    for i in range(n):
        t, kind, count = struct.unpack_from(o+'HHI', s, at+2+12*i); p = at+10+12*i
        tag[t] = struct.unpack_from(f'{o}{count}d', s, struct.unpack_from(o+'I', s, p)[0]) if kind == 12 \
            else struct.unpack_from(o+{3: 'H', 4: 'I'}.get(kind, 'I'), s, p)[0]
    m = tag[34264]; assert m == (m[0], 0, 0, m[3], 0, m[5], 0, m[7]) + (0,)*7 + (1,)
    return tag[257], m[3], m[7], m[0], -m[5]
def binary(x):
    n, d = x.as_integer_ratio(); k = d.bit_length()-1
    while n and n % 2 == 0 and k <= 0: n //= 2; k -= 1
    return f'{n}^{-k}'
def run(lines):
    r = subprocess.run([native/'build/ground/vox/run'], input='\n'.join(lines)+'\n', capture_output=True, text=True, check=True)
    return r.stdout.splitlines()

def chintamani():
    grids = {grid(p) for p in sorted((native/'build/india').glob('20*.tif'))}
    assert len(grids) == 1, 'the years have other grids'
    (rows, x, y, dx, dy), = grids
    print(f'Chintamani: {rows} rows from {y:.4f} to {y-rows*dy:.4f} north, '
          f'pixels of {dx*3600:.4f} by {dy*3600:.4f} seconds')
    out, = run([' '.join([*map(binary, (x, y, dx, dy)), '0', str(rows)])])
    word, cm2 = out.split(' '); cm2 = list(map(int, cm2.split(',')))
    assert word == 'nearest' and len(cm2) == rows
    Y, X, H = F(y), F(dx), F(dy); true = [exact(Y-r*H, Y-(r+1)*H, X) for r in range(rows)]
    wrong = sum(c != nearest(t) for c, t in zip(cm2, true)); used = [in_use(y, dx, dy, r) for r in range(rows)]
    gap = Counter(u-c for u, c in zip(used, cm2)); ball = [in_use(y, dx, dy, r, True) for r in range(rows)]
    print(f'  proved, against 60 digits: {wrong} rows differ')
    print(f'  floating point (areas/run.ml), against proved: {rows-gap[0]} of {rows} rows differ, by',
          dict(sorted(gap.items())), 'cm2')
    print(f'  areas from {min(cm2)} to {max(cm2)} cm2; sum of the rows: '
          f'{sum(used)-sum(cm2)} cm2 more in floating point, of {sum(cm2)}')
    more = [100*(b/c-1) for b, c in zip(ball, cm2)]; print(f'  the sphere gives {min(more):.4f}% to {max(more):.4f}% more')
    return wrong

def made_up(n, seed=1):
    pick = random.Random(seed); lines, want = [], []; kinds = Counter()
    for _ in range(n):
        binary_ = pick.random() < .5
        def number(v):
            if binary_: x = float(v); return binary(x), F(x)
            d = pick.choice([3600, 7200, 1000, 10**6, 8]); m = round(v*d); return f'{m}/{d}', F(m, d)
        size = 10**pick.uniform(-6, -1.5) if binary_ else pick.choice([1, 3, 10, 30])/3600
        (l, _), (t, T), (w, W), (h, H) = number(pick.uniform(-180, 180)), number(
            pick.choice([pick.uniform(-90, 90), pick.uniform(89.9, 90), -89.99])), \
            number(size), number(size*pick.uniform(.5, 2))
        first, rows = pick.choice([0, 0, pick.randint(-50, 50)]), pick.randint(1, 6)
        lines.append(f'{l} {t} {w} {h} {first} {rows}')
        if W <= 0 or H <= 0: want.append(['refused not whole']); continue
        cm2, bad = [], []
        for r in range(first, first+rows):
            n_, s_ = T-r*H, T-(r+1)*H
            if s_ < -90 or n_ > 90 or W > 1: bad.append(f'refused no pixel {r}'); cm2.append(None); continue
            c = nearest(exact(n_, s_, W)); cm2.append(c)
            if not 1 <= c <= 2*10**9: bad.append(f'refused no area {r}')
        want.append(bad or ['nearest '+','.join(map(str, cm2))])
    out = run(lines); wrong = 0
    for line, o, w in zip(lines, out, want):
        kinds[' '.join(o.split(' ')[:3] if o.startswith('refused') else o.split(' ')[:1])] += 1
        if o not in w: wrong += 1; print('DIFFERS', line, o, w)
    print(f'made up: {n} grids, {dict(kinds)}, {wrong} differ'); return wrong + (len(out) != n)
def spoken():
    """What run.ml reads and prints: both forms of a number, more rows, `within`, and each refusal. The numbers are those of edges.ml."""
    cases = {'0/1 10/1 1/1000 1/1000 0 1': 'nearest 121269832', '0/1 5^1 2/2000 1/1000 0 2': 'nearest 121269832,121270195', '0/1 10/1 1/1000 1/1000 -1 1': 'nearest 121269469',
        '-7/2 -9999/1000 1/1000 1/1000 0 1': 'nearest 121269832', '0/1 10/1 1/1000 1/1000 0 0': 'nearest ', '0/1 1396/1000 1/1 1/1000000 -1 3': 'within 123055164,123055165,123055165',
        '0/1 10/1 1/7000 1/1000 0 1': 'refused not whole', '0/1 10/1 1/1000 1/1000 0 1000001': 'refused too many', '0/1 90/1 1/1000 1/1000 -1 1': 'refused no pixel -1',
        '0/1 10/1 1/100 1/100 3 1': 'refused no area 3', '0/1 10/1 1/3600 1/3600 0 7000': None}
    out = run(list(cases)); wrong = [(l, o) for (l, w), o in zip(cases.items(), out) if w is not None and o != w]
    wrong += [out[-1][:40]] * (out[-1].count(',') != 6999 or not out[-1].startswith('nearest ')); print(f'through run.ml: {len(cases)} lines, wrong: {wrong}'); return len(wrong)
if __name__ == '__main__': sys.exit(int(spoken()+chintamani()+made_up(int(sys.argv[1]) if len(sys.argv) > 1 else 3000) > 0))
