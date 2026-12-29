"""Entry 79/226: reflectances at the top of the atmosphere are 32-bit fractions. Rounded to millionths by the caller, against the exact fraction said with two lines (1 0 2^e1, 1 0 2^e2) and then oli back."""
import pathlib, random, struct, subprocess
from fractions import Fraction as F
O = pathlib.Path(__file__).resolve().parent; r = random.Random(3); T = O/'tmp'; n = 3000
f32 = lambda x: F(struct.unpack('f', struct.pack('f', x))[0])
def exact(x):
    d = x.denominator; e = d.bit_length() - 1; assert abs(x.numerator) <= 10**9 and e <= 58; a = min(e, 29); return [x.numerator, 3, 0, 1, 0, 2**a, 0, 1, 0, 2**(e-a)]
def unit6(x): return [int(x * 10**6 + F(1, 2)), 2, 0, 1, 0, 10**6]
B = {'n': [1, 114061, -1630, 100000, 0], 'r': [1, 101991, -210, 100000, 0]}; pix = [(f32(r.uniform(.02, .5)), f32(r.uniform(.01, .3))) for _ in range(n)]; l = []; right = []
for p, q in pix:
    for w in (unit6, exact): l.append(' '.join(map(str, [3, 1, 0, 1, 10**6, 1, 1, 0, 16, 1, 0, *w(p), *B['n'], *w(q), *B['r']])))
    a, b = (p + F(163, 10000)) / F(114061, 100000), (q + F(21, 10000)) / F(101991, 100000); v = (a - b) / (a + b) * 10**6 + F(1, 2); right.append(v.numerator // v.denominator)
(T/'i').write_text('\n'.join(l) + '\n'); subprocess.run([O/'base/native/build/image_values/image_values', T/'i', T/'o'], check=True, capture_output=True); o = (T/'o').read_text().split('\n')
six = [int(o[2*i].split()[1]) for i in range(n)]; ex = [int(o[2*i+1].split()[1]) for i in range(n)]
print('exact lines equal the exact NDVI:', sum(a == b for a, b in zip(ex, right)), 'of', n, '; millionths equal it:', sum(a == b for a, b in zip(six, right)), 'largest distance', max(abs(a-b) for a, b in zip(six, right)))
i = next(i for i in range(n) if six[i] != right[i]); print(float(pix[i][0]), float(pix[i][1]), '\n', l[2*i], '->', o[2*i], '\n', l[2*i+1], '->', o[2*i+1])
