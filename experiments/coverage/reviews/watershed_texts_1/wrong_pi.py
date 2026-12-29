"""wrong_pi.py: a pi that is wrong by about one part in 10^13, put into the definition, the second statement, the laws (with the two fractions that they need) and build.sh.
Says where the wrong tree is, and finds P and A for which it gives another answer."""
import subprocess, pathlib, math
from fractions import Fraction as F
O = pathlib.Path(__file__).resolve().parent; U = 10**50; low = 314159265358979323846264338327950288419716939937510; w = low + 3*10**37
def simplest(a, b):  # the fraction of the smallest denominator strictly between, by the walk from both sides; gives its two parents
    l, h = (0, 1), (1, 0)
    while True:
        m = (l[0]+h[0], l[1]+h[1])
        if m[0]*a.denominator <= a.numerator*m[1]:
            k = 1   # doubling steps
            while (l[0]+2*k*h[0])*a.denominator <= a.numerator*(l[1]+2*k*h[1]): k *= 2
            while k:
                if (l[0]+k*h[0])*a.denominator <= a.numerator*(l[1]+k*h[1]): l = (l[0]+k*h[0], l[1]+k*h[1])
                k //= 2
        elif m[0]*b.denominator >= b.numerator*m[1]:
            k = 1
            while (h[0]+2*k*l[0])*b.denominator >= b.numerator*(h[1]+2*k*l[1]): k *= 2
            while k:
                if (h[0]+k*l[0])*b.denominator >= b.numerator*(h[1]+k*l[1]): h = (h[0]+k*l[0], h[1]+k*l[1])
                k //= 2
        else: return l, h
l, h = simplest(F(low, U), F(low+1, U)); print('of the right pi', h, l)
l2, h2 = simplest(F(w, U), F(w+1, U)); print('of the wrong pi', h2, l2, 'sum of the lower parts %.2e' % (l2[1]+h2[1]))
t = pathlib.Path(subprocess.run([O/'tree.sh', 'pi2'], capture_output=True, text=True).stdout.strip()); f = t/'native/watershed_texts'; g = lambda n: f'{n:_}'
for n in ('numbers_spec.ml', 'circle_plain.ml', 'circle_laws.ml', 'build.sh'):
    s = (f/n).read_text()
    for a, b in ((low, w), (low+1, w+1), *zip((11895062545096656711950, 3786316004878788190109, 1850401877973371917511, 589001211171976529866), (*h2, *l2))): s = s.replace(g(a), g(b))
    (f/n).write_text(s)
(f/'runner_test.py').write_text('')
# P and A between the two: 100 P^2 / (m^2 A) between pi and the wrong pi
out = []
for k in range(2850, 3000):
    m = 2*k-1
    for p in range(10**10-400, 10**10):
        a = 100*p*p*U//(m*m*low)
        if 1 <= a <= 10**14 and m*m*w*a > 100*p*p*U >= m*m*(low+1)*a: out.append((p, a, k))
        if len(out) > 3: break
    if len(out) > 3: break
print('perimeter, area, right answer:', out[:4]); (O/'attacks/pi2.in').write_text(''.join(f'4 {p} 0 {a} 0\n' for p, a, k in out[:4]))
