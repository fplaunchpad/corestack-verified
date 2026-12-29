from real import *
import collections
A = ['KARNATAKA', 'CHIK BALLAPUR', 'CHINTAMANI']
teh = [(None, A, o) for _, _, o in vil]
a, t = go(((3, 0, 0), dict(asked=A, one=teh, two=mws))); print('section 3', a[:2], len(a) - 2, 'watersheds', t, 's')
sh = {int(r[0]): int(r[1]) for r in a[2:]}; print('share >1%', sum(v >= 10000 for v in sh.values()), '>10%', sum(v >= 100000 for v in sh.values()), '>50%', sum(v > 500000 for v in sh.values()), 'below or at half', sum(v <= 500000 for v in sh.values()))
b, t = go(((3, 1, 0), dict(asked=A, one=teh, two=mws))); print('touch', len(b) - 2, t)
if len(sys.argv) > 1:
    c, t = go(((3, 0, 0), dict(asked=A, one=teh, two=mws)), sys.argv[1]); d = {int(r[0]): int(r[1]) for r in c[2:]}; print('changed program:', c[:2], len(d), 'watersheds,', sum(sh.get(k) != d.get(k) for k in sh), 'other shares', [(k, sh[k], d.get(k)) for k in sh if sh[k] != d.get(k)][:5])
# villages
c = collections.Counter(n for n, _, _ in vil); print('vill_ID that stand more than once', {k: v for k, v in c.items() if v > 1})
