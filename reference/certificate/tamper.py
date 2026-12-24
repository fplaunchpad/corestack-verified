"""Break valid claims in four ways. Sen.lean must reject every resulting row."""
import sys
src, out = sys.argv[1:]
rows = [l.split('\t') for l in open(src).read().splitlines()]
with open(out, 'w') as f:
    for r in rows:
        uid, sign, b, v = r[0], r[1], int(r[2]), list(map(int, r[3:]))
        w = lambda tag, s, b, v: print(uid+tag, s, b, *v, sep='\t', file=f)
        w(':threshold+1', sign, b+1, v)
        w(':sign', 'rise' if sign == 'fall' else 'fall', b, v)
        w(':witness=map', sign, b, v[:6]*2)
        w(':map', sign, b, v[:5]+[v[0]+(v[0]-v[5])]+v[6:])
