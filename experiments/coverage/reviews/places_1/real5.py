from real import *
import collections
A = ['a', 'b', 'c']
S = gpd.read_file(P/'A/swb.surface_waterbodies_chik_ballapur_chintamani.json'); f = [(None, [], out(g)) for g in S.geometry]
r = go(((4, 0), dict(one=mws, two=f)))[0][1:]
print('sites with others 0 and a share below 1,000,000:', sum(x[3] == '0' and int(x[2]) < 1000000 for x in r), 'below 990,000', sorted(int(x[2]) for x in r if x[3] == '0' and int(x[2]) < 990000))
# the tehsil itself as one watershed, the watersheds as the tehsil: how much of the villages lies in a watershed
t, s = go(((3, 0, 0), dict(asked=A, one=[(None, A, o) for _, _, o in mws], two=[(1, [], sum((o for _, _, o in vil), []))]))); print('villages covered by the watersheds', t, s)
half = [(n, x, o) for n, x, o in mws if n % 2]; t, s = go(((3, 0, 0), dict(asked=A, one=[(None, A, o) for _, _, o in vil], two=half))); print('a layer with every second watershed only:', t[:2], len(t) - 2)
