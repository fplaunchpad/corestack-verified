"""How many seasons of Chintamani get another level when the season is left out of its own usual area."""
import json, numpy as np, pathlib
D = pathlib.Path(__import__('os').environ['REPO']+'/native/build/whole/data'); J = json.load(open(D/'pixels.json')); src = np.fromfile(D/'pixels.bin', np.uint8); d = up = n = 0
for w in J['windows']:
    h, W = len(w['ground']), w['width']; a = src[w['at']:w['at'] + 9*h*W].reshape(9, h, W); s = [int(x) for x in (np.isin(a, [8, 10, 11]).sum(2) * np.array(w['ground'], np.int64)).sum(1)]
    for j in range(8):
        lev = lambda a, b: 2 if 4*a <= 3*b else 1 if 20*a < 17*b else 0
        x = lev(8*s[j], sum(s[:8])); y = lev(7*s[j], sum(s[:8]) - s[j]); n += 1; d += x != y; up += y > x
print(d, 'of', n, 'seasons, worse in', up)
