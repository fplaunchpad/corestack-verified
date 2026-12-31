"""One question found by reading, for completions.out.strict.middle: a row of 40,000 cells."""
import json, lx2
from lx import *
p = 'completions'; x = next(y for y in json.load(open(HERE / f'picked/{p}.json'))['picked'] if y['name'] == 'completions.out.strict.middle')
d = copy_clean(p, 'hand'); print(lx2.build(p, d, x)); n = 40_000; q = f'index 1 0 1 1 2 1 {n} 30000 30000 {" ".join(["1"] * n)} {" ".join(["0"] * n)}\n'.encode()
for prog in (clean(p) / 'run', d / 'run'): c, o, e = lx2.go([prog], 300, inp=q); print(c, o[:60], e[-200:], len(o))
