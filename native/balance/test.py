"""The balance program against exact arithmetic in Python."""
import pathlib, random, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent))
from stage_test import answers, report
rnd = random.Random(1)

CALL = '''  let p = ints () in let q = ints () in let e = ints () in let len = int () in let start = int () in
  let r = Balance_entry.run p q e len start in
  if not r.accepted then line [0] else
  line (1 :: List.concat_map (fun (x : Balance_spec.period) ->
    [x.first; x.days; x.rain; x.runoff; x.et; b x.known; x.change; b x.storage_known; x.storage]) r.periods)'''
def want(p, q, e, size, start):
    n = len(p)
    if n > 40000 or len(q) != n or not 1 <= size <= 40000 or abs(start) > 10**15 or len(e) != -(-n//size): return [0]
    if any(not -1 <= v <= 10**7 for v in p+q) or any(not -1 <= v <= 10**9 for v in e): return [0]
    out, now = [1], start
    for i, a in enumerate(range(0, n, size)):
        add = lambda s: -1 if -1 in s[a:a+size] else sum(s[a:a+size])
        r, o, c = add(p), add(q), None
        if min(r, o, e[i]) >= 0: c = r-o-e[i]
        now = None if now is None or c is None else now+c
        out += [a, min(size, n-a), r, o, e[i], int(c is not None), c or 0, int(now is not None), now or 0]
    return out
cases = []
for _ in range(6000):
    n = rnd.choice([0, 1, 13, 14, 15, 28, 365, 366, 731, rnd.randint(0, 100)]); size = rnd.choice([1, 14, 14, 14, 15, 365, 366, 40000])
    gaps = rnd.choice([0, 0, .001, .02]); top = rnd.choice([1, 50000, 10**7]); s = lambda n, top: [-1 if rnd.random() < gaps else rnd.choice([0, rnd.randint(0, top), top]) for _ in range(n)]
    c = [s(n, top), s(n, top//rnd.choice([1, 3])), s(-(-n//size), top*rnd.choice([1, 7])), size, rnd.choice([0, 0, -10**15, 10**15, 5])]
    if rnd.random() < .08:
        k = rnd.randrange(5)
        if k < 3: c[k].append(0) if rnd.random() < .5 or not c[k] else c[k].__setitem__(rnd.randrange(len(c[k])), rnd.choice([-2, 10**9+1, 2**62-1, -2**62]))
        else: c[k] = rnd.choice([0, -1, 40001, 10**15+1, -2**62])
    cases.append(c)
big = [10**7]*40000
cases += [[big, [0]*40000, [0]*40000, 1, 10**15], [[0]*40000, big, [10**9]*40000, 1, -10**15], [big+[0], big+[0], [0], 40000, 0]]
report('balance', cases, answers('balance', CALL, cases), [want(*c) for c in cases])
