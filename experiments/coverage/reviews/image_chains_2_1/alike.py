"""alike.py COPY: 12 readings put into model.py. If the same were in the definition, the second statement and words.ml, the program would answer like the changed model.
So each is asked: which hand-worked examples differ, which of the 100 questions of build.sh from the second program, and how many of 12,000 (seeds 1, 4, 5)."""
import sys, pathlib, importlib.util, collections
root = pathlib.Path(sys.argv[1]).resolve(); here = root / 'native/image_chains_2'; sys.path[:0] = [str(here), str(root / 'reference/image_chains_2')]
import model, examples as e, against_reference as ar, made_up
TEXT = (here / 'model.py').read_text()
R = lambda *p: p
CLIP = "if None in bands or not day: return None\n"
E = {
 'E1 a stored 0 of a scene is M (fill value)': R(('def value(q, t0, bands):\n', 'def value(q, t0, bands):\n    bands = [v or None for v in bands]\n')),
 'E2 a stored 65,535 is M (saturated)': R(('def value(q, t0, bands):\n', 'def value(q, t0, bands):\n    bands = [None if v == 65535 else v for v in bands]\n')),
 'E3 the mean of each day first, then over the days': R(("math.floor(mean(known) *", "math.floor(mean([mean([v for s, v in l if s // DAY == d and v is not None]) for d in sorted({s // DAY for s, v in l if v is not None and f * DAY <= s < t * DAY})]) *")),
 'E4 none is not asked for the last quantity': R(("elif not q['leave']: return None", "elif not q['leave'] and k < 16: return None")),
 'E5 with none a missing corner of weight 0 counts too': R(("if part == 0: continue\n            members", "members"), ("if corner is not None: top += part * corner", "if part == 0 and (corner is not None or q['leave']): continue\n            if corner is not None: top += part * corner")),
 'E6 a corner of the quantities 10 to 25 is its first number': R(("for j in range(q['side'] ** 2)]; corner", "for j in range(q['side'] ** 2 if k == 0 else 1)]; corner")),
 'E7 Weather: behind the first layer only the first quantity is looked at': R(("for _, l in q['weather'] for k in l for c in k for v in c)", "for _, l in q['weather'] for i, k in enumerate(l) for c in k for v in (c if i == 0 else c[:1]))")),
 'E8 two scenes of one time count once': R(("here = [v for s, v in l if", "here = [v for s, v in dict(l).items() if")),
 'E9 a corner needs half of its numbers': R(("corner = mean([m for m in members if m is not None])", "corner = mean([m for m in members if m is not None]) if 2 * sum(m is not None for m in members) >= len(members) else None")),
 'E10 the times of the scenes have to rise': R(("for s, t in zip(times, times[1:]))", "for s, t in zip(times, times[1:])) or any(s[0] > t[0] for s, t in zip(q['scenes'], q['scenes'][1:]))")),
 'E11 a mean of the trees below 0 is 0': R(("    return mean(leaves)\n", "    return max(F(0), mean(leaves))\n")),
 'E12 a corner without a number at one image is missing on that day': R(("l[k][c][j] for l in day if l[k][c][j] is not None", "l[k][c][j] for l in day if l[k][c][j] is not None and (q['side'] == 1 or None not in [d[k][c][j] for d in day])")),
}
quick = {k: [(q, ar.asked(q), ar.wanted(a)) for q, _, a in made_up.made(*k)] for k in [(1, 50, 'trees'), (1, 50, 'refused trees')] + [(s, 2000, 'trees') for s in (1, 4, 5)] + [(s, 2000, 'refused trees') for s in (1, 4, 5)]}
true = model.month; assert all(true(n) == w for l in quick.values() for _, n, w in l); print('the model agrees with the second program on', sum(map(len, quick.values())))
for name, pairs in E.items():
    t = TEXT
    for a, b in pairs: assert t.count(a) == 1, (name, a); t = t.replace(a, b)
    ns = {'__file__': str(here / 'model.py'), '__name__': 'changed'}; exec(compile(t, name, 'exec'), ns); e.model.month = ns['month']; f = ns['month']
    l = e.all_cases(200, 1); bad = [(g, n) for g, n, q, w in l if f(q) != w]; e.model.month = true; blind = [n for g, n, q, w in l if g != 'by chance' and f(q) == w and f(q) != true(q)]
    small = sum(f(n) != w for k, l in quick.items() if k[1] == 50 for _, n, w in l); big = sum(f(n) != w for k, l in quick.items() if k[1] == 2000 for _, n, w in l)
    print(f'{name}\n   by hand {len(bad)} {collections.Counter(g for g, _ in bad)} {[n for _, n in bad][:2]}; taken from the model {len(blind)}; the 100 of build.sh {small}; of 12,000 {big}', flush=True)
