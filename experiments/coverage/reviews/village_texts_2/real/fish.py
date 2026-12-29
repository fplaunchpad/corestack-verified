"""Point 11 of section 17: good for fish, from the published layer of water bodies. fish.py ROOT PROGRAM. A shared body counts in equal parts. The trend is Mann-Kendall with ties, two-sided at 5%, of our own."""
import json, re, sys, collections as c, math, subprocess, os, pathlib
root, prog = sys.argv[1:]; T = pathlib.Path(os.environ['TMPDIR']); D = [f['properties'] for f in json.load(open(root + '/native/build/pipelines/A/swb.surface_waterbodies_chik_ballapur_chintamani.json'))['features']]
ALL = [f'{y}-{y + 1}' for y in range(17, 26)]; own = set(json.load(open(root + '/native/build/inputs/manifest.json'))['watersheds'])
def fall(v):
    n = len(v); s = sum((v[j] > v[i]) - (v[j] < v[i]) for i in range(n) for j in range(i + 1, n)); var = (n * (n - 1) * (2 * n + 5) - sum(t * (t - 1) * (2 * t + 5) for t in c.Counter(v).values())) / 18
    return 0 if not var or not s else (s > 0) - (s < 0) if abs(s - (s > 0) + (s < 0)) / math.sqrt(var) > 1.959964 else 0
def go(years, only=None, part=True):
    A = c.defaultdict(lambda: [[0.0, 0.0, 0.0] for _ in years]); ext = c.Counter()
    for b in D:
        us = [u.strip() for u in re.findall(r'\d+_\d+', str(b['mws_uid_list']))]; k = len(us) if part else 1
        for u in us:
            ext[u] += b['area_ored'] / k
            for i, y in enumerate(years): t = A[u][i]; t[0] += b[f'area_{y}'] / k; t[1] += b['area_ored'] * b[f'kr_{y}'] / 100 / k; t[2] += b['area_ored'] * b[f'krz_{y}'] / 100 / k
    out = {}; lines = []
    for u, a in A.items():
        if only and u not in only: continue
        g = [x for x in a if x[0] > 0]; r = sum(x[1] / x[0] for x in g) / len(g) if g else None; z = sum(x[2] / x[0] for x in g) / len(g) if g else None; t = fall([x[0] for x in a]); lines.append([-10**12 if r is None else round(min(r, 1) * 1e6), -10**12 if z is None else round(min(z, 1) * 1e6), t])
        out[u] = dict(good=bool(g) and r > .3 and z > .3 and t >= 0, dry5=any(x[2] <= .05 * x[0] for x in g), none=sum(x[0] == 0 for x in a), low=min((x[2] / x[0] for x in g), default=0), ext=ext[u], most=max(x[0] for x in a), mean=sum(x[0] for x in a) / len(a), last=a[-1][0], t=t)
    q = ' '.join(map(str, ['7 300000 0 0 0 0 1', len(lines), *[v for l in lines for v in l], '0 0'])); (T / 'f.in').write_text(q + '\n'); subprocess.run([prog, T / 'f.in', T / 'f.out'], check=True, stdout=subprocess.DEVNULL); a = (T / 'f.out').read_text().split()[1:]; flags = a[2::4]
    good = [x for x in out.values() if x['good']]; print(f'{years[0]} to {years[-1]}, {"those of the tehsil layer" if only else "all"}, {"equal parts" if part else "whole in each"}: watersheds {len(out)}, good {len(good)} (program: {flags.count("1")}), falls {sum(x["t"] < 0 for x in out.values())}')
    print('   of the good:  a year with at most 5% through zaid', sum(x['dry5'] for x in good), '| that or a year without any water', sum(x['dry5'] or x['none'] > 0 for x in good), '| a year without any water', sum(x['none'] > 0 for x in good), '| extent below 1 ha', sum(x['ext'] < 1 for x in good), '| largest year below 1 ha', sum(x['most'] < 1 for x in good), '| mean year below 1 ha', sum(x['mean'] < 1 for x in good))
print('bodies', len(D), 'shared', sum(len(re.findall(r'\d+_\d+', str(b['mws_uid_list']))) > 1 for b in D)); go(ALL[:8]); go(ALL); go(ALL[:8], own); go(ALL[:8], None, False)
print('zaid area of the last year', sum(b['area_ored'] * b['krz_25-26'] / 100 for b in D), 'of', sum(b['area_25-26'] for b in D))
v = range(8); import itertools
print('8 different years: a fall needs this many of 28 pairs lower:', next(k for k in range(14, 29) if (2 * k - 28 - 1) / math.sqrt(8 * 7 * 21 / 18) > 1.959964), '; 9 years, of 36:', next(k for k in range(18, 37) if (2 * k - 36 - 1) / math.sqrt(9 * 8 * 23 / 18) > 1.959964))
go(ALL, own)
# Years without any water are left out of the mean shares. With 0 for them:
A = c.defaultdict(lambda: [[0.0] * 3 for _ in ALL])
for b in D:
    us = re.findall(r'\d+_\d+', str(b['mws_uid_list']))
    for u in us:
        for i, y in enumerate(ALL): t = A[u][i]; t[0] += b[f'area_{y}'] / len(us); t[1] += b['area_ored'] * b[f'kr_{y}'] / 100 / len(us); t[2] += b['area_ored'] * b[f'krz_{y}'] / 100 / len(us)
def good(a, empty):
    g = [x for x in a if x[0] > 0]; n = len(a) if empty else len(g); return bool(g) and sum(x[1] / x[0] for x in g) / n > .3 and sum(x[2] / x[0] for x in g) / n > .3 and fall([x[0] for x in a]) >= 0
was = [u for u in A if good(A[u], False)]; print('nine years: good', len(was), '; with 0 for the years without water', sum(good(A[u], True) for u in was)); k = c.Counter(sum(x[0] == 0 for x in A[u]) for u in was); print('years without any water among the good', sorted(k.items()))
print('good, and in the last year at most 5% through zaid or no water', sum(A[u][-1][2] <= .05 * A[u][-1][0] for u in was))
