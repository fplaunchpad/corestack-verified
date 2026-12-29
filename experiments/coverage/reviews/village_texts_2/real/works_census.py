"""Points 1, 2, 6, 7, 8, 9 of section 17 from the published layers of Chintamani. Reads stamps, kinds and counts of people only. works_census.py ROOT PROGRAM"""
import json, collections as c, re, sys, subprocess, os, pathlib
root, prog = sys.argv[1:]; p = root + '/native/build/pipelines/C/'; T = pathlib.Path(os.environ['TMPDIR']); M = -10**12
W = [(f['properties']['creation_t'], f['properties']['WorkCatego'], tuple(f['geometry']['coordinates']) if f['geometry'] else None) for f in json.load(open(p + 'nrega_assets.chik_ballapur_chintamani.json'))['features']]
def year(s):
    m = re.match(r'(\d{4})-\d\d-\d\d ', s); 
    if m: return int(m[1])
    m = re.match(r'\d\d-[A-Z]{3}-(\d\d) ', s); return 2000 + int(m[1]) if m else None
y = c.Counter(year(s) for s, _, _ in W); n = len(W); print('works', n, 'years', sorted(y.items(), key=str)); print('2016 or 2017: %.2f%%' % (100 * (y[2016] + y[2017]) / n))
print('  forms by year', c.Counter((bool(re.match(r'\d\d-', s)), year(s)) for s, _, _ in W))
q = ['3 0 0 0 0 0 1', str(n)]; bag = lambda t: [str(len(t)), *(str(ord(x)) for x in t)]
for s, k, _ in W: q += bag(s) + bag(k)
(T / 'w.in').write_text(' '.join(q + ['0 0']) + '\n'); subprocess.run([prog, T / 'w.in', T / 'w.out'], check=True, stdout=subprocess.DEVNULL); a = list(map(int, (T / 'w.out').read_text().split())); 
print('program: years', sorted(c.Counter(a[1::3]).items()), 'kinds', sorted(c.Counter(a[3::3]).items()))
day = c.Counter(s[:10] if s[4] == '-' else s[:9] for s, _, _ in W); print('most works of one day', day.most_common(3)); print('stamps from 18:30 on 31 December', sum(bool(re.match(r'\d{4}-12-31 (18:[3-5]|19|2)', s) or re.match(r'31-DEC-\d\d (18:[3-5]|19|2)', s)) for s, _, _ in W), 'any on 31 December', sum(s[5:10] == '12-31' or s.startswith('31-DEC') for s, _, _ in W), 'clock 00:00:00', sum('00:00:00' in s for s, _, _ in W)); print('hours', sorted(c.Counter(re.search(r' (\d\d):', s)[1] for s, _, _ in W).items()))
print('features that repeat stamp and place', n - len({(s, g) for s, _, g in W}), 'places used twice or more', sum(v for v in c.Counter(g for _, _, g in W).values() if v > 1))
yk = c.defaultdict(c.Counter)
for i in range(n): yk[a[1 + 3 * i]][a[3 + 3 * i]] += 1
print('share of kind 0 by year', {k: round(100 * v[0] / sum(v.values())) for k, v in sorted(yk.items())})
C = [f['properties'] for f in json.load(open(p + 'panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]; rows = [(x['vill_ID'], x['TOT_P'], x['P_SC'], x['P_ST'], x['No_HH']) for x in C]
print('\nshapes', len(rows), 'no number', sum(r[0] in (0, None) for r in rows), 'no number and 0 people', sum(not r[0] and not r[1] for r in rows), 'a number and 0 people', sum(bool(r[0]) and not r[1] for r in rows), 'different numbers', len({r[0] for r in rows if r[0]}))
g = c.defaultdict(list); [g[r[0]].append(r[1:]) for r in rows if r[0]]
print('numbers with several rows', {k: (len(v), len(set(v))) for k, v in g.items() if len(v) > 1}); big = [v for v in g.values() if len(set(v)) > 1]
for v in big: print('  differs: rows', len(v), 'people', sorted((x[0] for x in v), reverse=True)[:4], 'sum of the others', sum(sorted((x[0] for x in v), reverse=True)[1:]))
one = {k: v[0] for k, v in g.items() if len(set(v)) == 1}; print('one record', len(one), 'people', sum(v[0] for v in one.values()), 'SC', sum(v[1] for v in one.values()), 'ST', sum(v[2] for v in one.values()))
def fig(v):
    m = [x for x in v.values() if x[0] and 100 * x[1] > 17 * x[0] and 100 * x[2] > 33 * x[0]]; sc = sum(x[1] for x in v.values()); st = sum(x[2] for x in v.values())
    return dict(villages=len(v), marked=len(m), people=sum(x[0] for x in m), sc=f'{sum(x[1] for x in m)} of {sc}', st=f'{sum(x[2] for x in m)} of {st}', miss=round(100 * (1 - sum(x[1] + x[2] for x in m) / (sc + st)), 1), miss_sc=round(100 * (1 - sum(x[1] for x in m) / sc), 1), miss_st=round(100 * (1 - sum(x[2] for x in m) / st), 1),
        small=sum(x[0] < 100 for x in v.values()), near=sum(bool(x[0]) and min(abs(100 * x[1] / x[0] - 17), abs(100 * x[2] / x[0] - 33)) < 1 for x in v.values()), above_one=sum(bool(x[0]) and (100 * x[1] > 17 * x[0]) + (100 * x[2] > 33 * x[0]) >= 1 for x in v.values()))
print('rows that are alike or single:', fig(one)); biggest = {k: max(v) for k, v in g.items()}; print('town with its largest row:', fig(biggest))
q = ['5 1700 3300 0 1 0 1', str(len(rows)), *(str(r[0] or 0) for r in rows), '1', str(sum(bool(r[0]) for r in rows))]; q += [str(v) for r in rows if r[0] for v in r[:4]]
(T / 'c.in').write_text(' '.join(q + ['0']) + '\n'); subprocess.run([prog, T / 'c.in', T / 'c.out'], check=True, stdout=subprocess.DEVNULL); print('program', (T / 'c.out').read_text().split()[:15])
