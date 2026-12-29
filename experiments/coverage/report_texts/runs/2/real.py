"""Figures of Chintamani for rule_2.md, from the published layers that are in native/build. usage: real.py"""
import collections, datetime, json, numpy as np
from pull import ROOT
B = ROOT / 'native/build'
f = [x['properties'] for x in json.load(open(B / 'pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']]
rows = [(int(p['vill_ID'] or 0), p['TOT_P'] or 0, p['P_SC'] or 0, p['P_ST'] or 0) for p in f]
num = collections.defaultdict(set)
for v, *c in rows:
    if v > 0: num[v].add(tuple(c))
one = {v: max(c) for v, c in num.items()}   # as `parts` = 0 of native/villages: the row with the most people stands for the village
print('shapes', len(rows), '| without a number', sum(v < 1 for v, *_ in rows), '| villages (different numbers)', len(one), '| of these with rows that differ', sum(len(c) > 1 for c in num.values()))
hit = lambda p, s, t, a=1700, b=3300: (10000 * s > a * p, 10000 * t > b * p)
print('villages with 0 people', sum(p == 0 for p, *_ in one.values()), '| shapes with 0 people', sum(p == 0 for _, p, *_ in rows))
both = [c for c in one.values() if all(hit(*c))]; some = [c for c in one.values() if any(hit(*c))]
t = lambda l: [sum(c[i] for c in l) for i in range(3)]
print('people, SC, ST of all villages', t(one.values())); print('above both limits: villages', len(both), t(both)); print('above one limit or both:', len(some), t(some))
near = sum(1 for p, s, q in one.values() if p and (abs(100 * s / p - 17) < 1 or abs(100 * q / p - 33) < 1)); print('villages within one percentage point of a limit', near, '| villages of less than 100 people', sum(0 < p < 100 for p, *_ in one.values()))

a = np.fromfile(B / 'inputs/published_fortnight.bin', '<i4').reshape(114, 234, 5)[:, :, 0] / 1000   # rain in mm, periods of 14 days from 1 July 2017
day0 = datetime.date(2017, 7, 1)
def kharif(y, days):
    lo, hi = datetime.date(y, 7, 1), datetime.date(y, 11, 1); s = np.zeros(114)
    for k in range(234):
        d = day0 + datetime.timedelta(14 * k); e = d + datetime.timedelta(14)
        w = max(0, (min(e, hi) - max(d, lo)).days) / 14 if days else float(lo <= d < hi)
        s += w * a[:, k]
    return s
print('kharif rain, mean of 114 watersheds, mm: by first day, by days'); [print(y, round(kharif(y, 0).mean()), round(kharif(y, 1).mean())) for y in range(2017, 2026)]
w = json.load(open(B / 'pipelines/C/nrega_assets.chik_ballapur_chintamani.json'))['features']
print('works of the layer', len(w), '| dated 31 December or 1 January', sum(str(x['properties']['creation_t'])[5:10] in ('12-31', '01-01') or str(x['properties']['creation_t'])[:6] in ('31-Dec', '01-Jan') for x in w))
