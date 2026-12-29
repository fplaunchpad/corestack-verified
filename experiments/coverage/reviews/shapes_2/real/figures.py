"""Step 5: the figures of rule_1.md on the real layers of one tehsil. Villages are counted by their number (vill_ID), names and lines are given beside it."""
import os
import json, collections, math, subprocess, random, sys
from shapely.geometry import shape, Point; from shapely.strtree import STRtree; from pyproj import Geod
D = os.environ['REPO']+'/native/build/pipelines/'; load = lambda f: json.load(open(D + f))['features']
wb, mws, vil = load('A/swb.surface_waterbodies_chik_ballapur_chintamani.json'), load('B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'), load('C/panchayat_boundaries.chik_ballapur_chintamani.json')
E = 10 ** 15
from decimal import Decimal
def out(g):
    ps = [g['coordinates']] if g['type'] == 'Polygon' else g['coordinates']; o = [[[(int(Decimal(repr(x)) * E), int(Decimal(repr(y)) * E)) for x, y, *_ in q[:-1]] for q in p] for p in ps]
    return o
def num(o): return [len(o), *(v for p in o for v in [len(p), *(w for q in p for w in [len(q), *(c for a in q for c in a)])])]
def ask(l):
    open('tmp/i', 'w').write(''.join(' '.join(map(str, q)) + '\n' for q in l)); subprocess.run(['bins/base', 'tmp/i', 'tmp/o'], check=True, stdout=subprocess.DEVNULL); return [list(map(int, x.split())) for x in open('tmp/o').read().split('\n')[:-1]]
OW, OM, OV = ([out(f['geometry']) for f in l] for l in (wb, mws, vil)); G = Geod(ellps='WGS84')
def scale(lat): p = math.radians(lat); a, e2 = 6378137, .00669437999014; w = 1 - e2 * math.sin(p) ** 2; return round(math.pi / 180 * a * math.cos(p) / math.sqrt(w) * 1000), round(math.pi / 180 * a * (1 - e2) / w ** 1.5 * 1000)
KS = [scale(shape(f['geometry']).centroid.y) for f in wb]
for name, O in (('water bodies', OW), ('watersheds', OM), ('villages', OV)):
    a = ask([[2, 0, 108000000, 110000000, *num(o), 0] for o in O]); print(name, len(O), 'same:', sum(x[4] for x in a), 'not:', sum(1 - x[4] for x in a), 'holes in', sum(any(len(p) > 1 for p in o) for o in O), 'more parts', sum(len(o) > 1 for o in O))
SM = [shape(f['geometry']).buffer(0) for f in mws]; geo = [abs(G.geometry_area_perimeter(shape(f['geometry']))[0]) / 1e4 for f in mws]; st = [f['properties']['area_in_ha'] for f in mws]
print('stored / outline of watersheds: sum %.5f, each %.5f to %.5f' % (sum(st) / sum(geo), min(a / b for a, b in zip(st, geo)), max(a / b for a, b in zip(st, geo))), 'at most 400 ha:', sum(x <= 400 for x in st), 'by the outline', sum(x <= 400 for x in geo))
P = [f['properties'] for f in wb]; area = [x[1] / 1e4 for x in ask([[2, 0, *k, *num(o), 0] for o, k in zip(OW, KS)])]
print('area m2: outline sum %.0f; columns' % sum(area), {k: P[0][k] for k in ('total_area', 'area_ored', 'category_ha')}, 'sums', sum(float(p['total_area']) for p in P), sum(float(p['area_ored']) for p in P))
for how, v in (('outline', area), ('area_ored', [float(p['area_ored']) for p in P]), ('area_ored ha', [float(p['area_ored']) * 1e4 for p in P])):
    s = [p for p, a in zip(P, v) if a < 900]; o4 = [p for p in s if p['max_stream_order'] >= 4]; print('below 900 by', how, len(s), 'order 4 or more', len(o4), 'not on a drainage line', sum(not p['on_drainage_line'] for p in o4), 'at 899 to 901:', sum(899 <= a <= 901 for a in v))
print('all bodies, order 4 or more:', sum(p['max_stream_order'] >= 4 for p in P), 'not on a line', sum(p['max_stream_order'] >= 4 and not p['on_drainage_line'] for p in P), 'order 0 or less:', sum(p['max_stream_order'] <= 0 for p in P), 'above 900 with 0:', sum(p['max_stream_order'] <= 0 and a >= 900 for p, a in zip(P, area)), 'catchment 0', sum(p['max_catchment_area'] == 0 for p in P))
# villages
def pairs(m): return ask([[5, m, 1, *num(o), len(OV), *(w for i, v in enumerate(OV) for w in [1, 0x4e00 + i, *num(v)]), -1] for o in OW[:0]])
SV = [shape(f['geometry']).buffer(0) for f in vil]; SW = [shape(f['geometry']).buffer(0) for f in wb]; T = STRtree([shape(f['geometry']) for f in vil]); T2 = STRtree(SV)
near = [sorted(int(j) for j in T.query(shape(f['geometry']).buffer(1e-6))) for f in wb]; res = {}
for m, n in ((0, 'touch'), (1, 'area')):
    a = ask([[5, m, 1, *num(o), len(l), *(w for j in l for w in [1, 0x4e00 + j, *num(OV[j])]), -1] for o, l in zip(OW, near)]); got = []
    for x in a: t = x[2:2 + x[1]]; got.append([c - 0x4e00 for c in t if c >= 0x4e00])
    res[n] = got
ID = [f['properties']['vill_ID'] for f in vil]; NA = [f['properties']['vill_name'] for f in vil]
print('touch and area meet the same villages for', sum(a == b for a, b in zip(res['touch'], res['area'])), 'bodies of', len(wb))
small = [i for i in range(len(wb)) if any(SW[i].intersection(SV[j]).area < .01 * SW[i].area for j in res['touch'][i])]; print('bodies with less than 1% in some village', len(small), 'of these, touch = area for', sum(res['touch'][i] == res['area'][i] for i in small), '; the same, by villages with a number: ', sum(any(SW[i].intersection(__import__('shapely').unary_union([SV[j] for j in res['touch'][i] if ID[j] == k])).area < .01 * SW[i].area for k in {ID[j] for j in res['touch'][i]}) for i in range(len(wb))))
town = collections.Counter(ID); big = [k for k, c in town.items() if c > 2 and k]; print('numbers with more than two lines', {k: (town[k], len({NA[j] for j in range(len(vil)) if ID[j] == k})) for k in big}, 'lines with number 0:', town[0], 'names there', len({NA[j] for j in range(len(vil)) if ID[j] == 0}), 'blank names', sum(not n for n in NA), 'numbers', len(town))
for k in big:
    ins = [i for i in range(len(wb)) if any(ID[j] == k for j in res['touch'][i])]; print('bodies in it', len(ins), 'lines met', collections.Counter(len(res['touch'][i]) for i in ins), 'published count', collections.Counter(P[i]['intersecting_villages_count'] for i in ins), 'villages by number', collections.Counter(len({ID[j] for j in res['touch'][i]}) for i in ins))
c = collections.Counter()
for i in range(len(wb)):
    l = res['touch'][i]; lines, names, nums = len(l), len({NA[j] for j in l if NA[j]}), len({ID[j] for j in l if ID[j]}) + sum(ID[j] == 0 for j in l); pub = P[i]['intersecting_villages_count']
    c['published = names'] += pub == names; c['names = villages by number'] += names == nums; c['lines = villages by number'] += lines == nums; c['fewer names than numbers'] += names < nums; c['more lines than numbers'] += lines > nums; c['only lines with number 0'] += bool(l) and all(ID[j] == 0 for j in l); c['some line with number 0'] += any(ID[j] == 0 for j in l); c['no village'] += not l
print(dict(c)); print('names used by more than one number:', sum(len({ID[j] for j in range(len(vil)) if NA[j] == n and ID[j]}) > 1 for n in set(NA)))
# watersheds of a body
u = collections.Counter(len(p['mws_uid_list'].split(',')) if ',' in p['mws_uid_list'] else p['mws_uid_list'].count('_') for p in P); print('watersheds in the key', u)
# census
m = [i for i, p in enumerate(P) if p['census_id'] not in (None, '', 'NA')]; sp = [P[i]['water_spread_area_of_water_body'] for i in m]; z = [i for i in m if P[i]['water_spread_area_of_water_body'] not in (None, '', 'NA') and float(P[i]['water_spread_area_of_water_body']) == 0]
print('matched', len(m), 'spread 0:', len(z), 'missing', sum(s in (None, '') for s in sp), 'different census ids', len({P[i]['census_id'] for i in m}), 'of the zeros with a stored capacity and a depth', sum(all(P[i][k] not in (None, '', 'NA') and float(P[i][k]) > 0 for k in ('storage_capacity_water_body_original', 'max_depth_water_body_fully_filled')) for i in z))
r = sorted((float(P[i]['water_spread_area_of_water_body']) * 1e4 / area[i]) for i in m if P[i]['water_spread_area_of_water_body'] not in (None, '', 'NA') and i not in z); print('spread (ha) over outline: median %.2f, below 1/2: %d, above 2: %d, above 10: %d of %d' % (r[len(r) // 2], sum(x < .5 for x in r), sum(x > 2 for x in r), sum(x > 10 for x in r), len(r)))
