"""The published layers of Chintamani: example 15 of the rule, and what the rule says of all watersheds.
Needs `build.sh` first and the files in build/pipelines/B. The labels, the areas and the kharif rain are not used."""
import json, pathlib, sys, time
from compare import M, answers, rule, words
from fractions import Fraction as F
from math import floor
base = pathlib.Path(__file__).resolve().parent.parent/'build/pipelines/B'
def layer(name): return {f['properties']['uid']: f['properties'] for p in base.glob(name) for f in json.loads(p.read_text())['features']}
near = lambda text, scale: floor(F(str(text))*scale + F(1, 2))
water, crops, dry = layer('mws_layers*'), layer('crop_intensity*'), layer('drought*')
series = {'crop': layer('ndvi*crop.json'), 'tree': layer('ndvi*tree.json')}
YEARS = range(2017, 2026)

def watershed(uid, ndvi, **arguments):
    w = {y: json.loads(water[uid][f'{y}_{y+1}']) for y in YEARS[:-1]} if uid in water else {}
    year = lambda name: [near(w[y][name], 1000) if y in w else M for y in YEARS]
    dates = sorted(d for d in ndvi.get(uid, {}) if d[:2] == '20'); blank = [M]*9
    onset = [100*m + d for _, m, d in (map(int, dry[uid][f'monsoon_onset_{y}'].split('-')) for y in YEARS)] if uid in dry else blank
    i = dict(n=9, k=len(dates), least=1, drop=0, crit=384145882, level=0, weeks=5, sure=0, peak=0, by=0, dates=20, farmland=M,
             rain=year('Precipitation'), kharif=blank, runoff=year('RunOff'), storage=year('DeltaG'),
             intensity=[near(crops[uid][f'cropping_intensity_{y}'], 10**4) for y in YEARS] if uid in crops else blank, one=blank, two=blank, three=blank,
             labels=[json.loads(dry[uid][f'drought_labels_{y}']) if uid in dry else [] for y in YEARS],
             spell=[int(dry[uid][f'dryspell_length_{y}']) for y in YEARS] if uid in dry else blank, onset=onset,
             ndvi=[near(ndvi[uid][d], 10**6) for d in dates], season=[int(d[:4]) - 2016 - (d[5:7] < '07') for d in dates])
    return {**i, **arguments}

uids = sorted(set(water) | set(crops) | set(series['crop']) | set(series['tree']))
def both(**arguments): return [watershed(u, s, **arguments) for s in series.values() for u in uids]
text = '\n'.join(map(words, both())); start = time.time(); a = answers(text); took = time.time() - start
b = answers('\n'.join(map(words, both(level=1, drop=3, by=1))))
bad = sum(x != rule(w) for r, ws in ((a, both()), (b, both(level=1, drop=3, by=1))) for x, w in zip(r, ws))
first = uids.index('3_3360'); n = len(uids)
want = [dict(rain_mean=796890, rain_trend=0, storage_mean=8259, ground_trend=0, intensity_mean=13260, intensity_slope=21488, intensity_trend=0, drought_category=0, ndvi_mean=338938, ndvi_trend=1, ndvi_slope=39916),
        dict(ground_trend=0, intensity_slope=113775, intensity_trend=0, ndvi_trend=0, ndvi_slope=867125)]
wrong = [(k, v, r[first][k]) for r, e in zip((a, b), want) for k, v in e.items() if r[first][k] != v]
tally = lambda r, k: {t: sum(x[k] == t for x in r[:n]) for t in (1, 0, -1, M)}
print(f'example 15: {wrong or "as in the rule"}'); print(f'{2*n} watersheds took {took:.2f} s, {bad} differ from compare.py')
print('increasing, none, decreasing, missing, for crops')
for name, r, k in (('NDVI by date', a, 'ndvi_trend'), ('NDVI by year', b, 'ndvi_trend'), ('storage, change', a, 'ground_trend'), ('storage, total', b, 'ground_trend'), ('intensity', a, 'intensity_trend'), ('intensity, drop 3', b, 'intensity_trend')):
    print(f'  {name}:', *tally(r, k).values())
sys.exit(bool(wrong) or bool(bad))
