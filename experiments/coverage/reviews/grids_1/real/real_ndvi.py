"""Section 8 on a real series. REAL: NDVI of cropped and of tree land each fortnight, 2017 to 2025, for the 114 watersheds of Chintamani (layer ndvi_timeseries, already filled by CoRE Stack). ASSUMED: which dates clouds take: all of a set of months."""
import os
import json, pathlib, subprocess, statistics as st, datetime as dt
H = pathlib.Path(os.environ['OUT']); RUN = H/'work/prog/grids'; T = H/'real'; P = os.environ['REPO']+'/native/build/pipelines/B/ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_%s.json'
def ask(series, first, last, drop, weight):
    l = []
    for s in series: l.append(' '.join(map(str, [8, 1, first, last, len(drop), *drop, len(s), *(w for d, v in s for w in (d, 1, v, 1, weight(d)))])))
    (T/'nin').write_text('\n'.join(l)+'\n'); subprocess.run([str(RUN), str(T/'nin'), str(T/'nout')], check=True, capture_output=True); out = []
    for s, a in zip(series, (T/'nout').read_text().split('\n')):
        a = list(map(int, a.split())); assert a[0] == 0; k, n = a[-2:]; out.append((a[-3], k, n))
    return out
D = lambda s: dt.date.fromisoformat(s).toordinal() - dt.date(1970, 1, 1).toordinal(); month = lambda d: (dt.date(1970, 1, 1) + dt.timedelta(d)).month
for kind in ('crop', 'tree'):
    F = [f['properties'] for f in json.load(open(P % kind))['features']]; S = [[(D(k), round(v * 10000)) for k, v in sorted(p.items()) if k[:2] == '20' and v is not None] for p in F]
    by = {m: st.mean(v for s in S for d, v in s if month(d) == m)/1e4 for m in range(1, 13)}; print(kind, 'mean by month', {m: round(v, 2) for m, v in by.items()})
    for name, M in (('June to September', {6, 7, 8, 9}), ('July and August', {7, 8}), ('July to October', {7, 8, 9, 10}), ('August to November', {8, 9, 10, 11})):
        up = tot = 0; diff = []; yr = {}
        for y in range(2017, 2025):
            a = ask(S, D(f'{y}-07-01'), D(f'{y+1}-06-30'), [20], lambda d: 80); b = ask(S, D(f'{y}-07-01'), D(f'{y+1}-06-30'), [20], lambda d: 20 if month(d) in M else 80)
            z = [(q[0]-p[0])/1e4 for p, q in zip(a, b)]; diff += z; yr[y] = round(st.mean(z), 3)
        print(f'  without {name}: mean changes by {st.mean(diff):+.3f} (of {st.mean(p[0] for p in a)/1e4:.3f}); greener in {sum(z > 0 for z in diff)/len(diff):.0%} of the years and watersheds; by year {yr}')
