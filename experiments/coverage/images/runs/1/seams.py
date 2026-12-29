"""The published NDVI series of Chintamani at the dates where one year of the calculation ends and the next one begins."""
import json, pathlib, re, statistics as s
D = pathlib.Path(__file__).resolve().parents[5] / 'native/build/pipelines/B'
for kind in ('crop', 'tree'):
    rows = [f['properties'] for f in json.loads((D / f'ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_{kind}.json').read_text())['features']]
    # the properties of a watershed: a number for each date, in the name
    keys = sorted(k for k in rows[0] if re.search(r'\d{4}-\d\d-\d\d', k)); print(kind, len(rows), 'watersheds,', len(keys), 'dates,', keys[0], 'to', keys[-1])
    val = lambda r, k: None if r[k] is None else float(r[k]); same = {}
    for i in range(1, len(keys)):
        p = [(val(r, keys[i - 1]), val(r, keys[i])) for r in rows]; p = [(a, b) for a, b in p if a is not None and b is not None]; same[i] = (sum(abs(a - b) < 1e-9 for a, b in p), s.median(abs(a - b) for a, b in p), len(p))
    seam = [i for i in same if i % 26 == 0]; rest = [i for i in same if i % 26]
    print(' seams', [(keys[i], same[i][0], round(same[i][1], 4)) for i in seam]); print(' median change at a seam', round(s.median(same[i][1] for i in seam), 4), 'elsewhere', round(s.median(same[i][1] for i in rest), 4), 'and after a seam', round(s.median(same[i + 1][1] for i in seam if i + 1 in same), 4), '| equal to the date before, of all watersheds: seams', sum(same[i][0] for i in seam), 'elsewhere', sum(same[i][0] for i in rest), 'in', len(rest), 'dates')
