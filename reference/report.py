"""Generate a self-contained browser view of verified aggregate replay data."""
import csv, json
from pathlib import Path
series={}
with open('replay.csv') as f:
    for row in csv.DictReader(f):
        series.setdefault(row['uid'],[]).append([int(row['year'])]+[float(row[k]) for k in
            ('kharif','non_kharif','double','triple','ever','reported','replay')])
for uid,rows in series.items():
    rows.sort()
    assert len(rows)==9 and all(y[5]>0 for y in rows)
with open('checked-trends.csv') as f:
    check={r['uid']:r for r in csv.DictReader(f)}
assert sorted(check)==sorted(series)
payload=json.dumps([series,check],separators=(',',':')).replace('<','\\u003c')
Path('Chintamani.html').write_text(Path('view.html.in').read_text().replace('__SERIES__',payload))
