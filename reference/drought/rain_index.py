"""Drought weeks that only the rain index (SPI) can explain, in Earth Engine drought layers.

Usage: python rain_index.py LAYER.geojson|LAYER_NAME ...
A week takes its class from the four-week windows that contain it. When all of them had at least normal
rain, neither scanty rain nor a true SPI below -1.5 can trigger drought. Seasons with a dry spell are left out."""
import json, os, re, sys
from published import fetch
total = [0, 0, 0]
for name in sys.argv[1:]:
    rows = [f['properties'] for f in json.load(open(name))['features']] if os.path.exists(name) else fetch(name)[1]
    weeks = drought = wet = 0
    for p in rows:
        for k, v in p.items():
            m = re.fullmatch(r'drlb_(\d{4})', k)
            if not m or v in (None, 'None', '[]') or p.get('drysp_'+m[1]) in (None, 'None'): continue
            if float(p['drysp_'+m[1]]) > 0: continue
            rain = sorted((tuple(map(int, r.group(1).split('-'))), float(x)) for c, x in p.items()
                          if (r := re.fullmatch(r'rd(\d+-\d+-\d+)', c)) and x not in (None, 'None')
                          and (int(r.group(1).split('-')[0])+2000 if int(r.group(1).split('-')[0]) < 100 else int(r.group(1).split('-')[0])) == int(m[1]))
            labels = json.loads(v)
            if len(rain) != len(labels): continue
            for i, x in enumerate(labels):
                if min(d for _, d in rain[max(0, i-3):i+1]) >= 0: weeks += 1; drought += x > 0
                wet += x > 0
    print(f'{os.path.basename(name)}: {drought} of {weeks} weeks with at least normal rain are drought; {wet} drought weeks in all')
    total = [a+b for a, b in zip(total, (drought, weeks, wet))]
print(f'all: {total[0]} of {total[1]} weeks with at least normal rain are drought; {total[2]} drought weeks in all')
