"""Writes pixels for the runner and reads its lines."""
import os, pathlib, subprocess
RUN = pathlib.Path(os.environ.get('WATER_USE_RUN') or pathlib.Path(__file__).resolve().parent.parent / 'build/water_use/run')
M = -10**12
CODE = dict(again=1, land=0, months=1, least=1, season=[7, 8, 9, 10], limit=500_000, dry=1, need=1, blank=1)
ROWS = ('aet', 'pet', 'ndvi', 'sun', 'warm', 'cold', 'damp', 'press')
def numbers(first, years, **given):
    """The numbers of one pixel. A year is a dict with the 8 rows and `kind`."""
    a = CODE | given; row = lambda l: [len(l), *l]
    out = [first, a['again'], a['land'], a['months'], a['least'], a['limit'], a['dry'], a['need'], a['blank'], *row(a['season']), len(years)]
    for y in years:
        for r in ROWS: out += row(y[r])
        out.append(y['kind'])
    return out
def run(pixels, program=RUN):
    """For each list of numbers None for a refusal, or a dict with the results and a dict for each year."""
    r = subprocess.run([program], input='\n'.join(' '.join(map(str, p)) for p in pixels), capture_output=True, text=True)
    assert r.returncode == 0, r.stderr; out = []
    for l in r.stdout.splitlines():
        name, *v = l.split(); v = [int(x) for x in v]
        if name == 'pixel': assert v == [len(out) + 1]; out.append({'years': []})
        elif name == 'refused': out[-1] = None
        elif name == 'year': out[-1]['years'].append({'year': v[0]})
        else: (out[-1]['years'][-1] if out[-1]['years'] else out[-1])[name] = v if name in ('g', 'gpp', 'mai', 'rwdi', 'wue') else v[0]
    assert len(out) == len(pixels); return out
