"""Files that do not belong together have to stop the runner. A watershed without a pixel must not, and
its crop and runoff figures have to be missing.
Usage: refusals.py RUN. Needs numpy."""
import importlib.util, json, pathlib, subprocess, sys, tempfile; sys.dont_write_bytecode = True
# ../join has a random_cases.py too, so the one of this folder is loaded by its path.
spec = importlib.util.spec_from_file_location('whole_cases', pathlib.Path(__file__).resolve().parent / 'random_cases.py')
cases = importlib.util.module_from_spec(spec); spec.loader.exec_module(cases)

def years(d, f):
    p = json.loads((d/'px.json').read_text()); p['years'] = f(p['years']); (d/'px.json').write_text(json.dumps(p, separators=(',', ':')))
def cut(name, n):
    return lambda d: (d/name).write_bytes((d/name).read_bytes()[:-n])
def longer(name, n):
    return lambda d: (d/name).write_bytes((d/name).read_bytes() + bytes(n))
def other(d):
    m = json.loads((d/'manifest.json').read_text()); m['watersheds'][0] = 'other'; (d/'manifest.json').write_text(json.dumps(m))
def empty(d):
    """One more watershed, last in order, that has no pixel."""
    p = json.loads((d/'px.json').read_text()); m = json.loads((d/'manifest.json').read_text()); Z = len(m['watersheds'])
    p['windows'].append({'uid': 'zzz', 'row': 0, 'col': 0, 'width': 0, 'at': (d/'px.bin').stat().st_size, 'ground': []}); m['watersheds'].append('zzz')
    (d/'px.json').write_text(json.dumps(p, separators=(',', ':'))); (d/'manifest.json').write_text(json.dumps(m))
    for name in ('rain_day', 'et_fortnight'):
        b = (d/f'{name}.bin').read_bytes(); (d/f'{name}.bin').write_bytes(b + b[-(len(b)//Z):])
    for name in ('week_rain', 'week_normal', 'spi', 'spi_known', 'vci', 'mai', 'onset_week'):
        a = cases.np.fromfile(d/f'{name}.bin', '<i4').reshape(-1, Z); cases.np.hstack([a, a[:, -1:]]).tofile(d/f'{name}.bin')

STOP = {'years backwards': lambda d: years(d, lambda y: y[::-1]), 'a year twice': lambda d: years(d, lambda y: [y[0], *y[:-1]]),
        'years from 2018': lambda d: years(d, lambda y: [v + 1 for v in y]), 'another watershed': other,
        'layers too short': cut('layers.bin', 1), 'layers too long': longer('layers.bin', 1),
        'rain too long': longer('rain_day.bin', 4), 'evapotranspiration too long': longer('et_fortnight.bin', 4),
        'weather too short': cut('week_rain.bin', 4)}
def run(change):
    with tempfile.TemporaryDirectory() as t:
        d = pathlib.Path(t); cases.base.make(d, 3, 8); cases.pixels(d, 3, len(cases.np.fromfile(d/'unit_start.bin', '<i4')) - 1, 8); change(d)
        r = subprocess.run([sys.argv[1], d/'px', d/'layers', d, '1', d/'out.json'], capture_output=True, text=True)
        return r, json.loads((d/'out.json').read_text()) if r.returncode == 0 else None
if __name__ == '__main__':
    r, plain = run(lambda d: None); assert plain and all(v['ok'] for v in plain.values()), r.stderr
    wrong = 0
    for name, change in STOP.items():
        r, _ = run(change); ok = r.returncode != 0; wrong += not ok; print('stopped ' if ok else 'ACCEPTED', name, '|', r.stderr.strip()[-90:])
    r, out = run(empty); z = out.pop('zzz') if out else {'crops': [[0]]}
    ok = out == plain and all(v == -1 for f in z['crops'] for v in f) and all(z[k]['ok'] and all(v == -1 for v in z[k]['daily']) for k in ('on', 'off'))
    wrong += not ok; print('right' if ok else 'WRONG', 'a watershed without a pixel has no crop or runoff figure, and the others stay the same', r.stderr.strip()[-120:]); sys.exit(wrong > 0)
