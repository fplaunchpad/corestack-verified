"""The file that run.ml reads, what it prints, and the inputs of Chintamani from native/build/inputs/raw."""
import contextlib, datetime as dt, io, pathlib, subprocess, sys, numpy as np
sys.dont_write_bytecode = True   # nothing is written beside files that are only read
here = pathlib.Path(__file__).resolve().parent; root = here.parents[1]; OUT = root / 'native/build/onset'
FIELDS = 'year', 'kerala', 'day', 'week', 'mark', 'on', 'on_dry', 'dry'
RAIN, BOTH, FALLBACK = 1, 2, 3
YEARS, PLACE, IMAGES, VALUES, PIXELS, KERALA, DATES = range(1, 8)

def i32(*a): return np.array(a, '<i4').tobytes()
def ints(a): return i32(len(a)) + np.asarray(a, '<i4').tobytes()
def images(m): return i32(len(m)) + b''.join(map(ints, m))
def record(r):
    """`rain` has a row of numbers for each day of each year, and so has `stations`.
    `rain_days` and `station_days` name the day of each row, 1,000 times the year and the day of the year."""
    return i32(1, *r['part'], r['last'], r['first_season']) + images(r['rain']) + images(r['stations']) + ints(r['rain_days']) + ints(r['station_days']) + ints([])
def answers(tasks, name='made_up', program=OUT / 'run', folder=OUT):
    """`tasks`: pairs of a record and a list of watersheds, each the rain cells of its pixels. For each a condition or a list of seasons."""
    path = folder / f'{name}.bin'; path.write_bytes(b''.join(record(r) + b''.join(i32(2) + ints(c) for c in cells) for r, cells in tasks))
    out = []
    for l in subprocess.run([str(program), str(path)], capture_output=True, text=True, check=True).stdout.splitlines():
        k, *v = map(int, l.split()); out.append(k if k else [dict(zip(FIELDS, v[j:j + 8])) for j in range(0, len(v), 8)])
    return out

def chintamani():
    """The record, the watersheds, and the module drought of reference/inputs."""
    sys.path[:0] = [str(root / 'reference/inputs')]; sys.dont_write_bytecode = True
    with contextlib.redirect_stdout(io.StringIO()): import drought as D
    rain, stations, days = [], [], []
    for y in range(1981, 2026):
        r = D.onset_raw[y]; names = sorted(r['daily']); assert len(names) == 117
        rain += [np.array(r['daily'][n]).ravel() for n in names]
        days += [1000 * y + dt.date(y, 5, 7).timetuple().tm_yday + int(n[1:]) for n in names]   # the year of the file, and the number of the band
        stations += list(np.array([q[1:] for q in sorted(r['kerala'])]).T)
    return dict(part=(D.q0, D.k0, D.qh, D.kw), last=2025, first_season=2017, rain=rain, stations=stations, rain_days=days, station_days=days), [D.cell.ravel()[o] for o in D.OF], D
