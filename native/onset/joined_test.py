"""The way from the outline to the week of onset, on Chintamani: joined_test.py [PROGRAM]. With a program only
three watersheds are looked at. Needs joined.sh, and sky.bin of native/source/season/prepare.py."""
from data import *
import second
SKY = root / 'native/build/source_season/sky.bin'; PROGRAM = pathlib.Path(sys.argv[1]) if sys.argv[1:] else OUT / 'joined/joined'
def run(days, name, n=1000, sky=SKY):
    p = PROGRAM.parent / f'days_{name}.bin'; p.write_bytes(images(days['rain']) + images(days['stations']) + ints(days['rain_days']) + ints(days['station_days']))
    return subprocess.run([str(PROGRAM), str(sky), str(p), str(n)], capture_output=True, text=True, check=True).stdout.splitlines()
def read(l):
    assert l.count(' | ') == 2, l; return [list(map(int, a.split())) for a in l.split(' | ')]
def weather_rain(a, cells):
    """The rain of the weather in the numbers of sky.bin: [image, cell], 366 images a year from 1981."""
    at = next(i for i in np.flatnonzero(a == 1981) if a[i + 1] == 45 * 366 and a[i + 2] == cells); n = 45 * 366
    return a[at + 2:at + 2 + n * (cells + 1)].reshape(n, cells + 1)[:, 1:]
if __name__ == '__main__':
    r, cells, D = chintamani(); week = np.array(D.onset_week).T; m = 3 if sys.argv[1:] else 114; lines = run(r, 'real', m); assert len(lines) == m
    for l, w, c in zip(lines, week, cells): assert read(l) == [list(w), [1] * 9, list(c)]
    print(m, 'watersheds: the weeks and the', sum(map(len, cells[:m])), 'rain cells are those of reference/inputs')
    # Rain is taken away in both records. In 2017 there is none from 7 May on, and in 2018 only in one cell of the margin that
    # nothing but the boxes of the last column have.
    sky = np.fromfile(SKY, '<i4'); w = weather_rain(sky, 88); x = {**r, 'rain': [a.copy() for a in r['rain']]}
    for y in 2017, 2018:
        first = dt.date(y, 5, 7).timetuple().tm_yday - 1; k = 366 * (y - 1981) + first; w[k:k + 117] = 0
        for d in range(117):
            a = x['rain'][117 * (y - 1981) + d]; a[:] = 0
            if y == 2018: a.reshape(31, 28)[10, 27] = 220_500
    p = PROGRAM.parent / 'sky_dry.bin'; sky.tofile(p); last = [i for i, c in enumerate(cells) if (c % 8 == 7).any() and (c % 8 != 7).any()]; n = min(last[0] + 1, 114)
    got = [read(l) for l in run(x, 'dry', n, p)]; p.unlink(); want = second.watersheds(x, cells[:n])
    assert len(got) == n
    for g, s in zip(got, want): assert g[:2] == [[q['week'] for q in s], [q['mark'] for q in s]], (g, s)
    marks = {q for g in got for q in g[1]}; assert marks == {1, 2, 3}, marks; print(n, 'watersheds with less rain: the marks 1, 2 and 3, as second.py')
    # Mistakes in the record for the onset that are seen, and three that are not.
    def changed(f): x = {k: ([a.copy() for a in r[k]] if k in ('rain', 'stations') else list(r[k])) for k in ('rain', 'stations', 'rain_days', 'station_days')}; f(x); return x
    at = 28 * 10 + 10
    def add(year, day, place): return lambda x: x['rain'][117 * (year - 1981) + day].__setitem__(place, x['rain'][117 * (year - 1981) + day][place] + 1)
    def turn(*keys, by): return lambda x: x.update({k: x[k][by:] + x[k][:by] for k in keys})
    def west(x): x['rain'] = [np.roll(a, 1) for a in x['rain']]
    def gap(x): x['stations'][5][3] = -1
    def short(x): x['stations'].pop()
    for name, f, want in (('a cell on 26 August 2025', add(2025, 111, at), 'other rain'), ('a cell on 7 May 1981', add(1981, 0, at), 'other rain'), ('a cell on 10 June 1990', add(1990, 34, at + 7), 'other rain'),
                          ('a cell of the last row in 2016', add(2016, 3, 28 * 20 + 17), 'other rain'),
                          ('a day later', turn('rain', by=1), 'other rain'), ('a year later', turn('rain', by=117), 'other rain'), ('a column', west, 'other rain'),
                          ('a year later, with its days', turn('rain', 'rain_days', by=117), 'other rain'), ('stations a year later, with their days', turn('stations', 'station_days', by=117), 'dates'),
                          ('stations a day later, with their days', turn('stations', 'station_days', by=1), 'dates'), ('a station without a number', gap, 'values'), ('a day less', short, 'images'),
                          ('a cell of the margin', add(2025, 100, 0), None), ('a cell on 27 August', add(2025, 112, at), None)):
        got = run(changed(f), 'changed', 1); assert got == ([want] if want else lines[:1]), (name, got); print(f'{name}:', want or 'not seen')
    # The record names the right days, and has other rain in them.
    got = [read(l)[0] for l in run(changed(turn('stations', by=117)), 'changed', 3)]; assert got != [read(l)[0] for l in lines[:3]]; print('stations of the next year under the days of this one: not seen, and other weeks', got[0])
