"""The way from the outline to the week of onset, on Chintamani: joined_test.py [PROGRAM]. With a program only
three watersheds are looked at. Needs joined.sh, and sky.bin of native/source/season/prepare.py."""
from data import *
def run(days, name, n=1000, program=sys.argv[1] if sys.argv[1:] else OUT / 'joined/joined'):
    p = pathlib.Path(program).parent / f'days_{name}.bin'; p.write_bytes(images(days['rain']) + images(days['stations']))
    return subprocess.run([str(program), str(root / 'native/build/source_season/sky.bin'), str(p), str(n)], capture_output=True, text=True, check=True).stdout.splitlines()
if __name__ == '__main__':
    r, cells, D = chintamani(); m = 3 if sys.argv[1:] else 114; lines = run(r, 'real', m); week = np.array(D.onset_week).T; assert len(lines) == m
    for l, w, c in zip(lines, week, cells):
        assert ' | ' in l, l; a, m_, b = l.split(' | '); assert m_.split() == ['1'] * 9; assert list(map(int, a.split())) == list(w) and list(map(int, b.split())) == list(c)
    print(m, 'watersheds: the weeks and the', sum(map(len, cells[:m])), 'rain cells are those of reference/inputs')
    # Mistakes in the record for the onset that the rain of the weather shows, and two that it cannot.
    def changed(f): x = {k: [a.copy() for a in r[k]] for k in ('rain', 'stations')}; f(x); return x
    at = 28 * 10 + 10
    def cell(x): x['rain'][44 * 117 + 111][at] += 1
    def late(x): x['rain'][44 * 117 + 112][at] += 1
    def margin(x): x['rain'][44 * 117 + 116][0] += 1
    def day(x): x['rain'] = x['rain'][1:] + x['rain'][:1]
    def year(x): x['rain'] = x['rain'][117:] + x['rain'][:117]
    def west(x): x['rain'] = [np.roll(a, 1) for a in x['rain']]
    def gap(x): x['stations'][5][3] = -1
    def short(x): x['stations'].pop()
    for f, want in (cell, 'other rain'), (day, 'other rain'), (year, 'other rain'), (west, 'other rain'), (gap, 'values'), (short, 'images'), (margin, None), (late, None):
        got = run(changed(f), 'changed', 3); assert got == ([want] * 3 if want else lines[:3]), (f.__name__, got); print(f.__name__, want or 'not seen')
