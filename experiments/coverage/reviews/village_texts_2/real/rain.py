"""Points 3, 4, 5 of section 17 and the choice `put` of section 4, from the published fortnights. rain.py ROOT PROGRAM. Values are in thousandths of a mm (um)."""
import array, datetime as d, sys, subprocess, os, pathlib
root, prog = sys.argv[1:]; T = pathlib.Path(os.environ['TMPDIR']); a = array.array('i', open(root + '/native/build/inputs/published_fortnight.bin', 'rb').read()); assert len(a) == 114 * 234 * 5
P = [d.date(2017, 7, 1) + d.timedelta(14 * i) for i in range(234)]; rain = lambda w, i, k=0: a[(w * 234 + i) * 5 + k]
def season(y, s): return ((d.date(y, 7, 1), d.date(y, 11, 1)), (d.date(y, 11, 1), d.date(y + 1, 3, 1)), (d.date(y + 1, 3, 1), d.date(y + 1, 7, 1)))[s]
lines = []
for w in range(114):
    for put in (0, 1): lines.append(' '.join(map(str, ['4 2017 2026', put, '0 1 1 234', *(v for i, p in enumerate(P) for v in (p.year, p.month, p.day, 14, rain(w, i))), '0 0'])))
(T / 'r.in').write_text('\n'.join(lines) + '\n'); subprocess.run([prog, T / 'r.in', T / 'r.out'], check=True, stdout=subprocess.DEVNULL); R = [list(map(int, l.split()))[1:] for l in (T / 'r.out').read_text().splitlines()]
for s, name in enumerate(('kharif', 'rabi', 'zaid')):
    for y in range(2017, 2027):
        f, b = season(y, s); st = [i for i, p in enumerate(P) if f <= p < b]; mean = lambda g: sum(g(w) for w in range(114)) / 114 / 1000
        da = [(i, max(0, (min(p + d.timedelta(14), b) - max(p, f)).days)) for i, p in enumerate(P)]; o = ((y - 2017) * 3 + s) * 6
        prg = [sum(R[2 * w + put][o] for w in range(114)) / 114 / 1000 for put in (0, 1)] if all(R[2 * w][o + 1] == 0 for w in range(114)) else None
        print(name, y, 'k', len(st), 'days', sum(c for _, c in da), 'of', (b - f).days, 'start %.0f days %.0f mm' % (mean(lambda w: sum(rain(w, i) for i in st)), mean(lambda w: sum(rain(w, i) * c / 14 for i, c in da))), 'program', prg and '%.0f %.0f' % tuple(prg))
