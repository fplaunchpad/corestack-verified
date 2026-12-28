"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer, and in section 2 one
in which more figures are missing is none either. For the numbers in the last set of a question, such as how
many corners follow, no other value makes an accepted question, so these have only to change the line. Each question lists the other numbers that do
not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
from examples import rect, area, K
tri = area([(0, 0), (90 * K, 10 * K), (20 * K, 80 * K)])
stream = m.streams(10 ** 8 + 7, 10 ** 8 - 9, 10 ** 11, 1, tri, [(1, [[(-5 * K, 20 * K), (50 * K, 31 * K), (120 * K, 40 * K)]]), (12, [[(10 * K, 10 * K), (30 * K, 90 * K)]])])
# 2 kx ky area times total | 1 part, 1 ring, 3 corners (6 numbers) | 2 lines | order, parts, corners, 6 numbers | order, parts, corners, 4 numbers
raster = m.raster(10, 1, 0, [(5, area([(0, 0), (47, 3), (21, 52)])), (6, area([(31, 8), (62, 25), (33, 66)]))])
rock = m.rock(0, 1, 1, 'b of', 'a a', 'c', [('b', 'a of og nf', 'c', 500), ('b a', 'xb', 'c', 1200)], [1, 2])
yields = m.yields(1, ['1-2%', '-'])
BASES = {
 'streams': (stream, {}, {0, 5, 6, 7, 8, 15, 17, 18, 26, 27}),
 'raster': (raster, {}, {0, 4, 5, 7, 8, 9, 17, 18, 19}),
 'rock': (rock, {**{i: 'words that the rock does not have, or that skip leaves out' for i in range(21, 29)}, 38: 'the end of a longer word, and only words count'}, {0, 4, 9, 13, 15, 16, 18, 29, 32, 36, 42}),
 'yields': (yields, {}, {0, 2, 3, 4, 5, 6, 7, 8, 9}),
}
OTHERS = [0, 1, 2, 3, 5, -1, 11, 12, 48, 50, 53, 97, 98, 99, 65, 32, 100, 999, 1000, 1500, 1501, 10 ** 7, 10 ** 9, 5 * K, 33 * K, 77 * K, -40 * K]
def changed(base):
    """For a map only small values, as a far corner gives too many pixels."""
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
            if w != v and (base[0] != 3 or w <= 1000): yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='recharge-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        for name, (base, quiet, fixed) in BASES.items():
            every = [(-1, base), *changed(base)]; a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0' and (name != 'streams' or r.split().count('-1') <= first.split().count('-1'))}
            got = {i for i in range(len(base)) if i not in (moved if i in fixed else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {[(i, base[i]) for i in sorted(got - set(quiet))]}; listed, and with an effect: {sorted(set(quiet) - got)}')
        def quiet(name, answer, base, tries, want, sizes=()):
            nonlocal bad, numbers
            first = answer(base); numbers += len(base)
            def shows(i, w): r = answer(base[:i] + [w] + base[i + 1:]); return r != first and (i in sizes or not isinstance(r, int))
            got = {i for i in range(len(base)) if not any(shows(i, w) for w in tries if w != base[i])}
            if isinstance(first, int) or got != want: bad += 1; print(f'{name}: no effect {sorted(got)}, listed {sorted(want)}')
        def ask(mode, data): a.write_bytes(data); r = subprocess.run([run, mode, a, b], capture_output=True); return int(r.stdout) if r.returncode else b.read_bytes()
        # Section 5: the mark, lo, hi, and per pixel density, region, lineament, rock. Of the pixels one sets the lowest density and one the highest.
        flat = lambda l: [v for p in l for v in p]; four = lambda l: [l[i:i + 4] for i in range(0, len(l), 4)]
        file = lambda l: struct.pack('<4q', *l[:3], (len(l) - 3) // 4) + b''.join(struct.pack('<q3B', *p) for p in four(l[3:]))
        pixels = flat([(0, 1, 0, 2), (500, 1, 0, 2), (1000, 1, 0, 2)]); tries = [0, 1, 2, 3, 400, 700, 2000, -50]
        def five(l):
            try: return ask('potential', file(l))
            except struct.error: return -1  # a mark that is no byte
        quiet('potential, own', five, [0, 0, 0, *pixels], tries, {1, 2}); quiet('potential, given', five, [1, 0, 3000, *pixels], tries, set())
        # Section 6: the gap, the top, and per pixel region, potential, n, d.
        file6 = lambda l: struct.pack('<4q', l[0], l[1], l[2], (len(l) - 3) // 4) + b''.join(bytes(p[:2]) + p[2].to_bytes(16, 'little') + p[3].to_bytes(16, 'little') for p in four(l[3:]))
        def six(l):
            try: return ask('clart', file6(l))
            except (ValueError, OverflowError): return -1
        slopes = flat([(1, 1, 9, 1), (1, 3, 5, 10), (1, 2, 1, 100)]); tries = [0, 1, 2, 3, 4, 9, 50, 10 ** 6]
        quiet('clart, own', six, [0, 0, 0, *slopes], tries, {2}); quiet('clart, given', six, [0, 1, 40_000, *flat([(1, 1, 9, 1), (1, 3, 8, 10), (1, 2, 1, 100)])], tries, set())
        # Heights: the sizes, east, south, heights.
        file7 = lambda l: struct.pack('<12q9i', *l); base = [3, 3, 3, 3, 3, 3, *[1000, 2000, 3000], *[1500, 2500, 3500], 0, 7, 19, 40, 90, 200, 3, 300, 1000]
        quiet('heights', lambda l: ask('heights', file7(l)), base, [1, 2, 3, 4, 1001, 5000, -10 ** 6], set(), range(6))
    print(f'effects: {numbers} numbers of {len(BASES) + 5} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
