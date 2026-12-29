"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. A count and the number of a section often have
no other value that alone makes a question, so these (the first list) have only to change the line. QUIET says which other numbers do not show, and why the
rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import Reader, merge, pixels, places, records, remain, repair, section2, section3, section4, section5, section6, section7
SECTIONS = {2: section2, 3: section3, 4: section4, 5: section5, 6: section6, 7: section7}
box = lambda a, b, c, d: [(a, b), (c, b), (c, d), (a, d)]; T, M, K = 10 ** 12, 10 ** 10, 10 ** 8; up = lambda u, r: [(x * u, y * u) for x, y in r]; far = lambda x: [(x * T, 0), (x * T + T, 0), (x * T, T)]
tri = lambda a, b, c: [(a, b), (a + 4 * c, b), (a, b + 4 * c)]; spots = lambda *l: [[[[p]]] for p in l]
ROWS = [[1, 2, 6], [9, 4, 7], [5, None, 8]]; BODY = [[up(M, box(0, 0, 60, 60))]]; SECOND = (10 * M, 60 * M, 20 * M, 25 * M, [[-7, -3, 4]]); point = lambda x, y, size, *v: (x, y, K, K, size, list(v))
SHED, TOWN = tri(0, 0, T), tri(20 * T, 0, T)
BASES = {
 'repair': repair('side', K, K + 7, [[up(T, box(0, 0, 2, 2)), up(T, box(1, 0, 3, 2))], [up(T, box(2, 0, 4, 2))]], [(3 * T, T), (7 * T // 2, T)]),
 'remain': remain('column', 40, [(50, 60), (40, 30), (70, None)]), 'remain, drawn': remain('drawn', 40, [(50, 60), (None, 5)]), 'remain, each': remain('each', 40, [(50, None), (41, 30)]),
 'pixels': pixels('centre', K, K, 7, 15_000, 8, BODY, (0, 90 * M, 30 * M, 30 * M, ROWS), SECOND), 'pixels, touched': pixels('touched', K, K, 7, 15_000, 8, BODY, (0, 90 * M, 30 * M, 30 * M, ROWS), SECOND),
 'places': places('touch', spots(*SHED, *TOWN), [('ab', [[SHED]])], [('Tara', [[TOWN]]), (None, [[SHED]]), ('q"', [[TOWN]])]),
 'records': records('zero', 'first', 0, ['a', 'uid'], ['uid', 'b', 'a'], [([[SHED]], 100, ['x', 'y']), ([[TOWN]], 2000, [None, 'z'])], [point(*p, 1900, '7', 'v', None) for p in SHED + TOWN]),
 'records, reach': records('only', 'closest', 15_000, ['a', 'uid'], ['uid', 'b', 'a'], [([[[(0, 0)]]], 100, ['x', 'y']), ([[[(40 * M, 0)]]], 2000, ['w', 'z'])], [point(9 * M, 12 * M, 90, '7', 'v', 's'), point(49 * M, 12 * M, 2010, '8', 'm', 'w'), point(31 * M, 12 * M, None, '9', 'u', 't')]),
 'records, sizes': records('only', 'closest', 15_000, ['a'], ['b'], [([[[(0, 0)]]], 100, ['x']), ([[[(1, 0)]]], 200, ['w'])], [point(0, 0, 149, 'v'), point(0, 0, 152, 'u'), point(0, 0, None, 't')]),
 'merge': merge('area', 'each', [[[up(T, box(0, 0, 4, 4))]], [[up(T, box(5, 0, 9, 4))]]], [[[up(T, box(3, 1, 6, 2))]], [[up(T, box(-2, 0, 0, 1))]], [[far(30)]]]),
}
OUT, UID, SIZE, SCALE, OWN = 'of a pixel that is not taken', 'in the column uid of the census', 'it is the only candidate, or the place decides', 'the point is on the body', 'the census has a value for this column'
QUIET = {'remain, drawn': {7: 'drawn knows no stored area', 10: 'drawn knows no stored area'}, 'pixels': {29: OUT},
 'pixels, touched': {i: 'touched knows no scale, no area and no margin' for i in (2, 3, 4, 5, 6)} | {i: OUT for i in (25, 27, 29, 36, 42)} | {46: 'the pixels begin at the north side of the body and enter it, however high they are'},
 'records': {i: SIZE for i in (1, 2, 21, 36)} | {i + 12 * k: why for k in range(6) for i, why in {53: SCALE, 54: SCALE, 56: SIZE, 59: UID}.items()} | {i: 'this point is not kept' for i in (73, 85, 109, 121)},
 'records, reach': {i: SIZE for i in (1, 2, 21, 32, 49, 62)} | {24: OWN, 35: OWN, 52: UID, 65: UID} | {i: 'this point is not kept' for i in (77, 79, 81)},
 'records, sizes': {2: 'the closest is the first too', **{i: SCALE for i in (32, 33, 41, 42)}, **{i: 'a point without a size chooses none of two' for i in (48, 49, 50, 51, 55)}}}
class Counts(Reader):
    """The places of what says how much follows: lengths, whether a number is there, and the -1 of a text that is not."""
    def __init__(self, l): super().__init__(l); self.found = {0}
    def list(self, f): self.found.add(self.i); return super().list(f)
    def maybe(self): self.found.add(self.i); return super().maybe()
    def name(self):
        if self.l[self.i] == -1: self.found.add(self.i)
        return super().name()
def counts(base):
    r = Counts(base); r.one(); SECTIONS[base[0]](r); return r.found
OTHERS = [0, 1, 2, 3, 4, -1, 5, 7, 8, 9, 30, 44, 45, 50, 65, 97, 100, 1000, 1850, 14_000, 60_000, 200_000, -5, 10 ** 7, 5 * 10 ** 7, M, 40 * M, 50 * M, 75 * M, 35 * T // 10, 5 * T // 2, 7 * T, 40 * T, -40 * T, -M * 20, 15 * T // 10]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, v // 2, v * 2, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='shapes-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        for name, base in BASES.items():
            much, quiet = counts(base), QUIET.get(name, {}); every = [(-1, base), *changed(base)]; a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in much else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
    print(f'effects: {numbers} numbers of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
