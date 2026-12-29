"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. A count and the number of a section often have
no other value that alone makes a question, so these (the first list) have only to change the line. QUIET says which other numbers do not show, and why the
rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import E15, SECTIONS, Reader, box, crops, dry, fires, green, grid, pixel, profile, slope, soil, tables, years
_ = None; FIRST = (['a', 'b'], [('k', ['5', 'x']), ('l', ['7', _]), (_, ['1', 'z'])]); SECOND = (['c', 'a'], [('l', ['1', '8']), ('k', ['9', '5'])])
BASES = {
 'grid, whole': grid('whole', 'keep', 10, 300, [[box(0, 0, 25, 14), box(12, 3, 16, 9)], [[(27, 0), (39, 5), (27, 11)]]]), 'grid, parts and fill': grid('parts', 'fill', 10, 300, [[box(0, 0, 25, 14)], [[(27, 0), (39, 5), (27, 11)]]]), 'grid, a filled hole': grid('whole', 'fill', 10, 300, [[box(0, 0, 25, 14), box(12, 3, 16, 9)]]),
 'crops': crops(400, [8, 9], [[8, 6, _], [9, 9]]), 'tables': tables('left', 'refuse', 'last', FIRST, [SECOND, _]), 'tables, inner': tables('inner', 'all', 'first', FIRST, [SECOND, (['d'], [('k', ['1']), ('k', ['2'])])]), 'pixel': pixel(3 * 10 ** 10, 10 ** 9, 2 * 10 ** 9, -3 * 10 ** 10),
 'years': years('skip', 'middle', 4, [[8, 6, 6, 8], [_, 7, _, 9]]), 'years, vote': years('vote', 'late', 2, [[8, _], [9, 9]]), 'soil': soil([8, 9], [280, _, 300], [8, 9, _]), 'green': green('without', 10, 40, [20, 50], [(10, 2000, 100), (20, 3000, 20), (30, _, 80), (40, 6001, 60)]), 'green, with': green('with', 10, 40, [], [(10, 2000, _), (40, 6001, 60)]),
 'fires': fires(21, 1000, [(600_000, 800, 800, 2), (10 ** 6, 5, 7, 9), (500_000, _, _, _)]), 'fires, few days': fires(3, 5000, [(600_000, 800, 800, 2), (10 ** 6, 5, 900, 3)]), 'profile': profile('5.5-7, >9, <-1'), 'dry': dry(7500), 'slope': slope((2, 7)),
}
MARK, SIGN = 'another number here makes the line no question', 'another character here gives a refusal'
QUIET = {'grid, parts and fill': {2: 'no part has a hole'}, 'grid, a filled hole': {1: 'there is one part'} | {i: 'a corner of a hole that is filled' for i in range(17, 25)},
 'tables': {2: 'no key is twice in a table'} | {i: MARK for i in (30, 51)}, 'tables, inner': {2: 'with refuse there is no answer', 3: 'the values of the line that stays agree', 30: MARK, 51: MARK} | {i: 'of a line that meets none in the third table' for i in (21, 26, 28, 41, 43)},
 'years': {3: MARK}, 'years, vote': {3: MARK, 7: 'the later year wins, and it is missing'}, 'soil': {9: 'the class is missing'}, 'green': {15: 'the weight is a dropped one', 21: 'the value is missing'}, 'green, with': {14: 'no weight is dropped'},
 'profile': {i: SIGN for i in (3, 5, 7, 8, 11, 12)}, 'slope': {1: MARK}}
class Counts(Reader):
    """The places of what says how much follows: lengths, whether a number is there, and the -1 of a text that is not."""
    def __init__(self, l): super().__init__(l); self.found = {0}
    def times(self, f): self.found.add(self.i); return super().times(f)
    def maybe(self): self.found.add(self.i); return super().maybe()
    def name(self):
        if self.l[self.i] == -1: self.found.add(self.i)
        return super().name()
def counts(base):
    r = Counts(base); r.one(); SECTIONS[base[0]](r); return r.found
OTHERS = [0, 1, 2, 3, 4, -1, 5, 6, 7, 8, 9, 13, 14, 20, 30, 32, 44, 45, 46, 48, 50, 57, 60, 62, 65, 97, 100, 1000, 5000, 14_000, 60_000, 200_000, -5, -60, 10 ** 6, 5 * 10 ** 7, 10 ** 12, 40, 55]
def changed(base):  # a corner far away would make a large grid
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, v // 2, v * 2, *OTHERS]):
            if w != v and (base[0] != 2 or abs(w) <= 1000): yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='grids-') as t:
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
