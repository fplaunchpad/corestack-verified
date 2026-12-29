"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the words that say how the line is laid out
(the first list beside a question) another value makes no question, or only by chance, so these have only to change the line that is given out. The last list
of a question says which other words do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M = e.M; D = e.DAY
OWN = [e.at(0, 7, 2), e.at(1, 5, 4), e.at(10, 9, 8), e.at(20, 2, 9), e.at(30, 3, 3), e.at(33, 8, 1)]; MODIS = [e.at(0, 60, 0), e.at(9, 31, 0), e.at(12, 40, 2), e.at(21, 17, 1), e.at(29, 22, 0), e.at(41, 35, 1), e.at(44, 50, 0)]
YEAR = dict(A=0, B=45, S=10, L=9, before=4, after=5, fit=1, least=2, a=1000, b=3)
FALL = [90, 71, 64, 55, 31, 20, 24, 13, 9, 2, 5, 1, 0]
MORE = [*OWN, e.at(13, 0, 0), e.at(46, 2, 1)]; NONE = 'nothing with this scale is a number'; MISSING = 'a ring is missing'; LATE = 'the image was taken behind the last day'; WORSE = 'its date is no pair, as a quality there is above the limit'
SAME = 'the one image is in the first date, and in no other'; ALL = 'no quality is above 3, which is the limit here'
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'series': (e.series(MORE, MODIS, **YEAR), {0, 14, 15}, {34: 'both bands are 0, which is no value here, on each day'}),
 'series, cut, worst, zero': (e.series([*OWN, e.at(22, 0, 0), e.at(38, 5, 1)], MODIS[:5], **YEAR | dict(cut=1, worst=1, zero=1, B=37)), {0, 14, 15}, {38: LATE, 39: LATE, 44: WORSE, 45: 'a worse quality is beside it', 47: WORSE}),
 'series without a line': (e.series(OWN[:1], MODIS[:2], A=0, B=12, S=10, L=9, before=4, after=5, least=3, a=1000, b=3), {0, 14, 15}, {4: SAME, 5: SAME, 8: 'no date has two qualities', 9: 'the quality of the one pair is 0, which no limit leaves out', 10: 'there is one pair, and least is 2 or more', 11: 'no image has two bands of 0', 21: ALL, 24: ALL}),
 'rings': (e.rings(FALL, 18, 3, 0, 7, 9, 1000, 3), {0, 8}, {}),
 'rings, best': (e.rings(FALL, 10, 2, 2, 7, 9, 1000, 3), {0, 8}, {}),
 'rings, one missing': (e.rings([*FALL[:5], M], 18, 3, 0, 7, 9, 1000, 3), {0, 8}, {i: MISSING for i in (*range(1, 8), *range(9, 14))}),
 'cells': (e.cells([(1, 4), (6, 3), (3, 9), (8, 12), (5, 7)], 40, 3, 1000, 7, 100, 3), {0, 7}, {}),
 'cells with one x': (e.cells([(5, 4), (5, 3), (5, 9)], 40, 3, 1000, 7, 100, 3), {0, 7}, {3: NONE, 4: NONE}),
}
def changed(base):
    for i, v in enumerate(base):
        n = int(v) if v != 'M' else 0
        for w in dict.fromkeys(map(str, [n + 1, n - 1, n + D, n - D, *range(-3, 12), 14, 16, 17, 18, 20, 30, 60, 100, 200, 366, 1000, 65_535, 10 ** 6, 10 ** 8, *(D * k for k in range(0, 46, 3)), -100, -1000, -10 ** 6, 'M'])):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='fits-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        def answers(lines): a.write_text(''.join(' '.join(l) + '\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_text().split('\n')[:-1]
        for name, (base, layout, quiet) in BASES.items():
            base = e.text(base).split(); every = list(changed(base)); first, *rest = answers([base, *(l for _, l in every)]); numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every): sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every, rest) if r != first}; other = {i for (i, _), r in zip(every, rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}\n  {" ".join(base)}\n  {first}')
    print(f'effects: {numbers} words of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
