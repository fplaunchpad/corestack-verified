"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the numbers that say how the line is laid out
(places in LAYOUT) no other value makes a question, or only by chance, so these have only to change the line that is given out. QUIET says which other numbers
do not show, and why the rule wants that. The list has to be this one exactly. MOVES says, for some numbers, which numbers of the answer change and no other."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import M, ask
OTHER = 'the line is for another village or watershed'; NAMES_ONLY = 'the names decide'; NUMBERS = 'the numbers decide'; STAYS = 'the period stays in its season, or is out of order'
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'works': (ask(3, [], [['1-5-2019', 'plantation']]), {0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 28, 29}, {}),
 'seasons, one period': (ask(4, [2019, 2020, 1, 0, 0], [[2020, 10, 20, 14, 77]]), {0, 6, 7, 13, 14}, {5: 'nothing is missing'}),
 'seasons, days': (ask(4, [2019, 2020, 1, 0, 1], [[2020, 6, 25, 14, 140], [2020, 10, 20, 14, 77], [2020, 11, 5, 14, M]]), {0, 6, 7, 23, 24}, {13: 'another year is out of order', **dict.fromkeys((19, 20, 21), STAYS)}),
 'seasons, last': (ask(4, [2020, 2020, 0, 1, 1], [[2020, 7, 1, 14, 140], [2020, 10, 20, 11, 77], [2020, 10, 31, 14, M]]), {0, 6, 7, 23, 24}, {3: 'last looks at first days with both', 13: 'another year is out of order', **dict.fromkeys((10, 14, 15, 20, 21), STAYS)}),
 'villages': (ask(5, [1700, 3300, 0, 1], [[1], [2], [2], [3], [9]], [[1, 1000, 170, 330], [2, 1000, 171, 331], [3, 1000, 400, 0], [4, 5, 5, 5]]), {0, 5, 6, 7, 13, 14, 31}, {28: OTHER, 29: OTHER, 30: OTHER}),
 'marks': (ask(6, [3, 1], [[11], [12]], [[1, [11, 12]], [2, [12, 5]], [3, [11]], [7, [11]]], [[1, 1], [2, 0], [8, 1]]), {0, 3, 4, 5, 6, 7, 10, 11, 13, 17, 21, 24, 26, 27}, {25: OTHER, 33: OTHER}),
 'fish': (ask(7, [300_000], [[300_001, 5, 1], [7, 300_001, -1]]), {0, 2, 3, 4, 5, 6, 7, 14, 15}, {}),
 'topics': (ask(8, [2, 5, 9, 0], [[5, None], [9, None], [1, 'low']]), {0, 5, 6, 7, 9, 11, 13, 17, 18}, {12: NAMES_ONLY}),
 'topics, numbers': (ask(8, [1, 5, 9, 1], [[5, 'low'], [9, 'low']]), {0, 5, 6, 7, 9, 14, 18, 19}, {j: NUMBERS for j in (10, 11, 12, 15, 16, 17)}),
 'schools': (ask(9, [5, 7], [[5, 7], [4, 6]]), {0, 3, 4, 5, 6, 7, 12, 13}, {}),
 'settlements': (ask(10, [], [['ab', 'c'], ['ab', None], ['a', 'd']]), {0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 16, 17, 19, 21, 22}, {20: 'the third record is a group of its own'}),
 'shares': (ask(11, [4970], [[300_000], [500_000], [195_030]]), {0, 2, 3, 4, 5, 6, 7, 11, 12}, {}),
 'patterns': (ask(12, [3], [[5, 1, [1, 2]], [7, 0, [1]], [5, 1, [3]]]), {0, 2, 3, 4, 5, 6, 7, 10, 15, 19, 21, 22}, {16: 'an opportunity', 13: 'an opportunity'}),
 'mixture': (ask(13, [], [[5, 0, 0, 0]]), {0, 1, 2, 3, 4, 5, 6, 7, 12, 13}, {}),
 'areas': (ask(14, [], [[5000]]), {0, 1, 2, 3, 4, 5, 6, 7, 9, 10}, {}),
 'status': (ask(15, [1], [[1, 2, 0], [2, 3, 0], [2, M, 1]]), {0, 2, 3, 4, 5, 6, 7, 17, 18}, {14: 'the record is out', 15: 'the record is out'}),
}
# question, a place in it, another number there, and the numbers of the answer that change, each as its place behind the 0 in front, from 1 on.
MOVES = [
 ('works', 16, 56, {1}), ('works', 18, 113, {3}), ('seasons, one period', 12, 78, {19}), ('seasons, one period', 11, 11, {19, 23, 25, 26, 27, 28, 29}), ('seasons, days', 12, 700, {13, 19}), ('seasons, last', 17, 78, {1}), ('seasons, last', 21, 15, set()),
 ('villages', 17, 171, {15}), ('villages', 18, 331, {15}), ('villages', 16, 171, {12, 15, 16}), ('villages', 25, 401, set()), ('villages', 3, 1, {2, 4, 6, 10}), ('villages', 5, 0, set()), ('marks', 31, 1, set()), ('marks', 29, 0, {1, 2, 5, 9}), ('marks', 28, 2, {1, 3, 5, 6, 7, 9, 10, 11}),
 ('fish', 10, -1, {1}), ('fish', 9, 300_001, {1, 3}), ('topics', 8, 4, {1, 3}), ('topics', 4, 1, {4, 6}), ('topics', 14, 104, {7, 8, 9}), ('schools', 8, 4, set()), ('schools', 10, 5, {4, 6}),
 ('settlements', 20, 98, set()), ('settlements', 18, 122, {2, 3, 4, 5, 6, 7}), ('shares', 8, 300_050, {1, 10}), ('patterns', 16, 2, set()), ('patterns', 20, 2, {7}), ('mixture', 9, 1, {1, 4}), ('mixture', 9, M, {1, 2, 4}), ('areas', 8, 4999, {1, 3}), ('status', 15, 2, set()), ('status', 16, 0, {12, 13}), ('status', 1, 0, {8}),
]
OTHERS = [11, 12, 15, 25, 28, 0, 1, 2, 3, 4, -1, 5, 6, 7, 9, 10, 20, 30, 31, 45, 50, 95, 97, 100, 200, 1000, -9999, M, 10 ** 6, 10 ** 9]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, v + 32, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='village-texts-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        def answers(lines): a.write_text(''.join(' '.join(map(str, l)) + '\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True); return b.read_text().split('\n')[:-1]
        for name, (base, layout, quiet) in BASES.items():
            every = [(-1, base), *changed(base)]; first, *rest = answers([l for _, l in every]); numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
        for name, i, v, want in MOVES:
            base = BASES[name][0]; x, y = (l.split() for l in answers([base, base[:i] + [v] + base[i + 1:]])); got = {j for j in range(1, len(x)) if x[j] != y[j]} if len(x) == len(y) else y
            if got != want: bad += 1; print(f'{name}, number {i} is {v}: {got} change, and not {want}\n  {" ".join(x)}\n  {" ".join(y)}')
    print(f'effects: {numbers} numbers of {len(BASES)} questions changed alone, and {len(MOVES)} changes looked at closely, {bad} not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
