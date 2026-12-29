"""Changes each word of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. For the words that say how the line is laid out
(the first list beside a question) another value makes no question, or only by chance, so these have only to change the line that is given out. The last list
of a question says which other words do not show, and why the rule wants that. The list has to be this one exactly."""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
M, D = e.M, e.D
d = e.at(2022, 9, 1); MID = [e.at(2022 + (k > 5), (k + 6) % 12 + 1, 10) for k in range(12)]
# question, the places that say how it is laid out, and the quiet places
BASES = {
 'vote': (e.vote(5, (1, 4), (5, 9)), {0, 2}, {3: 'the figure is in the other range', 4: 'the figure is in the other range', 6: 'it only has to be at least the figure'}),
 'votes, no': (e.count([1, 0, M], [2, 2, 1], e.NO), {0, 2, 3}, {7: 'another number of votes counts', 8: 'another number of votes counts'}),
 'votes, skip': (e.count([1, 0, M], [2, 1, 2], e.SKIP), {0, 2, 3}, {7: 'another number of votes counts', 9: 'another number of votes counts'}),
 'votes, sure': (e.count([1, 0, M], [2, 2, 2], e.SURE), {0, 2, 3}, {7: 'another number of votes counts', 8: 'another number of votes counts'}),
 'steps': (e.steps(5, [30, M, 7], e.step([5, 4], 1, e.LEAST_, 30, 6), e.step([6], 3, e.BELOW, 7, 8), e.step([6], 2, e.EQUAL, 0, 3)), {0, 2, 3, 7, 15, 22}, {9: 'the label is another of the list', 14: 'no figure is missing where the step asks', 20: 'the step does not act', 21: 'no figure is missing where the step asks', 25: 'the figure is missing', 26: 'the figure is missing', 27: 'the figure is missing'}),
 'centres': (e.nearest([2, M, 6], [(8, [2, 3, 5]), (9, [2, 1, 9]), (10, [2, 4, 6])], [10], 2), {0, 1, 2, 3}, {11: 'the series has no number on this date', 15: 'the series has no number on this date', 18: 'the centre is left out', 19: 'the centre is left out', 20: 'the centre is left out'}),
 'water': (e.water([1, 1, 1, 0], [1, 1, 0, 0, 0, 0, 1, 0]), {0}, {1: 'no vote is missing', 2: 'no vote is missing', 7: 'three months of kharif say yes already', 10: 'two months of rabi say yes already', 11: 'two months of rabi say yes already', 14: 'one month of zaid is not enough'}),
 'water, sure': (e.water([1, 1, M, 0], [1, M, 0, 0, 0, 0, M, 0], gap=e.SURE, dry=e.STAY), {0}, {3: 'the label is 0 before the last step', 14: 'one month of zaid is not enough'}),
 'trees': (e.trees(2017, 60, 10, 1, 8), {0}, {8: 'another number of votes counts', 9: 'another number of votes counts', 11: 'no vote is missing', 12: 'no vote is missing'}),
 'trees, first years': (e.trees(2014, 10, M, 1, 6, bands=e.SURE, gap=e.SKIP), {0}, {4: 'IndiaSat is out', 8: 'no vote counts', 9: 'no vote counts', 10: 'no vote counts', 13: 'Dynamic World is out'}),
 'label': (e.label(2022, 0, [30], [e.step([0], 1, e.EQUAL, 6, 1, e.DROP), e.step([1], 2, e.ABOVE, 250_000, 0), e.step([1], 4, e.MOST, 30, 5)], [(d, 30, 40, 20), (0, 9, 1, 1)], [(d, 6), (d, 7), (0, 7)]), {0, 4, 5, 6, 7, 10, 17, 24}, {2: 'the images are far from the ends of the windows', 16: 'no figure is missing where the step asks', 22: 'the step does not act', 23: 'no figure is missing where the step asks', 30: 'no figure is missing where the step asks', 38: 'the image is outside the year', 39: 'the image is outside the year', 40: 'the image is outside the year', 41: 'the image is outside the year', 42: 'the image is outside the year', 45: 'the lower class wins the tie, and also without this image', 48: 'the image is outside the year'}),
 'water of images': (e.water_of(2022, [(MID[k], -16_000_001) for k in range(3)] + [(0, 5)], [(d, 3, 1, 2)], [(MID[4], 0), (MID[5], 0), (MID[8], 1)]), {0, 6, 7, 8}, {2: 'no vote is missing', 4: 'the images are far from the ends of the windows', 16: 'the image is outside the year', 21: 'the red band is not in the wet index', 27: 'a month without an image has no water, and one with this image neither'}),
 'trees of images': (e.trees_of(2017, 60, 10, [(e.at(2017, 9, 1), 1), (e.at(2017, 9, 1), 4), (0, 4)]), {0, 14}, {8: 'another number of votes counts', 9: 'another number of votes counts', 11: 'no vote is missing', 12: 'no vote is missing', 13: 'the images are far from the ends of the windows', 17: 'the lower class wins the tie, and also without this image', 20: 'the image is outside the year'}),
}
def changed(base):
    for i, v in enumerate(base):
        n = int(v) if v != 'M' else 0
        for w in dict.fromkeys(map(str, [n + 1, n - 1, *range(-3, 14), 20, 30, 31, 51, 60, 93, 100, 255, 2014, 2015, 2017, 2023, 150_000, -16_000_000, -16_000_001, d, *MID[::3], e.at(2017, 9, 1), 10 ** 6, -10 ** 6, 10 ** 12, 'M'])):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='image_labels-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        def answers(lines): a.write_text(''.join(' '.join(l) + '\n' for l in lines)); subprocess.run([run, a, b], check=True, capture_output=True, timeout=120); return b.read_text().split('\n')[:-1]
        for name, (base, layout, quiet) in BASES.items():
            base = e.text(base).split(); every = list(changed(base)); first, *rest = answers([base, *(l for _, l in every)]); numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every): sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every, rest) if r != first}; other = {i for (i, _), r in zip(every, rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in layout else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}\n  {" ".join(base)}')
    print(f'effects: {numbers} words of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
