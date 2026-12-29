"""Changes each member and each cell of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The cells without an effect have to be those that
are listed: the ones that are hidden from all gaps. A valid cell always shows its own value, so for each cell the other cells are looked at."""
import json, pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as m
M = None
# In the second a number in a corner is hidden from the other corners by the cells between them.
BASES = [(m.gaps([10, M, M, 20], [M, M, M, M], [M, -9, M, M], [30, M, M, 40], reach=3, a=100, b=3), []), (m.gaps([M, 1, M], [2, 7, 3], [M, 4, M], reach=2, a=100, b=3), [(0, 0), (2, 0), (0, 2), (2, 2)])]
CELLS = [M, -1000, -9, -1, 0, 1, 5, 50, 999, 10 ** 15]; WORDS = {'low': [-10, -9, 1, 15, 31, 10 ** 15], 'reach': ['size', 1, 2, 4, 5], 'tie': ['mean', 'column', 'row'], 'a': [1, 2, 99, 10 ** 9], 'b': [1, 2, 4, 10 ** 9]}
TIED = m.gaps([M, 10, M], [40, M, M], [M, M, M])
def check(run):
    with tempfile.TemporaryDirectory(prefix='gaps-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = count = 0
        def answers(l): a.write_text(''.join(json.dumps(q) + '\n' for q in l)); subprocess.run([run, a, b], check=True, capture_output=True); return [json.loads(x) for x in b.read_text().split('\n')[:-1]]
        for q, quiet in BASES:
            base = answers([q])[0]; still = []
            for name, l in WORDS.items():
                p = TIED if name == 'tie' else q; first = answers([p])[0]; count += 1
                if not any('values' in r and r != first for r in answers([p | {name: v} for v in l])): still.append(name)
            for j, row in enumerate(q['cells']):
                for i, old in enumerate(row):
                    other = []; count += 1
                    for v in CELLS:
                        rows = [list(r) for r in q['cells']]; rows[j][i] = v; other.append(q | {'cells': rows})
                    without = lambda r: [[(v, k) for x, (v, k) in enumerate(zip(*p)) if (x, y) != (i, j)] for y, p in enumerate(zip(r['values'], r['marks']))]
                    if not any(without(r) != without(base) for r in answers(other)): still.append((i, j))
            if still != quiet: bad += 1; print('no effect on the other cells:', still, 'and not', quiet)
    print(f'effects: {count} members and cells of {len(BASES)} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
