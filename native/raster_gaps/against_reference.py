"""against_reference.py SEED COUNT: COUNT made-up questions, answered by the proved program and by reference/raster_gaps, which another author wrote from the
words of the rule alone. Both use one form, so a question goes from one to the other as it is, and the answers are compared as texts. Needs build.sh first.
After these come TIES questions that are made here, as made_up.py has few of them: five or six cells of a quarter at one distance. The second program answers
them too. GAPS is another program, and REFERENCE another folder, for a planted mistake."""
import collections, json, os, pathlib, random, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parents[2]
PROGRAM = os.environ.get('GAPS', str(root / 'native/build/raster_gaps/raster_gaps')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/raster_gaps')))
TIES = 60
def many_at_one_distance(seed):
    """A gap in a corner of a square, and five or six of the six cells of its quarter with n = 325 or 425. Up to two cells that are further away stand beside them."""
    r = random.Random(f'ties {seed}')
    for k in range(TIES):
        n, last = r.choice(((325, 18), (425, 20))); size = last + 1; top = r.choice((1, 9, 1000, 10 ** 15)); cells = [[None] * size for _ in range(size)]; right, lower = r.random() < .5, r.random() < .5
        all_ = [(x, y) for x in range(size) for y in range(size) if x * x + y * y == n]; assert len(all_) == 6
        for x, y in r.sample(all_, r.choice((5, 6))) + [(r.randint(last - 2, last), r.randint(last - 2, last)) for _ in range(r.randint(0, 2))]: cells[y if lower else last - y][x if right else last - x] = r.randint(-top, top)
        yield {'question': 'gaps', 'cells': cells, 'low': -10 ** 15, 'reach': r.choice(('size', last, last + 1)) if n == 325 else 'size', 'tie': ('mean', 'mean', 'column', 'row')[k % 4], 'a': r.choice((1, 10, 1000)), 'b': r.choice((1, 3, 7))}
def second(questions):
    """The answers of the second program."""
    code = 'import json, sys; from raster_gaps import answer\nfor l in sys.stdin: print(json.dumps(answer(json.loads(l))))'
    r = subprocess.run([sys.executable, '-B', '-c', code], cwd=REFERENCE, input=''.join(json.dumps(q) + '\n' for q in questions), capture_output=True, text=True, check=True); return [json.loads(x) for x in r.stdout.split('\n')[:-1]]
def main():
    seed, count = sys.argv[1:3]; seen = collections.Counter(); wrong = 0
    with tempfile.TemporaryDirectory(prefix='gaps-') as d:
        asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
        with open(asked, 'w') as f: subprocess.run([sys.executable, '-B', 'made_up.py', seed, count, '--write'], cwd=REFERENCE, stdout=f, check=True)
        pairs = [json.loads(x) for x in asked.read_text().split('\n')[:-1]]; assert len(pairs) == int(count), len(pairs)
        more = list(many_at_one_distance(seed)); told = second(more); assert len(told) == TIES; pairs += zip(more, told); seen['questions with five or six cells at one distance'] = TIES; IN.write_text(''.join(json.dumps(q) + '\n' for q, _ in pairs))
        p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
        got = OUT.read_text().split('\n')[:-1]; assert len(pairs) == len(got), (len(pairs), len(got))
        for (q, a), g in zip(pairs, got):
            if 'refused' in a: seen['questions refused, ' + a['refused']] += 1
            else:
                seen['questions answered'] += 1
                for m in (m for r in a['marks'] for m in r): seen['cells with the mark ' + str(m)] += 1
            if json.dumps(a) != g:
                wrong += 1
                if wrong < 4: print('asked ', str(q)[:500], '\n  second', str(a)[:300], '\n  proved', g[:300])
    for k, n in sorted(seen.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', len(pairs), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
