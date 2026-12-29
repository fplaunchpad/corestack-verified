"""Compares the built program with reference/image_labels, which another author wrote from the words of the rule alone. This is a test and no part of the proof.
    python against_reference.py SEED COUNT [vote | votes | steps | centre | water | trees | label_images | water_images | trees_images]
COUNT made-up questions of each kind. REFERENCE names another folder with the second program, and IMAGE_LABELS another built program.
The last three kinds are the questions 7 to 9, which take images."""
import collections, os, pathlib, subprocess, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[2]; PROGRAM = os.environ.get('IMAGE_LABELS', ROOT / 'native/build/image_labels/image_labels')
sys.path.insert(0, os.environ.get('REFERENCE', str(ROOT / 'reference/image_labels')))
import made_up, made_up_images
KINDS = 'vote votes steps centre water trees label_images water_images trees_images'.split()
REASONS = dict(Size=13, Value=15, Class=18, Least=20, Range=24, Need=25, Vote=26, Label=27, Figure=28, Step=29, Year=30, Zone=12, Time=14)
GAPS, TESTS = ('no', 'skip', 'sure', 'all'), ('below', 'most', 'above', 'least', 'equal')

def step(among, figure, test, limit, to, gap): return [len(among), *among, figure, TESTS.index(test), limit, to, ('stay', 'drop').index(gap)]
def flat(l): return [w for x in l for w in x]
def words(q):
    kind = q['question']
    if kind == 'vote': l = [1, q['v'], len(q['ranges']), *flat(q['ranges'])]
    elif kind == 'votes': l = [2, GAPS.index(q['gap']), len(q['votes']), len(q['needs']), *q['votes'], *q['needs']]
    elif kind == 'steps': l = [3, q['start'], len(q['figures']), len(q['steps']), *q['figures'], *flat(step(*s) for s in q['steps'])]
    elif kind == 'centre': l = [4, len(q['series']), len(q['centres']), len(q['leave']), q['least'], *q['series'], *q['leave'], *flat([c, *v] for c, v in q['centres'])]
    elif kind == 'water': l = [5, GAPS.index(q['gap']), ('stay', 'drop').index(q['dry']), q['index'], *q['radar'], *q['wet']]
    elif kind == 'label from images': l = [7, q['y'], q['zone'], q['cloud'], len(q['figures']), len(q['steps']), len(q['scenes']), len(q['classes']), q['start'], *q['figures'], *flat(step(*s) for s in q['steps']), *flat(q['scenes']), *flat(q['classes'])]
    elif kind == 'water from images': l = [8, GAPS.index(q['gap']), ('stay', 'drop').index(q['dry']), q['y'], q['zone'], q['cloud'], len(q['radar']), len(q['scenes']), len(q['classes']), *flat(q['radar']), *flat(q['scenes']), *flat(q['classes'])]
    elif kind == 'trees from images': l = [9, *(q[k] for k in ('y', 'glc0', 'glc1', 'sat', 'last', 'from_world', 'from_sat')), *q['needs'], GAPS.index(q['bands']), GAPS.index(q['gap']), q['zone'], len(q['classes']), *flat(q['classes'])]
    else: l = [6, *(q[k] for k in ('y', 'glc0', 'glc1', 'sat', 'last', 'from_world', 'from_sat')), *q['needs'], GAPS.index(q['bands']), GAPS.index(q['gap']), q['world']]
    return ' '.join('M' if w is None else str(w) for w in l)

def steps(a): return [a['label'], a['last'], *(w for s in zip(a['states'], a['distances']) for w in s)]
def votes(a): return [a[k] for k in ('answer', 'reason', 'yes', 'no', 'missing', 'need')]
def expected(q, a):
    kind = q['question']
    if 'refused' in a: l = [REASONS[a['refused']]]
    elif kind == 'vote': l = [0, a['vote']]
    elif kind == 'votes': l = [0, *votes(a)]
    elif kind == 'steps': l = [0, *steps(a)]
    elif kind == 'centre': l = [0, *(a[k] for k in ('class', 'reason', 'place', 'D', 'next class', 'next D', 'k'))]
    elif kind == 'water': l = [0, *a['seasons'], *steps(a)]
    elif kind == 'label from images': l = [0, *(a[k] for k in ('usual', 'wet index', 'green')), *steps(a)]
    elif kind == 'water from images': l = [0, *a['votes'], a['wet index'], *a['seasons'], *steps(a)]
    else: l = [0, *([a['world']] if 'world' in a else []), *(2 if p == 'out' else p for p in a['products']), *votes(a)]
    return ' '.join('M' if w is None else str(w) for w in l)

def main():
    seed, count = sys.argv[1], int(sys.argv[2]); done, wrong = collections.Counter(), 0
    with tempfile.TemporaryDirectory(prefix='image_labels-') as d:
        IN, OUT = (pathlib.Path(d) / x for x in ('in', 'out'))
        for kind in sys.argv[3:] or KINDS:
            want = []
            with open(IN, 'w') as f:
                for q, a, _ in (made_up_images if '_' in kind else made_up).questions(kind.split('_')[0], seed, count): f.write(words(q) + '\n'); want.append(expected(q, a)); done[kind + (': refused' if 'refused' in a else ': answered')] += 1
            OUT.unlink(missing_ok=True); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (kind, p.stderr[-300:])
            got = OUT.read_text().split('\n')[:-1]; assert len(got) == len(want) == count, (kind, len(got), len(want))
            bad = [i for i in range(count) if got[i] != want[i]]; wrong += len(bad)
            for i in bad[:2]:
                with open(IN) as f: print(kind, '\n  asked ', next(l for n, l in enumerate(f) if n == i)[:500], ' second', want[i][:300], '\n  proved', got[i][:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
