"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the proved program and by made_up.py of reference/image_chains_2, which
another author wrote from the words of the rule alone. Needs the program. CHAINS is another folder with it, and REFERENCE another one with made_up.py, for a planted
mistake. Each question goes to the program of its section, and those of section 3 are left out. The kind large is asked only when it is named. It has 11 long questions, 7 of them for these programs. The shortest question on which they differ is told in full, with both answers."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAMS = os.environ.get('CHAINS', str(root / 'native/build/image_chains_2')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/image_chains_2'))]
import made_up
from examples import answers, text
KINDS = ('trees', 'refused trees', 'ends of trees', 'slope', 'label', 'refused slope', 'ends of label'); SECTION = {'trees': 'month', 'slope': 'slopes', 'label': 'slopes'}; REASONS = {
 'month': {'Window': 11} | {x: i for i, x in enumerate('Size Scene Time Weather Place Tree Scale'.split(), 13)},
 'slopes': {'Zone': 12, 'Size': 13, 'Time': 14, 'Value': 15, 'Label': 27, 'Year': 30, 'Height': 31, 'Latitude': 32, 'Grid': 33, 'Limit': 34}}
def option(x, *all_): return all_.index(x)
def windows(w):
    way = option(w['way'], 'one', 'months', 'year', 'steps')
    return [way, *([w['from'], w['to'], 0, 0, 0] if way == 0 else [w['y'], w['m'], w['n'], 0, 0] if way == 1 else [w['y'], 0, 0, 0, 0] if way == 2 else [w['A'], w['B'], w['S'], w['L'], option(w['end'], 'cut', 'whole', 'fit')])]
def many(l, f): return [len(l), *(v for x in l for v in f(x))]
def tree(t): return [-1, len(t), *map(ord, t)] if isinstance(t, str) else many(t, lambda n: [0, *n] if len(n) == 1 else [1, *n])
def weather(n):
    def one(w):
        if len(w[1]) != 17 or any(len(q) != 4 or any(len(c) != n for c in q) for q in w[1]): raise ValueError('a line has no room for this question')
        return [w[0], *(w[1][k][c][j] for j in range(n) for k in range(17) for c in range(4))]
    return one
def slope(q):
    first = [*q['heights'], *(q[k] for k in ('latitude', 'per', 'degree', 'top', 'under'))]
    return [1, *first] if q['question'] == 'slope' else [2, *first, *(q[k] for k in ('start', 'y', 'zone', 'cloud')), *many(q['scenes'], lambda s: s)]
def asked(q):
    """The numbers of the question."""
    if q['question'] in ('slope', 'label'): return slope(q)
    return [*windows(q['windows']), *q['place'], option(q['short'], 'none', 'leave'), q['a'], q['b'], q['side'], *many(q['scenes'], lambda s: [s[0], *s[1]]), *many(q['weather'], weather(q['side'] ** 2)), *many(q['trees'], tree)]
def wanted(a, program):
    """The numbers of the answer. In that of a slope the 0 behind it says that it was decided, which the second program always does."""
    if 'refused' in a: return [REASONS[program][a['refused']]]
    if program == 'month': return [0, *(v for w in a['windows'] for v in w)]
    return [0, a['steep'], 0] + ([a['wet'], a['green'], a['label'], a['last'], *(v for s in a['steps'] for v in s)] if 'label' in a else [])
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong = collections.Counter(), []
    for kind in sys.argv[3:] or KINDS:
        parts = {'month': [], 'slopes': []}
        for q, _, a in made_up.made(seed, count, kind):
            if program := SECTION.get(q['question']): parts[program].append((q, asked(q), wanted(a, program)))
        for program, some in parts.items():
            if not some: continue
            with tempfile.TemporaryDirectory(prefix='chains-') as t: got = answers(PROGRAMS, [x[1] for x in some], pathlib.Path(t), program)
            for (q, n, want), g in zip(some, got, strict=True):
                done[f'{kind}: ' + ('refused' if want[0] else 'answered')] += 1
                if g != text(want): wrong.append((len(text(n)), text(n), str(q), text(want), g))
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    if wrong: _, n, q, want, g = min(wrong); print('asked ', q, '\nline  ', n, '\nsecond', want, '\nproved', g)
    print(len(wrong), 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong) or not done)
if __name__ == '__main__': main()
