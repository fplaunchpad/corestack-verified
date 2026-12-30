"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the three proved programs and by made_up.py of reference/image_chains, which
another author wrote from the words of the rule alone. Needs build.sh first. CHAINS is another folder with programs, and REFERENCE another one with made_up.py, for a
planted mistake. For the 40 questions of `undecided` the figure may be missing with the reason 5, and for no other."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAMS = os.environ.get('CHAINS', str(root / 'native/build/image_chains')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/image_chains'))]
import made_up
from examples import answers, text
KINDS = 'class maps', 'means', 'figures', 'kernel', 'cells', 'refused images', 'refused days'
def names(first, l): return {x: i + first for i, x in enumerate(l.split())}
REASONS = {'values': names(11, 'Window Zone Size Sensor Time Quality Value Scale'), 'cells': names(13, 'Size Place Image Value Least Scale') | {'Window': 11}, 'dates': names(11, 'Size Weight Class Limits Value Least Scale Map Unit Date')}
N = -10 ** 18

def option(x, *all_): return all_.index(x)
def windows(w):
    way = option(w['way'], 'one', 'months', 'year', 'steps')
    return [way, *([w['from'], w['to'], 0, 0, 0] if way == 0 else [w['y'], w['m'], w['n'], 0, 0] if way == 1 else [w['y'], 0, 0, 0, 0] if way == 2 else [w['A'], w['B'], w['S'], w['L'], option(w['end'], 'cut', 'whole', 'fit')])]
def many(l, f=lambda x: [x]): return [len(l), *(v for x in l for v in f(x))]
def decimal(v): return v if isinstance(v, (list, tuple)) else (v, 0)
def asked(q):
    """The program, and the numbers of the question."""
    k = q['question']
    if k == 'class maps':
        n = len(q['weights']); assert all(len(x[1]) == n for x in (*q['maps'], *q['images'])); lists = [None if g == 'all' else g for g in q['groups']]; there = lambda l: [N if x is None else x for x in l]
        return 'dates', [5, q['A'], q['length'], 3, len(q['maps']), q['a2'], q['b2'], 1, n, len(lists), len(q['images']), q['lo'], q['hi'], q['least'], q['a'], q['b'], *(-1 if g is None else len(g) for g in lists), *(c for g in lists for c in g or ()), *q['weights'],
          *(v for _, m in q['maps'] for v in there(m)), *(v for _, i in q['images'] for v in there(i)), *(y for y, _ in q['maps']), *(d for d, _ in q['images'])]
    if k == 'cells':
        return 'cells', [*windows(q['windows']), *q['place'], q['lo'], q['hi'], option(q['short'], 'none', 'leave'), option(q['by'], 'start', 'days'), option(q['what'], 'total', 'mean'), q['least'], q['a'], q['b'], *many(q['images'], lambda i: [i[0], i[1], *i[2]])]
    line = lambda l: [option(l[0], 'forth', 'back'), *l[1:]]; what = 1 if k == 'means' else 2 + option(q['what'], 'median', 'mean', 'kernel')
    sensor = lambda s: [*many(s['masks']), *many(s['p'], line), *many(s['q'], line), *([0] if s['limits'] is None else [1, *s['limits']])]
    return 'values', [what, *windows(q['windows']), q['zone'], option(q['below'], 'none', 'use'), option(q['zero'], 'none', 'zero'), q['a'], q['b'], *many(q['sensors'], sensor), *many(q['images'], lambda i: [i[0], i[1], *many(i[2]), *decimal(i[3]), *decimal(i[4])])]
def wanted(program, a):
    if 'refused' in a: return [REASONS[program][a['refused']]]
    if program != 'dates': return [0, *(v for w in a['windows'] for v in w)]
    return [0, *(y for y, _ in a['images']), a['n'], a['W'], *(v for open_, groups in a['maps'] for v in (open_, *(x for g in groups for x in g))), *(v for _, groups in a['images'] for g in groups for v in g)]
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong = collections.Counter(), 0
    for kind in sys.argv[3:] or (*KINDS, 'undecided'):
        l = [(q, a) for q, a in made_up.undecided(seed)] if kind == 'undecided' else [(q, a) for q, _, a in made_up.made(seed, count, kind)]
        for program in REASONS:
            some = [(q, asked(q)[1], wanted(program, a)) for q, a in l if asked(q)[0] == program]
            if not some: continue
            with tempfile.TemporaryDirectory(prefix='chains-') as t: got = answers(PROGRAMS, program, [x[1] for x in some], pathlib.Path(t))
            for (q, _, want), g in zip(some, got, strict=True):
                gave_up = kind == 'undecided' and g == text([0, None, 5, *want[3:]]); done[f'{kind}: ' + ('open' if gave_up else 'refused' if want[0] else 'answered')] += 1
                if g != text(want) and not gave_up:
                    wrong += 1
                    if wrong < 6: print(kind, '\n  asked ', str(q)[:600], '\n  second', text(want)[:300], '\n  proved', g[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
