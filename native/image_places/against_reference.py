"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the proved program and by made_up.py of reference/image_places, which another
author wrote from the words of the rule alone. Needs build.sh first. PLACES is another folder with the program, and REFERENCE another one with made_up.py, for a planted
mistake. Each program has its own bounds, so each may leave a window open, with the reason 5, where the other gives a figure. This is right only where may_be_undecided of
made_up.py says so, and where both give a figure it has to be the same. How often each of these is met is printed, and a program that leaves too much open fails."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAMS = os.environ.get('PLACES', str(root / 'native/build/image_places')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/image_places'))]
import made_up
from examples import answers, text
KINDS = 'pet', 'flat pet', 'open pet', 'refused pet', 'two faults of pet', 'large'
REASONS = {'Window': 11} | {x: 13 + i for i, x in enumerate('Size Position Block Image Value Least Scale Cells'.split())}
OPEN = [None, 5, None, None]

def option(x, *all_): return all_.index(x)
def windows(w):
    way = option(w['way'], 'one', 'months', 'year', 'steps')
    return [way, *([w['from'], w['to'], 0, 0, 0] if way == 0 else [w['y'], w['m'], w['n'], 0, 0] if way == 1 else [w['y'], 0, 0, 0, 0] if way == 2 else [w['A'], w['B'], w['S'], w['L'], option(w['end'], 'cut', 'whole', 'fit')])]
def position(p): return [0, p['x'], p['y'], p['under']] if p['way'] == 'point' else [option(p['way'], '', 'grid'), *(p[k] for k in ('west', 'north', 'size', 'under', 'column', 'row'))]
def asked(q):
    """The numbers of the question."""
    return [*windows(q['windows']), *position(q['position']), *q['block'], q['lo'], q['hi'], option(q['short'], 'none', 'leave'), option(q['by'], 'start', 'days'), option(q['what'], 'total', 'mean'), q['least'], q['a'], q['b'], len(q['images']), *(v for d, s, l in q['images'] for v in (d, s, *l))]
def compared(want, g, may):
    """What is met in each window of an answer, or nothing where the two are not allowed to differ like this."""
    if 'refused' in want: return ['refused'] if g == [REASONS[want['refused']]] else None
    l = want['windows']; ours = [g[i:i + 4] for i in range(3, len(g), 4)]; met = []
    if g[:1] != [0] or len(g) != 3 + 4 * len(l) or len(may) != len(l) or g[2] != want['r']: return None
    if None in (g[1], want['k']):
        if not all(may): return None
        for k, there in ((g[1], ours), (want['k'], l)):
            if k is None and any(w != OPEN for w in there): return None
        return ['the column open for ' + ('both' if g[1] == want['k'] else 'the proved program' if g[1] is None else 'the second program')] * len(l)
    if g[1] != want['k']: return None
    for w, o, open_ in zip(l, ours, may):
        w = list(w); fives = [x for x, a in (('the second program', w), ('the proved program', o)) if a[1] == 5]
        if fives and not (open_ and w[2:] == o[2:] and all(a[0] is None for a in (w, o) if a[1] == 5)) or not fives and w != o: return None
        met.append('a figure of both, where it may be open' if not fives and open_ and o[1] == 0 else 'a figure of both' if not fives and o[1] == 0 else 'no figure, the same reason' if not fives else 'the figure open for ' + ('both' if len(fives) == 2 else fives[0]))
    return met
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong, asks = collections.Counter(), 0, 0
    for kind in sys.argv[3:] or KINDS:
        some = [(q, asked(q), a) for q, _, a in made_up.made(seed, count, kind) if q['question'] == 'pet of a month']; asks += len(some)
        with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(PROGRAMS, 'pet', [x[1] for x in some], pathlib.Path(t))
        for (q, _, want), line in zip(some, got, strict=True):
            g = [None if w == 'M' else int(w) for w in line.split()]; met = compared(want, g, None if 'refused' in want else made_up.may_be_undecided(q)); done.update(f'{kind}: {m}' for m in met or ())
            if met is None:
                wrong += 1
                if wrong < 6: print(kind, '\n  asked ', str(q)[:600], '\n  second', str(want)[:300], '\n  proved', line[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', asks, 'questions differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
