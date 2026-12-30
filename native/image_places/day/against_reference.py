"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the proved program and by made_up.py of reference/image_places, which another
author wrote from the words of the rule alone. Needs build.sh first. PLACES is another folder with the program, and REFERENCE another one with made_up.py, for a planted
mistake. Nothing is open in these questions, so each answer has to be the same. A list of another length than the block is no question here, and that program may name a
refusal for it: these are counted by themselves. How often each reason and each refusal is met is printed."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]
PROGRAMS = os.environ.get('PLACES', str(root / 'native/build/image_places_day')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/image_places'))]
import made_up
from examples import answers, outline, tree
KINDS = 'day', 'zone', 'refused day', 'two faults of day', 'large'
REASONS = {x: 11 + i for i, x in enumerate('Size Scene Time Position Block Weather Cells Outline Zone Tree Scale'.split())} | {'none': 2}

def asked(q):
    """The numbers of a question in the form of reference/image_places."""
    p, one = q['position'], lambda x, *l: l.index(x)
    place = [0, p['x'], p['y'], p['under']] if p['way'] == 'point' else [one(p['way'], '', 'grid'), *(p[k] for k in ('west', 'north', 'size', 'under', 'column', 'row'))]
    return [q['time'], *q['pixel'], *place, *q['block'], one(q['cells'], 'quarter', 'degree'), one(q['parts'], 'alike', 'code'), one(q['short'], 'none', 'leave'), q['a'], q['b'], len(q['weather']), *(v for t, lists in q['weather'] for v in (t, *(x for l in lists for x in l))),
            *outline(q['area']), len(q['zones']), *(v for n, o in q['zones'] for v in (n, *outline(o))), len(q['forests']), *(v for z, l in q['forests'] for v in (z, len(l), *(x for t in l for x in tree(t if isinstance(t, str) else [n[0] if len(n) == 1 else tuple(n) for n in t]))))]
def is_other_length(q): size = max(0, q['block'][2]) * max(0, q['block'][3]); return any(len(l) != size for _, lists in q['weather'] for l in lists)
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong, asks = collections.Counter(), 0, 0
    for kind in sys.argv[3:] or KINDS:
        some = [(q, asked(q), a) for q, _, a in made_up.made(seed, count, kind) if q['question'] == 'evapotranspiration of a day']; asks += len(some)
        with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(PROGRAMS, [x[1] for x in some], pathlib.Path(t))
        for (q, _, want), line in zip(some, got, strict=True):
            g = [None if w == 'M' else int(w) for w in line.split()]; refused = 'refused' in want; done[f'{kind}: ' + (want['refused'] if refused else f"reason {want['reason']}")] += 1
            if is_other_length(q) and refused: done['a list of another length'] += 1; want = {'refused': 'none'}
            if g != ([REASONS[want['refused']]] if refused else [0, want['figure'], want['reason'], want['zone']]):
                wrong += 1
                if wrong < 6: print(kind, '\n  asked ', str(q)[:600], '\n  second', str(want)[:300], '\n  proved', line[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', asks, 'questions differ'); sys.exit(bool(wrong or not asks))
if __name__ == '__main__': main()
