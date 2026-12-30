"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the proved program and by made_up.py of reference/shape_chains, which another
author wrote from the words of the rule alone. Needs build.sh first. CHAINS is another folder with a program, and REFERENCE another one with made_up.py, for a planted
mistake."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
FOLDER = os.environ.get('CHAINS', str(root / 'native/build/shape_chains_2')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/shape_chains'))]
import made_up
from examples import answers, text
KINDS = 'works', 'body', 'rivers'; REASONS = {'Argument': 11, 'Size': 12, 'Range': 13, 'Centre': 14}
def many(l, f=lambda x: [x]): return [len(l), *(v for x in l for v in f(x))]
def outline(o): return many(o, lambda part: many(part, lambda ring: many(ring, list)))
def grid(m): return [*(m[k] for k in ('x0', 'y0', 'dx', 'dy')), *many(m['rows'], lambda r: many(r))]
def place(p): return [None] if p is None else list(p)
def signs(t): return [None] if t is None else many(list(map(ord, t)))
def asked(q):
    """The numbers of the question. A `take` that is no word of the rule is 2, which is no number of `take` either."""
    if 'grow' in q: return [5, q['grow'], q['small'], {'centre': 0, 'touched': 1}.get(q['take'], 2), *outline(q['outline']), *grid(q['order']), *grid(q['catchment'])]
    if 'lines' in q: return [6, *outline(q['outline']), *many(q['lines'], lambda l: [*signs(l[0]), *many(l[1], lambda part: many(part, list))]), *many(q['polygons'], lambda l: [*signs(l[0]), *outline(l[1])])]
    return [4, *(q[k] for k in ('first', 'last', 'unknown', 'shared', 'least')), *many(q['regions'], lambda r: [r[0], *outline(r[1])]), *many(q['works'], lambda w: [*place(w[0]), *signs(w[1]), *signs(w[2])])]
def wanted(q, a):
    if 'refused' in a: return [REASONS[a['refused']]]
    a = a['answer']
    if 'order' in a: return [0, *a['order'], *a['catchment'], a['area'], a['margin'], *a['centre'], a['kx'], a['ky']]
    if 'rivers' in a: return [0, *many(a['rivers'], list), *a['polygons'], *a['centre'], a['kx'], a['ky']]
    return [0, *many(a['regions'], lambda r: [r[0], *(v for y in r[1] for v in y), r[2], r[3]]), *a['works'], a['nowhere']]
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong = collections.Counter(), 0
    for kind in sys.argv[3:] or KINDS:
        l = [(q, a) for q, _, a in made_up.made(seed, count, kind)]
        with tempfile.TemporaryDirectory(prefix='chains-') as t: got = answers(FOLDER, [asked(q) for q, _ in l], pathlib.Path(t))
        for (q, a), g in zip(l, got, strict=True):
            want = wanted(q, a); done[f'{kind}: ' + ('refused' if want[0] else 'answered')] += 1
            if g != text(want):
                wrong += 1
                if wrong < 6: print(kind, '\n  asked ', str(q)[:600], '\n  second', text(want)[:300], '\n  proved', g[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
