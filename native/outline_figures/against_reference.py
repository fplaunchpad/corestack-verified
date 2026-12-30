"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the proved program and by made_up.py of reference/outline_figures, which another
author wrote from the words of the rule alone. Needs build.sh first. OUTLINES is another folder with a program, and REFERENCE another one with made_up.py, for a planted
mistake."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
FOLDER = os.environ.get('OUTLINES', str(root / 'native/build/outline_figures')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/outline_figures'))]
import made_up
from examples import answers, text
KINDS = 'sides', 'compactness'; REASONS = {'Argument': 11, 'Size': 12, 'Range': 13, 'Centre': 14}
def many(l, f=lambda x: [x]): return [len(l), *(v for x in l for v in f(x))]
def outline(o): return many(o, lambda part: many(part, lambda ring: many(ring, list)))
def place(p): return [None] if p is None else list(p)
def asked(q):
    """The numbers of the question. A word that the rule does not have is 2, which is no number of a choice either."""
    if q['question'] == 'sides': return [2, {'centre': 0, 'single': 1}.get(q['axis'], 2), *many(q['watersheds'], outline), *many(q['places'], place)]
    return [3, {'stored': 0, 'drawn': 1}.get(q['area'], 2), *outline(q['outline']), q['stored']]
def centre(c): return [None, None] if c is None else list(c)
def wanted(a):
    if 'refused' in a: return [REASONS[a['refused']]]
    a = a['answer']
    if 'sides' in a: return [0, *(v for p in a['sides'] for v in p), *centre(a['centre'])]
    return [0, *a['compactness'], a['perimeter'], a['area'], *centre(a['centre']), a['kx'], a['ky']]
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong = collections.Counter(), 0
    for kind in sys.argv[3:] or KINDS:
        l = [(q, a) for q, _, a in made_up.made(seed, count, kind)]; assert len(l) == count
        with tempfile.TemporaryDirectory(prefix='outline-') as t: got = answers(FOLDER, [asked(q) for q, _ in l], pathlib.Path(t))
        for (q, a), g in zip(l, got, strict=True):
            want = wanted(a); done[f'{kind}: ' + (f'refused, {a["refused"]}' if 'refused' in a else 'answered')] += 1
            if g != text(want):
                wrong += 1
                if wrong < 6: print(kind, '\n  asked ', str(q)[:600], '\n  second', text(want)[:300], '\n  proved', g[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
