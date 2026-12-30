"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each kind, answered by the proved program and by made_up.py of reference/shape_chains, which another
author wrote from the words of the rule alone. Needs build.sh first. CHAINS is another folder with a program, and REFERENCE another one with made_up.py, for a planted
mistake."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
FOLDER = os.environ.get('CHAINS', str(root / 'native/build/shape_chains')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/shape_chains'))]
import made_up
from examples import answers, text
KINDS = 'watersheds', 'settlements'; REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}
def option(x, *all_): return all_.index(x) if x in all_ else x if type(x) is int else -1      # a word that is not named is an argument out of range
def many(l, f=lambda x: [x]): return [len(l), *(v for x in l for v in f(x))]
def outline(o): return [None] if o is None else many(o, lambda part: many(part, lambda ring: many(ring, list)))
def place(p): return [None] if p is None else list(p)
def asked(q):
    """The numbers of the question."""
    if q['question'] == 'watersheds': return [2, option(q['source'], 'column', 'each', 'drawn'), q['least'], *many(q['outlines'], outline), *many(q['stored'])]
    return [3, option(q['pick'], 'largest', 'first'), option(q['among'], 'chosen', 'all'), *many(q['watersheds'], lambda w: [w[0], *outline(w[1])]), *many(q['settlements'], place), *many(q['wells'], place)]
def wanted(q, a):
    if 'refused' in a: return [REASONS[a['refused']]]
    a = a['answer']; centre = lambda c: [None, None] if c is None else list(c); flat = lambda l: [v for x in l for v in x]
    if q['question'] == 'watersheds': return [0, *many(a['remain']), *flat(a['watersheds'])]
    return [0, *flat(a['settlements']), *many(a['chosen'], lambda c: [c[0], *centre(c[1])]), *centre(a['centre']), *flat(a['wells'])]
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
