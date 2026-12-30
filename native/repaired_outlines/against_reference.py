"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions, answered by the proved program and by made_up.py of reference/repaired_outlines, which another author wrote from the
words of the rule alone. KIND `large` asks its large ones too, whatever COUNT says. Needs build.sh first. OUTLINES is another folder with a program, and REFERENCE another one with made_up.py, for
a planted mistake."""
import collections, os, pathlib, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
FOLDER = os.environ.get('OUTLINES', str(root / 'native/build/repaired_outlines')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/repaired_outlines'))]
import made_up
from examples import answers, ask, text
REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}; FILLS = {'odd': 0, 'round': 1, 'side': 2}
def asked(q):
    """The numbers of the question. A word that the rule does not have is 3, which is no number of a choice either."""
    return ask(FILLS.get(q['fill'], 3), *q['outlines'])
def wanted(a):
    if 'refused' in a: return [REASONS[a['refused']]]
    l = a['answer']['outlines']
    if a['answer']['remain'] != [i + 1 for i, (reason, _) in enumerate(l) if reason == 0]: raise SystemExit('the outlines that remain are not those with reason 0')
    return [0, *(v for reason, edges in l for v in (reason, len(edges), *(x for e in edges for c in e for f in c for x in f)))]
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong = collections.Counter(), 0
    for kind in ('by chance', *sys.argv[3:]):
        l = [(q, a) for _, q, a in made_up.large(seed)] if kind == 'large' else [(q, a) for q, _, a in made_up.made(seed, count)]
        if not l: raise SystemExit('no question')
        with tempfile.TemporaryDirectory(prefix='outline-') as t: got = answers(FOLDER, [asked(q) for q, _ in l], pathlib.Path(t))
        for (q, a), g in zip(l, got, strict=True):
            want = text(wanted(a)); done[f'{kind}: ' + (f'refused, {a["refused"]}' if 'refused' in a else 'answered')] += 1
            if g != want: wrong += 1; wrong < 6 and print(kind, '\n  asked ', str(q)[:600], '\n  second', want[:300], '\n  proved', g[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
