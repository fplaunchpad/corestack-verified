"""against_reference.py SEED COUNT [OUTLINES] [large]: made-up questions, answered by the proved program and by programs that other authors wrote from the words of the rule alone, in
reference/repaired_outlines. COUNT questions of made_up.py, with the faults that are refused, and OUTLINES outlines of made_up_parts.py, whose parts are hard to find, each with all three
`fill`; with `large` those of made_up.py too. Needs build.sh first. Of each reply is asked
- that the whole of it is what parts.py gives. A reason 3 is one that parts.py never gives, so it counts as a difference;
- that its parts meet conditions 5 to 9 and stand in their order, and have the points of S, by check_parts.py. Outlines with more than MOST edges are left out of this, and counted;
- for made_up.py, that the edges of all rings are those that made_up.py works out itself.
OUTLINES is another folder with a program, and REFERENCE another one with the programs of the other authors, for a planted mistake."""
import collections, os, pathlib, sys, tempfile
from fractions import Fraction as F
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
FOLDER = os.environ.get('OUTLINES', str(root / 'native/build/repaired_outlines')); OTHER = os.environ.get('REFERENCE', str(root / 'reference/repaired_outlines')); sys.path[:0] = [str(here), OTHER]; os.environ['REPAIRED_OUTLINES'] = OTHER
import check_parts, made_up, made_up_parts, parts
from examples import answers, ask, text
REASONS = {'Argument': 11, 'Size': 12, 'Range': 13}; FILLS = {'odd': 0, 'round': 1, 'side': 2}; MOST = 120
def asked(q):
    """The numbers of the question. A word that the rule does not have is 3, which is no number of a choice either."""
    return ask(FILLS.get(q['fill'], 3), *q['outlines'])
def in_parts(line):
    """The reply as its first number and a pair for each outline: the reason and the parts, each a list of rings, each a list of corners."""
    v = [None if x == 'M' else int(x) for x in line.split()]; i = 1; out = []
    def next_(): nonlocal i; i += 1; return v[i - 1]
    def corner(): return F(next_(), next_()), F(next_(), next_())
    while i < len(v): reason = next_(); out.append((reason, [[[corner() for _ in range(next_())] for _ in range(next_())] for _ in range(next_())]))
    return v[0], out
def edges_of(its): return sorted((e for part in its for ring in part for e in check_parts.ways(ring)), key=lambda e: [x for c in e for x in c[::-1]])
def of_made_up(a):
    """The reasons and edges that made_up.py wants, or the number of a refusal."""
    if 'refused' in a: return REASONS[a['refused']], []
    l = a['answer']['outlines']
    if a['answer']['remain'] != [i + 1 for i, (reason, _) in enumerate(l) if reason == 0]: raise SystemExit('the outlines that remain are not those with reason 0')
    return 0, [(reason, [tuple(tuple(F(*x) for x in c) for c in e) for e in edges]) for reason, edges in l]
def hard(seed, count):
    """The outlines of made_up_parts.py, four in one question with an M between them, each question with all three `fill`."""
    l = [o for _, _, o in made_up_parts.outlines(seed, count)]
    for i in range(0, len(l), 4):
        for fill in FILLS: yield {'question': 'repaired', 'fill': fill, 'outlines': [*l[i:i + 2], None, *l[i + 2:i + 4]]}, None
def faults(q, a, line, done):
    """What is wrong with one reply."""
    second = parts.answer(q); want = text([REASONS[second]] if isinstance(second, str) else [0, *parts.numbers(second)]); wrong = [] if line == want else ['another reply than that of parts.py']
    try: first, got = in_parts(line)
    except (IndexError, ValueError, ZeroDivisionError): return wrong + ['no reply'], want
    if any(reason == 3 for reason, _ in got): wrong.append('reason 3')
    if a is not None and (first, [(reason, edges_of(its)) for reason, its in got]) != of_made_up(a): wrong.append('other edges than those of made_up.py')
    if first == 0:
        for o, (reason, its) in zip(q['outlines'], got, strict=True):
            done['outlines'] += 1; done['parts'] += len(its)
            if o is None or reason: continue
            edges = [tuple(tuple(F(x) for x in c) for c in e) for e in parts.edges_program().repaired(o, q['fill'])]; done['outlines with reason 0'] += 1; done['holes'] += sum(len(p) - 1 for p in its)
            if len(edges) > MOST: done['too large for check_parts.py'] += 1; continue
            done['asked of check_parts.py'] += 1; bad = check_parts.check_parts(edges, its); wrong += [f'condition {k}: {v}' for k, v in bad.items()]
            if not check_parts.check_points(o, q['fill'], its): wrong.append('other points than S')
    return wrong, want
def main():
    words = sys.argv[1:]; large = 'large' in words; seed, count, outlines = (*(int(x) for x in words if x != 'large'), 0)[:3]; done, wrong = collections.Counter(), 0
    kinds = {'questions of made_up.py': [(q, a) for q, _, a in made_up.made(seed, count)] if count else [], 'questions of made_up_parts.py': list(hard(seed, outlines)), 'large questions': [(q, a) for _, q, a in made_up.large(seed)] if large else []}
    if not any(kinds.values()): raise SystemExit('no question')
    for kind, l in kinds.items():
        if not l: continue
        with tempfile.TemporaryDirectory(prefix='outline-') as t: got = answers(FOLDER, [asked(q) for q, _ in l], pathlib.Path(t))
        for (q, a), line in zip(l, got, strict=True):
            done[kind] += 1; done['refused'] += line in map(str, REASONS.values()); its, want = faults(q, a, line, done)
            if its: wrong += 1; wrong < 6 and print('; '.join(its)[:400], '\n  asked ', str(q)[:600], '\n  second', want[:300], '\n  proved', line[:300])
    print('; '.join(f'{k} {n:,}' for k, n in done.items())); print(wrong, 'of', sum(map(len, kinds.values())), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
