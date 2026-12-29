"""Compares the built program with reference/image_values, which another author wrote from the words of the rule alone. This is a test and no part of the proof.
    python against_reference.py SEED COUNT [clear | band | difference | soil | modified | kernel | sum]
COUNT made-up questions of each kind. REFERENCE names another folder with the second program, and IMAGE_VALUES another built program.
Reason 8 is accepted only where the second program says that the rule allows it, and the number of these is printed."""
import collections, os, pathlib, subprocess, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[2]; PROGRAM = os.environ.get('IMAGE_VALUES', ROOT / 'native/build/image_values/image_values')
sys.path.insert(0, os.environ.get('REFERENCE', str(ROOT / 'reference/image_values')))
import image_values, made_up
KINDS = 'clear band difference soil modified kernel sum'.split()
REASONS = dict(zip('Size Test Value Line Limits Weight Scale'.split(), range(11, 18)))
INDEX = {'difference': 1, 'soil': 2, 'modified': 3, 'kernel': 4}

def tests(l): return [len(l), *(w for v, mask, allowed in l for w in (v, mask, len(allowed), *allowed))]
def band(x, lines, limits): return [x, len(lines), *(w for way, m, c, d in lines for w in (('forth', 'back').index(way), m, c, d)), *([0] if limits == 'none' else [1, *limits])]
def words(q):
    kind = q['question']
    if kind == 'clear': l = [1, *tests(q['tests'])]
    elif kind == 'band': l = [2, q['a'], q['b'], *band(q['x'], q['lines'], q['limits'])]
    elif kind == 'index': l = [3, INDEX[q['kind']], ('none', 'use').index(q['below']), ('none', 'zero').index(q['zero']), q['a'], q['b'], *tests(q['tests']), *band(*q['p']), *band(*q['q'])]
    else: l = [4, ('none', 'use').index(q['below']), q['a'], q['b'], q['plus'], q['over'], *tests(q['tests']), len(q['bands']), *(w for weight, *b in q['bands'] for w in (weight, *band(*b)))]
    return ' '.join('M' if w is None else str(w) for w in l)

def expected(q, a):
    if 'refused' in a: l = [REASONS[a['refused']]]
    elif q['question'] == 'clear': l = [0, a['reason'], *a['parts']]
    else: l = [0, a['value' if q['question'] == 'band' else 'answer'], a['reason']]
    return ' '.join('M' if w is None else str(w) for w in l)

def main():
    seed, count = int(sys.argv[1]), int(sys.argv[2]); done, wrong = collections.Counter(), 0
    with tempfile.TemporaryDirectory(prefix='image_values-') as d:
        IN, OUT = (pathlib.Path(d) / x for x in ('in', 'out'))
        for kind in sys.argv[3:] or KINDS:
            asked = [(q, a) for q, a, *_ in made_up.questions(kind, seed, count, image_values.answer)]; assert len(asked) == count, (kind, len(asked))
            IN.write_text(''.join(words(q) + '\n' for q, _ in asked)); OUT.unlink(missing_ok=True); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (kind, p.stderr[-300:])
            got = OUT.read_text().split('\n')[:-1]; assert len(got) == count, (kind, len(got))
            for (q, a), g in zip(asked, got):
                want = expected(q, a); done[kind + (': refused' if 'refused' in a else ': answered')] += 1
                if g == '0 M 8' and image_values.may_be_undecided(q): done[kind + ': reason 8, allowed'] += 1; continue
                if want != g:
                    wrong += 1
                    if wrong < 4: print(kind, '\n  asked ', words(q)[:500], '\n  second', want[:300], '\n  proved', g[:300])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(n for k, n in done.items() if 'reason 8' not in k), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
