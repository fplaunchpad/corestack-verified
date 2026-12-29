"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each of the three kinds, answered by the proved program and by reference/image_scores, which another
author wrote from the words of the rule alone. Needs build.sh first. SCORES is another program, and REFERENCE another folder, for a planted mistake."""
import collections, json, os, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAM = os.environ.get('SCORES', str(root / 'native/build/image_scores/image_scores')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/image_scores')))
KINDS = 'deviation', 'cells', 'greenness'; REASONS = {x: i + 11 for i, x in enumerate(('Size', 'Window', 'Day', 'Rain', 'Band', 'Quality', 'Weight', 'Least', 'Scale'))}

def option(x, *all_): return all_.index(x)

def line(q):
    k = q['question']; n = len(q['weights'])
    if k in ('rain', 'cells'):
        assert (k == 'cells' or q['method'] == 'deviation') and all(len(v) == n for _, v in q['days'])
        front = [q['least'], option(q['spread'], 'n', 'n-1'), option(q['flat'], 'none', 'zero')]; front = [1, *front] if k == 'rain' else [3, *front, option(q['short'], 'leave', 'none'), q['fine']]
        return [*front, q['a'], q['b'], *q['now'], len(q['past']), *(x for w in q['past'] for x in w), n, *q['weights'], len(q['days']), *(x for d, v in q['days'] for x in [d, *v])]
    assert k == 'greenness' and len(q['pixels']) == n and all(len(p) == len(q['images']) and all(len(i) == 4 for i in p) for p in q['pixels'])
    inside = [0] if q['inside'] == 'start' else [1, q['inside']]
    words = [option(q['third'], 'shortwave', 'green'), q['lo'], q['hi'], option(q['zero'], 'none', 'zero'), option(q['clouds'], 'last', 'never', 'all'), option(q['figure'], 'largest', 'mean'), option(q['past_clouds'], 'count', 'leave'),
             q['least'], option(q['flat'], 'none', 'zero'), option(q['one'], 'other', 'none'), option(q['gone'], 'leave', 'zero', 'always'), option(q['round'], 'down', 'nearest'), q['a'], q['b']]
    return [2, *inside, *words, len(q['windows']), *(x for w in q['windows'] for x in w), len(q['images']), *q['images'], n, *(x for w, p in zip(q['weights'], q['pixels']) for x in [w, *(v for i in p for v in i)])]

def expected(q, a):
    if 'refused' in a: return [REASONS[a['refused']]]
    return [0, *(a[x] for x in {'rain': ('score', 'reason', 'there', 'wet'), 'cells': ('mean', 'reason', 'weight', 'flat'), 'greenness': ('vci', 'reason', 'weight', 'cloudy')}[q['question']])]

def main():
    seed, count = sys.argv[1:3]; done, wrong = collections.Counter(), 0
    for kind in sys.argv[3:] or KINDS:
        with tempfile.TemporaryDirectory(prefix='scores-') as d:
            asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
            with open(asked, 'w') as f: subprocess.run([sys.executable, 'made_up.py', seed, count, kind, '--write'], cwd=REFERENCE, stdout=f, check=True)
            with open(asked) as f, open(IN, 'w') as g:
                for x in f: g.write(' '.join('M' if v is None else str(v) for v in line(json.loads(x)[0])) + '\n')
            p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (kind, p.returncode, p.stderr[-300:]); n = 0
            with open(asked) as f, open(OUT) as g:
                for x, got in zip(f, g, strict=True):
                    q, a = json.loads(x); want = expected(q, a); got = [None if w == 'M' else int(w) for w in got.split()]; n += 1; done[kind + (': refused' if want[0] else ': answered')] += 1
                    if want != got:
                        wrong += 1
                        if wrong < 4: print(kind, '\n  asked ', str(q)[:500], '\n  second', want, '\n  proved', got)
            assert n == int(count), (kind, n)
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
