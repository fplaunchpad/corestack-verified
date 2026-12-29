"""Compares the built program with reference/images, which another author wrote from the words of the two rules alone. This is a test and no part of the proof.
    python against_reference.py SEED COUNT [KIND ...]
COUNT made-up questions of each of the ten kinds. REFERENCE names another folder with the second program, and IMAGES another built program.
An argument that the rule does not look at has no place in the form of the program, or is sent as 0."""
import collections, json, os, pathlib, subprocess, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[2]; REFERENCE = pathlib.Path(os.environ.get('REFERENCE', ROOT / 'reference/images')); PROGRAM = os.environ.get('IMAGES', ROOT / 'native/build/images/images')
KINDS = 'windows', 'images of a window', 'figure', 'figure above another', 'class', 'month', 'difference', 'speed', 'valid', 'gaps'
REASONS = dict(zip('Window Zone Size Time Value Percent Scale Class Image Least Date Mark Reach'.split(), range(11, 24)))
def option(v, *names): return names.index(v)
def flat(l): return [w for x in l for w in x]

def line(q):
    k = q['question']; none = lambda *l: [option(q[x], 'none', 'zero') for x in l]
    if k == 'windows':
        w, *a = q['way']; n = option(w, 'one', 'months', 'year', 'steps')
        if n == 3: a[4] = option(a[4], 'cut', 'whole', 'fit')
        return [1, n, *a, *[0] * (5 - len(a)), q['zone']]
    if k == 'images of a window': return [2, q['start'], q['end'], q['zone'], len(q['times']), *flat((t, i) for i, t in enumerate(q['times']))]
    if k in ('figure', 'figure above another'):
        what = option(q['what'], 'sum', 'count', 'mean', 'largest', 'percentile'); limit = [2, *q['other']] if k != 'figure' else [0, 0, 0] if q['limit2'] == 'no limit' else [1, q['limit2'], 0]
        return [3, what, q['p'] if what == 4 else 0, *limit, *none('no_image', 'no_value', 'none_kept'), q['a'], q['b'], len(q['values']), *q['values']]
    if k == 'class': return [4, q['start'], q['end'], q['zone'], option(q['tie'], 'low', 'late', 'none'), len(q['images']), *flat(q['images'])]
    if k == 'month': return [5, option(q['way'][0], 'one', 'months'), *q['way'][1:], option(q['by'], 'start', 'days'), option(q['what'], 'total', 'mean'), q['least'], q['a'], q['b'], len(q['images']), *flat(q['images'])]
    if k == 'difference': return [6, *none('both'), q['p'], q['q']]
    if k == 'speed': return [7, q['u'], q['v']]
    if k == 'valid': return [8, q['lo'], q['hi'], q['v']]
    way = [0, q['before'], q['after']] if option(q['method'], 'mean', 'line') == 0 else [1, q['reach'], option(q['single'], 'copy', 'none')]
    n = len(q['days']); marks = [0] * n if q['marks'] is None else q['marks']
    assert len(q['values']) == len(marks) == n
    return [9, *way, int(q['marks'] is not None), 0 if q['marks'] is None else q['least'], q['a'], q['b'], n, *flat(zip(q['days'], q['values'], marks))]

def expected(q, a):
    if 'refused' in a: return [REASONS[a['refused']]]
    k = q['question']
    if k == 'windows': return [0, len(a['windows']), *flat(a['windows'])]
    if k == 'images of a window': return [0, a['times']]
    if k in ('figure', 'figure above another'): return [0, *(a[x] for x in ('value', 'reason', 'images', 'known', 'kept'))]
    if k == 'class': return [0, *(a[x] for x in ('class', 'reason', 'votes', 'known', 'leaders'))]
    if k == 'month': return [0, *(a[x] for x in ('value', 'reason', 'n', 'days'))]
    return [0, *flat(a['dates'])] if k == 'gaps' else [0, a['value']]

def said(q, l):
    """The words of the program as numbers. The images of a window come in the order of the line, each with its place in the list: this is looked at, and then the times are sorted."""
    l = [None if w == 'M' else int(w) for w in l.split(' ')]
    if q['question'] != 'images of a window' or l[0]: return l
    t, i = l[2::2], l[3::2]; assert l[1] == len(t) == len(i) and i == sorted(set(i)) and all(q['times'][j] == x for x, j in zip(t, i)), 'images that were not given, or in another order'
    return [0, sorted(t)]

def main():
    seed, count = sys.argv[1:3]; done, wrong, shown = collections.Counter(), 0, 0
    for kind in sys.argv[3:] or KINDS:
        with tempfile.TemporaryDirectory(prefix='images-') as d:
            asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
            with open(asked, 'w') as f: subprocess.run([sys.executable, 'made_up.py', seed, count, kind, '--write'], cwd=REFERENCE, stdout=f, check=True)
            with open(asked) as f, open(IN, 'w') as g:
                for x in f: g.write(' '.join('M' if v is None else str(v) for v in line(json.loads(x)[0])) + '\n')
            p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (kind, p.returncode, p.stderr[-300:])
            n = 0
            with open(asked) as f, open(OUT) as g:
                for x, got in zip(f, g, strict=True):
                    q, a = json.loads(x); want, got = expected(q, a), said(q, got.rstrip('\n')); n += 1; done[kind + (': refused' if want[0] else ': answered')] += 1
                    if want != got:
                        wrong += 1; shown += 1
                        if shown < 4: print(kind, '\n  asked ', str(q)[:500], '\n  second', str(want)[:300], '\n  proved', str(got)[:300])
            assert n == int(count), (kind, n)
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
