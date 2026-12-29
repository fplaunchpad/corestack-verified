"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions of each of the three kinds, answered by the proved program and by reference/image_fits, which another
author wrote from the words of the rule alone. Needs build.sh first. FITS is another program, and REFERENCE another folder, for a planted mistake."""
import collections, json, os, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAM = os.environ.get('FITS', str(root / 'native/build/image_fits/image_fits')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/image_fits')))
KINDS = 'filled', 'profile', 'cells'; REASONS = {x: i + 11 for i, x in enumerate(('Dates', 'Size', 'Time', 'Value', 'Quality', 'Least', 'Scale', 'Threshold', 'Degree', 'Rings', 'Area'))}
CELLS = 'slope', 'offset', 'square', 'middle slope', 'middle offset', 'error', 'percent'

def option(x, *all_): return all_.index(x)

def line(q):
    k = q['question']
    if k == 'filled':
        assert all(len(i) == 3 for i in q['own'] + q['modis'])
        return [1, q['first'], q['last'], q['step'], q['length'], option(q['end'], 'whole', 'cut'), q['before'], q['after'], option(q['quality'], 'median', 'worst'), q['fit_to'], q['least'], option(q['zero'], 'none', 'zero'), q['a'], q['b'],
                len(q['own']), len(q['modis']), *(x for i in q['own'] + q['modis'] for x in i)]
    if k == 'profile': return [2, q['threshold'], q['degree'], option(q['start'], 'first', 'third', 'best'), q['inner'], q['apart'], q['a'], q['b'], len(q['rings']), *q['rings']]
    assert k == 'cells' and all(len(p) == 2 for p in q['pairs']); return [3, q['cell'], q['least'], *q['ratio'], *q['area'], len(q['pairs']), *(x for p in q['pairs'] for x in p)]

def expected(q, a):
    if 'refused' in a: return [REASONS[a['refused']]]
    if q['question'] == 'filled': return [0, *(a[x] for x in ('pairs', 'because', 'sign', 'square')), *(x for d in a['dates'] for x in d)]
    return [0, *(a[x] for x in ('distance', 'reason', 'flag', 'score'))] if q['question'] == 'profile' else [0, *(v for x in CELLS for v in a[x])]

def main():
    seed, count = sys.argv[1:3]; done, wrong = collections.Counter(), 0
    for kind in sys.argv[3:] or KINDS:
        with tempfile.TemporaryDirectory(prefix='fits-') as d:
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
