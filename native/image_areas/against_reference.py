"""Compares the built program with reference/image_areas, which another author wrote from the words of the rule alone. This is a test and no part of the proof.
    python against_reference.py SEED COUNT [groups | rings]
COUNT made-up questions of each kind. REFERENCE names another folder with the second program, and IMAGE_AREAS another built program.
Questions with more than a million numbers are left out by the second program, and their number is printed."""
import array, collections, json, os, pathlib, subprocess, sys, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[2]; REFERENCE = pathlib.Path(os.environ.get('REFERENCE', ROOT / 'reference/image_areas')); PROGRAM = os.environ.get('IMAGE_AREAS', ROOT / 'native/build/image_areas/image_areas')
M = -10 ** 18
REASONS = {'groups': dict(zip('Size Weight Class Limits Value Least Scale'.split(), range(11, 18))), 'rings': dict(zip('Size Point Degree Ring Position Class Height'.split(), range(21, 28)))}

def numbers(q):
    """The numbers of the file. None is the mark for missing, so the number -10^18 itself cannot be asked."""
    if q['question'] == 'groups':
        lists = q['groups']; n = len(q['weights']); assert len(q['classes']) == n and all(len(i) == n for i in q['images'])
        l = [1, n, len(lists), len(q['images']), *(q[x] for x in ('lo', 'hi', 'least', 'a', 'b')), *(-1 if g == 'all' else len(g) for g in lists), *(c for g in lists if g != 'all' for c in g), *q['weights'], *q['classes'], *(v for i in q['images'] for v in i)]
    else: l = [2, len(q['pixels']), q['R'], len(q['wanted']), *(q[x] for x in ('px', 'py', 'h', 'kx', 'ky', 'inner', 'step')), *q['wanted'], *(p[k] for k in range(4) for p in q['pixels'])]
    assert M not in l; return array.array('q', [M if v is None else v for v in l])

def expected(q, a):
    if 'refused' in a: return [REASONS[q['question']][a['refused']]]
    if q['question'] == 'rings': return [0, *a['codes']]
    return [0, a['n'], a['W'], a['open'], *(v for g in a['groups'] for v in g), *(v for g in a['figures'] for i in g for v in i)]

def main():
    seed, count = sys.argv[1:3]; done, wrong = collections.Counter(), 0
    with tempfile.TemporaryDirectory(prefix='image_areas-') as d:
        asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
        for kind in sys.argv[3:] or REASONS:
            with open(asked, 'w') as f: r = subprocess.run([sys.executable, 'made_up.py', seed, count, kind, '--write'], cwd=REFERENCE, stdout=f, stderr=subprocess.PIPE, text=True); assert r.returncode == 0, r.stderr[-300:]
            n = 0; left_out = int(r.stderr.split(' ')[0]) if r.stderr else 0; done[kind + ': left out, too long'] += left_out
            with open(asked) as f:
                for x in f:
                    q, a = json.loads(x); IN.write_bytes(numbers(q).tobytes()); OUT.unlink(missing_ok=True); p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (kind, n, p.stderr[-300:])
                    want, got = expected(q, a), [None if w == '-' else int(w) for w in OUT.read_text().split('\n')[:-1]]; n += 1; done[kind + (': refused' if want[0] else ': answered')] += 1
                    if want != got:
                        wrong += 1
                        if wrong < 4: print(kind, '\n  asked ', str(q)[:500], '\n  second', str(want)[:300], '\n  proved', str(got)[:300])
            assert n + left_out == int(count), (kind, n, left_out)
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(n for k, n in done.items() if 'left out' not in k), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
