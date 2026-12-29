"""against_reference.py SEED COUNT: COUNT made-up questions, answered by the proved program and by reference/spei, which another author wrote from the words of the
rule alone. The questions come from there as lines of JSON. The program reads the same numbers as words of a line, in the order of README.md, and `flat` puts the
lists of the other answer one behind the other. Needs build.sh first. SPEI is another program, and REFERENCE another folder, for a planted mistake.
Reason 5 would be right where the rule allows it. It is counted as a difference here, so that it is seen: with bounds of 10^-14 there should be none."""
import collections, json, os, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAM = os.environ.get('SPEI', str(root / 'native/build/spei/spei')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/spei')))
NAMES = {x: i + 11 for i, x in enumerate(('Size', 'Year', 'Balance', 'Least', 'Scale', 'Far'))}
def line(q): assert q['question'] == 'spei' and len(q) == 9; return ' '.join('M' if v is None else str(v) for v in [*(q[x] for x in ('first', 'from', 'to', 'least', 'a', 'b', 'far')), *q['v']])
def flat(a): return [NAMES[a['refused']]] if 'refused' in a else [0, *(v for x in ('one', 'three', 'twelve') for e in a[x] for v in e)]
def main():
    seed, count = sys.argv[1:3]; done = collections.Counter(); wrong = n = 0
    with tempfile.TemporaryDirectory(prefix='spei-') as d:
        asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
        with open(asked, 'w') as f: subprocess.run([sys.executable, 'made_up.py', seed, count, '--write'], cwd=REFERENCE, stdout=f, check=True)
        with open(asked) as f, open(IN, 'w') as g:
            for x in f: g.write(line(json.loads(x)[0]) + '\n')
        p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
        with open(asked) as f, open(OUT) as g:
            for x, got in zip(f, g, strict=True):
                q, a = json.loads(x); want = flat(a); got = [None if w == 'M' else int(w) for w in got.split()]; n += 1; done['refused' if want[0] else 'answered'] += 1
                for i in range(2, len(want), 4): done[f'entries with reason {want[i]}'] += 1
                if want != got:
                    wrong += 1; at = next((i for i, (v, w) in enumerate(zip(want, got)) if v != w), -1)
                    if wrong < 4: print('asked ', str(q)[:300], '\n  value', at, 'second', want[at:at + 4], 'proved', got[at:at + 4])
    assert n == int(count)
    for k, v in sorted(done.items()): print(f'{v:8}  {k}')
    print(wrong, 'of', n, 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
