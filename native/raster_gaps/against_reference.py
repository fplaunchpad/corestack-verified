"""against_reference.py SEED COUNT: COUNT made-up questions, answered by the proved program and by reference/raster_gaps, which another author wrote from the
words of the rule alone. Both use one form, so a question goes from one to the other as it is, and the answers are compared as texts. Needs build.sh first.
GAPS is another program, and REFERENCE another folder, for a planted mistake."""
import collections, json, os, pathlib, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parents[2]
PROGRAM = os.environ.get('GAPS', str(root / 'native/build/raster_gaps/raster_gaps')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/raster_gaps')))
def main():
    seed, count = sys.argv[1:3]; seen = collections.Counter(); wrong = 0
    with tempfile.TemporaryDirectory(prefix='gaps-') as d:
        asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
        with open(asked, 'w') as f: subprocess.run([sys.executable, '-B', 'made_up.py', seed, count, '--write'], cwd=REFERENCE, stdout=f, check=True)
        pairs = [json.loads(x) for x in asked.read_text().split('\n')[:-1]]; IN.write_text(''.join(json.dumps(q) + '\n' for q, _ in pairs))
        p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:])
        got = OUT.read_text().split('\n')[:-1]; assert len(pairs) == len(got) == int(count), (len(pairs), len(got))
        for (q, a), g in zip(pairs, got):
            if 'refused' in a: seen['questions refused, ' + a['refused']] += 1
            else:
                seen['questions answered'] += 1
                for m in (m for r in a['marks'] for m in r): seen['cells with the mark ' + str(m)] += 1
            if json.dumps(a) != g:
                wrong += 1
                if wrong < 4: print('asked ', str(q)[:500], '\n  second', str(a)[:300], '\n  proved', g[:300])
    for k, n in sorted(seen.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', len(pairs), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()
