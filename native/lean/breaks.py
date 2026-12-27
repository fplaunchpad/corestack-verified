"""Change the specification of runoff in Vox, one change at a time, and translate it. The
Lean proofs about it have to fail, in the file named here. A change that keeps the meaning
can fail too: a proof follows the form of the definition. So this shows that a change does
not go unseen, not that every failure is a wrong equation. Vox is not run."""
import concurrent.futures, os, pathlib, shutil, subprocess, sys, tempfile
here = pathlib.Path(__file__).parent.resolve(); runoff = here/'../runoff'; spec = here/'../../spec'
VOX = os.environ.get('VOX', str(here/'../../.tools/vox/_install/bin/ocamlopt'))
B = {
 'nothing changed': {},
 'divides by p + 6s/5': {'day': [('else over (times (5 * p - s) (5 * p - s)) (5 * (5 * p + 4 * s))', 'else over (times (5 * p - s) (5 * p - s)) (5 * (5 * p + 6 * s))')]},
 'an initial loss of s/4': {'day': [('if 5 * p <= s then 0\n  else over', 'if 4 * p <= s then 0\n  else over')]},
 'does not square': {'day': [('else over (times (5 * p - s) (5 * p - s))', 'else over (times (5 * p - s) 1)')]},
 'makes 35 mm average': {'spec': [('p5 <= 35_000', 'p5 < 35_000')]},
 'takes 50 mm for the wet limit': {'spec': [('p5 <= 52_500', 'p5 <= 50_000')]},
 'swaps dry and wet': {'spec': [('Dry -> dry | Average -> average | Wet -> wet', 'Dry -> wet | Average -> average | Wet -> dry')]},
 'counts today in the five days': {'spec': [('amount (at rain (d - 1))', 'amount (at rain d)')]},
 'counts four days': {'spec': [('amount (at rain (d - 5)) + ', '')]},
 'reads a gap as 0': {'spec': [('if r < 0 then 1 else 0', 'if r < 0 then 0 else 0')]},
 'counts missing days as 0': {'spec': [('read rain 0 2_000_000 (-1) d', 'read rain 0 2_000_000 0 d')]},
 'swaps soil and cover': {'spec': [('4 * cover + soil', '4 * soil + cover')]},
 'takes the bin above': {'spec': [('Int.Refined.div slope 50', 'Int.Refined.div (slope + 50) 50')]},
 'lets no water run off': {'spec': [('if water_runs_off then 0 else 10_000_000', 'if water_runs_off then 10_000_000 else 0')]},
 'a quotient that is one too large': {'arith': [('1 + over (n - m) m else 0', '1 + over (n - m) m else 1')]},
 'one wrong number in the table': {'table': [('1874551', '1874552')]},
}
EXPECT = {'swaps soil and cover': 'Envspec/VoxLookup.lean', 'takes the bin above': 'Envspec/VoxLookup.lean',
 'lets no water run off': 'Envspec/VoxLookup.lean', 'one wrong number in the table': 'Envspec/Slices/Trees.lean'}
def run(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t/'v').mkdir()
        for f in ('arith', 'day', 'spec', 'table'):
            s = (runoff/f'{f}.ml').read_text()
            for a, b in changes.get(f, []):
                assert s.count(a) == 1, (name, s.count(a)); s = s.replace(a, b)
            (t/'v'/f'{f}.ml').write_text(s)
        shutil.copytree(spec, t/'spec', symlinks=True)
        for out, space, fs in (('VoxRunoff', 'Runoff', ('arith', 'day', 'spec')), ('VoxTable', 'RunoffTable', ('table',))):
            r = subprocess.run([sys.executable, str(here/'vox2lean.py'), VOX, f'Envspec.Vox.{space}', *(str(t/'v'/f'{f}.ml') for f in fs)], capture_output=True, text=True)
            if r.returncode: return name, 'NOT TRANSLATED', r.stderr[-300:]
            p = t/'spec/Envspec'/f'{out}.lean'
            if p.read_text() != r.stdout: p.write_text(r.stdout)
        r = subprocess.run(['lake', 'build', 'Envspec.VoxLookup'], cwd=t/'spec', capture_output=True, text=True, env=dict(os.environ, LEAN_NUM_THREADS='2'))
        errors = [l for l in r.stdout.split('\n') if l.startswith('error: Envspec/')]
        where = sorted({l.split(':')[1].strip() for l in errors})
        return name, 'accepted' if not r.returncode else 'rejected' if where == [EXPECT.get(name, 'Envspec/VoxLink.lean')] and 'timeout' not in r.stdout else 'OTHER ERROR', ', '.join(where)
bad = 0
with concurrent.futures.ThreadPoolExecutor(4) as pool:
    for name, result, where in pool.map(run, B.items()):
        good = result == ('accepted' if name == 'nothing changed' else 'rejected'); bad += not good
        print('ok ' if good else 'BAD', result, '|', name, '|', where, flush=True)
print(len(B) - 1, 'changes,', bad, 'with the wrong result'); sys.exit(bad > 0)
