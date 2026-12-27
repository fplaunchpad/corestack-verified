"""Mistakes on purpose in certain.ml, one at a time, on a copy: certain_breaks.py. The laws, or certain_test.ml, have to find each. Needs certain.sh first. 10 s."""
import pathlib, re, shutil, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; out = native / 'build/source_certain'; bad = 0; found = {}
BREAKS = {
 'a missing SPI is not low': ('(-2_000) else b', '(-1_500) else b'), 'a missing SPI counts as known': ('= -1_000_000 then Vox_iarray.updated b', '= 1_000_000 then Vox_iarray.updated b'),
 'a missing VCI is moderate at worst': ('filled x.vci 10_000 0 22', 'filled x.vci 10_000 4_000 22'), 'a missing MAI is moderate at worst': ('filled x.mai 100_000 0 22', 'filled x.mai 100_000 5_001 22'),
 'a missing MAI counts as known': ('mai = filled x.mai 100_000 0 22', 'mai = x.mai'), 'missing rain is some rain': ('filled x.rain 1_000_000_000 0 25', 'filled x.rain 1_000_000_000 1_000 25'),
 'little normal rain at worst': ('filled x.normal 1_000_000_000 1_000_000_000 25', 'filled x.normal 1_000_000_000 1_000 25'), 'the last window is not filled': ('filled x.vci 10_000 0 22', 'filled x.vci 10_000 0 21'),
 'no usual land has a share': ('x.sown < 0 || x.usual <= 0', 'x.sown < 0 || x.usual < 0'), 'a missing share is moderate at worst': ('then 0 else x.sown); usual = (if no_share x then 1', 'then 80 else x.sown); usual = (if no_share x then 100'),
 'the land of the year only': ('x.sown < 0 || x.usual <= 0', 'x.sown < 0'), 'a class may be milder at worst': ('window (worst x) w = window x w', 'window x w <= window (worst x) w'),
 'the week before': ('label (worst x) 25 w = label x 25 w', 'label (worst x) 25 (w - 1) = label x 25 (w - 1)'), 'every week is certain': ('label (worst x) 25 w = label x 25 w', 'true'), 'no window is certain': ('window (worst x) w = window x w', 'false'),
 'the season is compared with itself': ('{y : season | y === worst x} = worst x in', 'season = x in'), 'windows from the second on': ('{ windows = windows 0;', '{ windows = windows 1;'),
}
for name, (a, b) in BREAKS.items():
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f in out.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o', '.ml', '.mli') and not f.stem.startswith('certain'): shutil.copy(f, t)
        s = (here / 'certain.ml').read_text(); assert a in s, name; (t / 'certain.ml').write_text(s.replace(a, b, 1)); shutil.copy(here / 'certain_test.ml', t)
        vox = lambda *a: subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=t, capture_output=True, text=True)
        r = vox('-c', 'certain.ml'); how = 'proof' if 'could not be proved' in r.stderr else 'ERROR ' + r.stderr[:300] if r.returncode else None
        if not how:
            r = vox('vox_sequence.cmx', 'vox_int_sequence.cmx', 'vox_iarray.cmx', 'drought_spec.cmx', 'drought_laws.cmx', 'certain.cmx', 'certain_test.ml', '-o', 'test')
            how = 'ERROR ' + r.stderr[:300] if r.returncode else 'test' if subprocess.run([str(t / 'test')], capture_output=True).returncode else 'NOT FOUND'
        found[how] = found.get(how, 0) + 1; bad += how not in ('proof', 'test'); print(f'{name}: {how}', flush=True)
print(len(BREAKS), 'changes, found by', found); sys.exit(bad > 0)
