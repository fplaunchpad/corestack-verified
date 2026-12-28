import pathlib, sys, subprocess, time
sys.dont_write_bytecode = True; base = pathlib.Path(sys.argv[1]).resolve(); t = pathlib.Path(sys.argv[2]).resolve(); sys.path.insert(0, str(base/'native/forest_maps')); from forms import *
def go(k, d): (t/'l').write_bytes(d); s = time.time(); r = subprocess.run([str((base if k == 'base' else pathlib.Path('work')/k).resolve()/'native/build/forest_maps_proof/forest_maps'), 'maps', t/'l', '/dev/null'], capture_output=True); return r.returncode, r.stdout, r.stderr[:70], round(time.time()-s)
m = [[1]*16384]*5
for k in ('base', 'C12', 'X7'): print(k, '4096 x 4096 from 128 x 128', go(k, maps_file('metres', 128, 128, m, dx=800_000, dy=800_000)), flush=True)
print('4097 x 4096', go('base', maps_file('metres', 128, 128, m, dx=800_000, dy=800_001)))
for dy in (25_000, 25_001): print('end at', dy, go('base', maps_file('metres', 1, 1, [[1]]*5, dx=25_000, dy=dy)))
for kind in ('degrees', 'metres'): print('kind alone', kind, go('base', maps_file(kind, 1, 1, [[1]]*5, dx=1_000_000, dy=1_000_000)))
