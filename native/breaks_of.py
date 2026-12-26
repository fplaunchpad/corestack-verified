"""Apply one change at a time to the proved files of a stage. Vox has to reject each.
A change is (file, old text, new text). The files are compiled in order."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
native = pathlib.Path(__file__).parent.resolve()

def run(stage, changes, parts=('spec', 'laws', 'kernel')):
    files = [f'{stage}_{p}.ml' for p in parts]
    def one(item):
        name, change = item
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            for f in files: shutil.copy(native/stage/f, t)
            if change:
                part, a, b = change; p = t/f'{stage}_{part}.ml'; s = p.read_text()
                assert a in s, f'{name}: the text to change is not there'
                p.write_text(s.replace(a, b, 1))
            for f in files:
                r = subprocess.run([str(native/'areas/voxc'), '-c', f], cwd=t, capture_output=True, text=True)
                if r.returncode: break
            return name, r.returncode, r.stdout+r.stderr
    name, code, out = one(('nothing changed', None))
    if code: sys.exit('the unchanged files do not compile:\n'+out[:400])
    bad = 0
    with ThreadPoolExecutor(6) as pool:
        for name, code, out in pool.map(one, changes.items()):
            ok = code != 0 and 'could not be proved' in out; bad += not ok
            print('rejected ' if ok else 'ACCEPTED ' if not code else 'OTHER ERROR', name, '' if ok else out[:400])
    print(f'{len(changes)-bad} of {len(changes)} rejected')
    sys.exit(bad > 0)
