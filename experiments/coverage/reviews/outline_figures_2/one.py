"""one.py NAME DIR FILE.ml ...: compiles the files, one after the other, in a copy of the build. With TRUST=a,b these files are taken on trust. Prints the end of each."""
import os, pathlib, shutil, subprocess, sys, time
V = pathlib.Path(__file__).resolve().parents[1]; built = V / 'build/outline_figures'; os.environ.setdefault('VOX', str(V.parent / '.tools/vox/_install/bin/ocamlopt'))
def compile_(dir, f, trust=False):
    t = time.time(); r = subprocess.run([V / 'areas/voxc', '-O3', '-w', '+228-222-226', *(['-smt-assume-verified'] if trust else ['-warn-error', '+228']), '-c', f], cwd=dir, capture_output=True, text=True); return r.returncode, r.stderr[:1500], time.time() - t
if __name__ == '__main__':
    dir = pathlib.Path('/tmp') / ('one_' + sys.argv[1]); shutil.rmtree(dir, ignore_errors=True); shutil.copytree(built, dir, ignore=shutil.ignore_patterns('breaks'))
    for f in sys.argv[2:]: shutil.copy2(f, dir); print(f, *compile_(dir, pathlib.Path(f).name))
    shutil.rmtree(dir)
