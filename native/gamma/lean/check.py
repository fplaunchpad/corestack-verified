"""Checks Gamma.lean and Answer.lean: python3 -I gamma/lean/check.py. Takes no network.
Spi.lean of native/indices is compiled first, unchanged: the theorems here are about its `G`. What Mathlib has not
built in .tools/mathlib-local is unpacked from the archives in ~/.cache/mathlib to build/gamma/mathlib (3.3 GB), and removed
at the end unless `keep` is given. FILE=PATH takes another file instead, for tests."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; out = root / 'native/build/gamma'; to = out / 'mathlib'
source = root / '.tools/mathlib-local/mathlib'; cache = pathlib.Path.home() / '.cache/mathlib'
version = (root / '.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home() / '.elan/toolchains' / version / 'bin'; spi = root / 'native/indices/lean/Spi.lean'
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
def unpack():
    need, left = set(), [m for f in (spi, here / 'Gamma.lean', here / 'Answer.lean') for m in imports(f)]
    while left:
        m = left.pop()
        if m not in need: need.add(m); left += imports(source / (m.replace('.', '/') + '.lean'))
    # several versions of a file can be in the cache: the newest is taken, and Lean checks that they fit
    pick = {}
    for f in sorted(cache.glob('*.ltar'), key=lambda f: f.stat().st_mtime):
        with open(f, 'rb') as h: g = re.search(rb'\.lake/(build|packages/\w+/\.lake/build)/lib/lean/([\w/]+)\.trace', h.read(400))
        if g and (g[1] != b'build' or g[2].decode().replace('/', '.') in need): pick[g[1], g[2]] = str(f)
    to.mkdir(parents=True, exist_ok=True); files = list(pick.values()); print(len(files), 'archives')
    for i in range(0, len(files), 400): subprocess.run([tools / 'leantar', '--jobs', '2', '-C', to, '-d', *files[i:i + 400]], check=True)
    (to / 'done').touch()
def lean(file, made, show=True):
    path = [made, to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]
    r = subprocess.run([tools / 'lean', '-j2', '-o', made / f'{file.stem}.olean', file], env=os.environ | {'LEAN_PATH': ':'.join(map(str, path))}, capture_output=True, text=True)
    text = r.stdout + r.stderr
    if show: print(text, end='')
    return r.returncode == 0 and 'sorry' not in text and 'warning' not in text
if __name__ == '__main__':
    if not (to / 'done').exists(): unpack()
    made = out / 'lean'; made.mkdir(exist_ok=True); other = dict(a.split('=') for a in sys.argv[1:] if '=' in a)
    ok = all(lean(pathlib.Path(other.get(f.name, f)), made) for f in (spi, here / 'Gamma.lean', here / 'Answer.lean'))
    if 'keep' not in sys.argv: shutil.rmtree(to)
    print('all proved' if ok else 'FAILED'); sys.exit(not ok)
