"""Checks Spi.lean and Weeks.lean: python3 lean/check.py. Takes no network.
Spi.lean needs more of Mathlib than .tools/mathlib-local has built. The rest is unpacked from the
archives in ~/.cache/mathlib to build/indices/mathlib (3.3 GB), and removed at the end unless `keep` is given.
The files are compiled in build/indices/lean, or in the folder of out=PATH, and FILE=PATH takes another file for one of the two, for breaks.py.
At the end ../../lean/look.py compares what the theorems say, as Lean has read them, with Said.txt: with the definitions of the two files and those of the
calendar of ../../../spec that they rest on. After a wanted change the new text is said.txt in the folder with the compiled files, to be read before it is kept."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; to = root / 'native/build/indices/mathlib'
source = root / '.tools/mathlib-local/mathlib'; cache = pathlib.Path.home() / '.cache/mathlib'
version = (root / '.tools/mathlib-local/lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
tools = pathlib.Path.home() / '.elan/toolchains' / version / 'bin'
def imports(path):
    out = []
    for l in open(path):
        g = re.match(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)\s*(--.*)?$', l)
        if g: out.append(g[1])
        elif re.match(r'^(/-!|namespace|open|section|@\[expose)', l): break
    return out
if not (to / 'done').exists():
    need, left = set(), imports(here / 'Spi.lean')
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
other = dict(a.split('=') for a in sys.argv[1:] if '=' in a); work = pathlib.Path(other.get('out', to.parent / 'lean'))
shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
for f in ('Spi.lean', 'Weeks.lean'): shutil.copy(other.get(f, here / f), work / f)
mathlib = [to / '.lake/build/lib/lean', *to.glob('.lake/packages/*/.lake/build/lib/lean')]; calendar = root / 'spec/.lake/build/lib/lean'
def lean(file, *paths):
    r = subprocess.run([tools / 'lean', '-j2', '-o', file.replace('.lean', '.olean'), file], cwd=work, env=os.environ | {'LEAN_PATH': ':'.join(map(str, paths))}, capture_output=True, text=True)
    text = r.stdout + r.stderr; print(text, end='')
    return r.returncode == 0 and 'sorry' not in text and 'warning' not in text
def looked():
    """What is wrong with what Lean has read, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root / 'native' / 'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    ours = ['Spi', 'Weeks', *(f'Envspec.{m}' for m in ('Weeks', 'Drought', 'Calendar', 'Time', 'Classes', 'Runs'))]
    asked = [n for f in ('Spi', 'Weeks') for n in re.findall(r'^#print axioms (\S+)', (work / f'{f}.lean').read_text(), re.M)]
    return look['looked'](tools / 'lean', [*mathlib, calendar], work, ours, [], asked, here / 'Said.txt')
ok = lean('Spi.lean', *mathlib)
ok &= lean('Weeks.lean', calendar)
if ok and (wrong := looked()): print(wrong); ok = False
if 'keep' not in sys.argv: shutil.rmtree(to)
print('both proved' if ok else 'FAILED'); sys.exit(not ok)
