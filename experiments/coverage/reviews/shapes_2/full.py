"""full.py b02|fix: the whole of build.sh, tests included, on a copy with the change alike in every file (b02), or with fix.diff."""
import sys, pathlib, shutil, subprocess, re, hashlib, os, time
O = pathlib.Path(__file__).resolve().parent; n = sys.argv[1]; d = O / 'work' / f'full_{n}'; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
for f in ('native', 'reference'): shutil.copytree(O / 'base' / f, d / f, ignore=shutil.ignore_patterns('build', '__pycache__'))
(d / '.tools').symlink_to(os.environ['REPO']+'/.tools'); S = d / 'native/shapes'
def put(f, *l):
    t = (S / f).read_text()
    for a, b in l: assert t.count(a) == 1, (f, a[:50], t.count(a)); t = t.replace(a, b)
    (S / f).write_text(t)
if n in ('fix', 'fix_b02'): r = subprocess.run(['patch', '-p1', '-i', O / 'fix.diff'], cwd=d, capture_output=True, text=True); print(r.stdout)
if n in ('b02', 'fix_b02'):
    sys.path.insert(0, str(O)); import changes; changes.plant('b02', S)
    t = (S / 'quick_meet.ml').read_text(); i = t.index('let rec (corners_close'); j = t.index('let rec (no_edges'); (S / 'quick_meet.ml').write_text(t[:i] + t[j:])
    put('quick_meet.ml', ('; corners_close g r.edges s.of_o; corners_close f s.edges r.of_o', ''), ('corner_in k s.of_o || corner_in l r.of_o', 'corner_in r.edges s.of_o || corner_in s.edges r.of_o'))
    old = hashlib.sha256((S / 'words.ml').read_bytes()).hexdigest()
    put('words.ml', ('| e\n    :: rest -> Shape_spec.belongs o e.a.x e.a.y || Shape_spec.corner_in rest o)', '| e\n    :: _ -> Shape_spec.belongs o e.a.x e.a.y)'), ('| e :: rest -> if Plain_lists.is_of o e.a.x e.a.y then true else Plain_lists.some_corner_of rest o)', '| e :: _ -> Plain_lists.is_of o e.a.x e.a.y)'))
    put('build.sh', (old, hashlib.sha256((S / 'words.ml').read_bytes()).hexdigest()))
t = time.time(); r = subprocess.run([S / 'build.sh'], capture_output=True, text=True, cwd=d, env={'HOME': os.environ['HOME'], 'TMPDIR': str(O / 'tmp'), 'PATH': '/opt/homebrew/bin:/usr/bin:/bin', **({'ONLY': 'proof'} if 'proof' in sys.argv else {})})
print(n, 'exit', r.returncode, round(time.time() - t), 's'); print('\n'.join((r.stdout + r.stderr).strip().split('\n')[-9:])[:1800])
if r.returncode == 0 and 'proof' not in sys.argv: shutil.copy(d / 'native/build/shapes/shapes', O / 'bins' / f'full_{n}')
