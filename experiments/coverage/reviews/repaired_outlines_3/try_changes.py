"""try_changes.py FOLDER WORK JOBS [NAME ...]: each change of changes.py in a copy of FOLDER, the built folder of build.sh. The files from the first changed one on are compiled again. One that is refused is
noted with its message and put on trust, so that the later ones are seen too. contract.ml, readers.ml and whole.ml come last. For a change of the walk or of the definition the program is linked as well.
MORE=file.py gives further changes; LAWS=file.ml further laws, which are compiled last."""
import concurrent.futures, os, pathlib, re, shutil, subprocess, sys, time
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here)); import changes
FOLDER, WORK, JOBS = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]), int(sys.argv[3]); names = sys.argv[4:]
native = FOLDER.parent.parent; VOXC = str(native / 'areas/voxc'); order = (native / 'repaired_outlines/order.txt').read_text().split(); extra = os.environ.get('LAWS'); LAWS = ['contract', 'readers', 'whole'] + ([pathlib.Path(extra).stem] if extra else [])
def module(m): return ('in_shapes__' + m.split('/')[-1].capitalize(), ['-w', '-49', '-no-alias-deps', '-open', 'In_shapes']) if m.startswith('In_') else (m.split('/')[-1], [])
files = [module(m) for m in order]; linked = files[:[f for f, _ in files].index('text_laws')]
def compiled(d, f, flags, how): return subprocess.run([VOXC, '-O3', *how, *flags, *(['-o', f + '.cmx'] if flags else []), '-c', f + '.ml'], cwd=d, capture_output=True, text=True)
STRICT = ['-w', '+228-222-226', '-warn-error', '+228']; TRUST = ['-w', '-a', '-smt-assume-verified']
def go(name):
    kind, patches = changes.ALL[name]; d = WORK / name.split()[0]; shutil.rmtree(d, ignore_errors=True); shutil.copytree(FOLDER, d, ignore=shutil.ignore_patterns('*.s', 'none')); said = []; t = time.time()
    if extra: shutil.copy(extra, d)
    for file, old, new in patches:
        p = d / (file + '.ml'); s = p.read_text()
        if s.count(old) != 1: return name, [f'PATCH {file}: {s.count(old)} times {old[:60]}']
        p.write_text(s.replace(old, new))
    first = min(i for i, (f, _) in enumerate(files) if f in {x[0] for x in patches}) if patches else len(files)
    for f, flags in files[first:] + [(m, []) for m in LAWS]:
        r = compiled(d, f, flags, STRICT)
        if r.returncode:
            text = re.sub(r'\s+', ' ', r.stderr); said.append(f'{f}: {text[:900]}'); r = compiled(d, f, flags, TRUST)
            if r.returncode: said.append(f'NOT TYPED {f}: ' + re.sub(r'\s+', ' ', r.stderr)[:600]); break
    shutil.copy(native / 'repaired_outlines/run.ml', d); r = subprocess.run([VOXC, '-O3', '-w', '-a', 'in_shapes.cmx', *(f + '.cmx' for f, _ in linked), 'run.ml', '-o', 'program'], cwd=d, capture_output=True, text=True)
    if r.returncode: said.append('NOT LINKED ' + r.stderr[-300:])
    return name, said + [f'{time.time() - t:.0f} s']
WORK.mkdir(parents=True, exist_ok=True); names = [n for n in changes.ALL if not names or n.split()[0] in names]
with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
    for name, said in pool.map(go, names):
        print('##', name, *['   ' + s for s in said], sep='\n', flush=True)
