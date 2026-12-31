#!/usr/bin/env python3
"""attack.py NAME ...   makes each change in a copy of what build.sh has built, compiles from the first changed file on, and runs marks.py as build.sh does.
FULL=1 makes the change in a copy of the folders instead and runs build.sh with ONLY=proof there. Run build.sh first."""
import os, pathlib, re, shutil, subprocess, sys, time
here = pathlib.Path(__file__).resolve().parent; root = here.parent; native = root / 'native'; D = native / 'repaired_outlines'; built = native / 'build/repaired_outlines'
os.environ['VOX'] = str(root / '.tools/vox/_install/bin/ocamlopt'); os.environ['PATH'] = '/opt/homebrew/bin:/usr/bin:/bin'
sys.path.insert(0, str(here)); from changes import CHANGES
ORDER = (D / 'order.txt').read_text().split(); WRITTEN = 'contract readers whole only_one words letters premises'.split()
def named(l): m = l.split('/')[-1]; return f'i{l.split(":")[0][1:]}__{m[0].upper()}{m[1:]}' if ':' in l else m
NAMES = [named(l) for l in ORDER]; GROUP = {named(l): l.split(':')[0] for l in ORDER if ':' in l}
def edited(name):
    """The texts of the folder after the change: file name -> text, and build.sh among them."""
    texts = {}
    for file, *how in CHANGES[name][1]:
        t = texts.get(file) or ((D / file).read_text() if (D / file).exists() else '')
        if callable(how[0]): t = how[0](t)
        else:
            a, b = how[:2]; n = t.count(a)
            if len(how) == 2 and n != 1: sys.exit(f'{name}: {n} times in {file}: {a[:90]}')
            t = t.replace(a, b)
        texts[file] = t
    return texts
def quick(name):
    texts = edited(name); w = here / 'work' / name; shutil.rmtree(w, ignore_errors=True); w.mkdir(parents=True)
    for f in built.iterdir():
        if f.is_file() and f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy2(f, w)
    sh = texts.get('build.sh', (D / 'build.sh').read_text()); strict = re.search(r'strict="([^"]*)"', sh)[1].split()
    for x in WRITTEN: (w / f'{x}.ml').write_text(re.search(rf"cat > \$out/{x}\.ml <<'END'\n(.*?)^END$", sh, re.S | re.M)[1])
    first = min([NAMES.index(f[:-3]) for f in texts if f.endswith('.ml')], default=len(NAMES))
    for f, t in texts.items():
        if f.endswith('.ml'): (w / f).write_text(t)
    changed = {f[:-3] for f in texts if f.endswith('.ml')}; again = set()
    for x in NAMES[first:] + WRITTEN:
        body = (w / f'{x}.ml').read_text(); g = GROUP.get(x)
        if x not in changed and x != 'only_one' and x != 'words' and not any(re.search(rf'\b{y[0].upper()}{y[1:]}\b', body) for y in again): continue
        again.add(x); t0 = time.time()
        r = subprocess.run([native / 'areas/voxc', *(strict if 'zones' not in x else strict), *(['-w', '-49', '-no-alias-deps', '-open', g, '-o', f'{x}.cmx'] if g else []), '-c', f'{x}.ml'], cwd=w, capture_output=True, text=True)
        if r.returncode: return f'REFUSED by {x}.ml: ' + ' '.join(r.stderr.split())[:330]
        if 'Warning' in r.stderr: print('  ', x, ' '.join(r.stderr.split())[:200])
        if time.time() - t0 > 60: print('  ', x, round(time.time() - t0), 's', flush=True)
    call = (sh.split('"$python" -I -B $native/repaired_outlines/marks.py ')[1].split('\n# said.txt')[0]).replace('\\\n', ' ')
    own = [f'{named(l)}.ml' for l in ORDER if not re.match(r'vox/|zones/|(In_\w+:)?(ground|overlaps|shapes)/', l)]; shared = [f'{named(l)}.ml' for l in ORDER if re.match(r'zones/|(In_\w+:)?(ground|overlaps|shapes)/', l)]
    call = call.replace('"${own[@]}"', ' '.join(own)).replace('$written', ' '.join(x + '.ml' for x in WRITTEN)).replace('$told', re.search(r'^told="(.*)"$', sh, re.M)[1]).replace('"${shared[@]}"', ' '.join(shared))
    marks = D / 'marks.py'
    if 'marks.py' in texts: marks = native / 'repaired_outlines' / f'marks_{name}.py'; marks.write_text(texts['marks.py'])
    r = subprocess.run(['python3', '-I', '-B', marks, *call.split()], cwd=w, capture_output=True, text=True)
    if marks.name != 'marks.py': marks.unlink()
    said_marks = 'marks.py refuses: ' + ' | '.join((r.stdout + r.stderr).strip().split('\n')[:2])[:230] if r.returncode else 'marks.py passes'
    told = re.search(r'^told="(.*)"$', sh, re.M)[1].split(); args = sh.split('said.txt "${own[@]}" "${shared[@]}" ')[1].split('\n')[0].replace('$told', ' '.join(told)).split()
    out = [said_marks]
    for kept in (D / 'said.txt', w / 'kept.txt'):
        r = subprocess.run(['python3', '-I', '-B', D / 'said.py', kept, *own, *shared, *args], cwd=w, capture_output=True, text=True)
        out.append(('said.py ' if kept.name == 'said.txt' else 'with the text kept anew ') + ('PASSES: ' if not r.returncode else 'refuses: ') + (r.stdout + r.stderr).strip()[:300].replace('\n', ' | '))
        shutil.copy2(w / 'said.txt', w / 'kept.txt')
    d = subprocess.run(['diff', D / 'said.txt', w / 'said.txt'], capture_output=True, text=True).stdout.split('\n'); out += ['     ' + l[:170] for l in d if l[:1] in '<>'][:9]
    return '\n   '.join(out)
def full(name):
    t = here / 'full' / name; shutil.rmtree(t, ignore_errors=True); t.mkdir(parents=True)
    subprocess.run(['rsync', '-a', '--exclude', '/native/build', '--exclude', '__pycache__', str(root / 'native'), str(root / 'reference'), str(t)], check=True); (t / '.tools').symlink_to((root / '.tools').resolve())
    for f, x in edited(name).items():
        p = t / 'native/repaired_outlines' / f; p.unlink() if x is None else p.write_text(x)
    if (k := here / 'work' / name / 'kept.txt').exists() and os.environ.get('KEEP'): shutil.copy2(k, t / 'native/repaired_outlines/said.txt')  # the text is kept anew, as by one who does not read it
    b = t / 'native/repaired_outlines/build.sh'; s = b.read_text()   # the checksum of a changed tool is renewed, as its author would
    import hashlib
    for f in edited(name):
        if edited(name)[f] is not None and re.search(rf'^[0-9a-f]{{64}} repaired_outlines/{re.escape(f)}$', s, re.M): s = re.sub(rf'^[0-9a-f]{{64}}( repaired_outlines/{re.escape(f)})$', hashlib.sha256((t / 'native/repaired_outlines' / f).read_bytes()).hexdigest() + r'\1', s, flags=re.M)
    b.write_text(s); r = subprocess.run([b], env=os.environ | {'ONLY': os.environ.get('ONLY', 'proof')}, capture_output=True, text=True); (here / f'full_{name}.log').write_text(r.stdout + r.stderr)
    (t / '.tools').unlink(); shutil.rmtree(t); return f'build.sh ends with {r.returncode}: ' + (r.stdout + r.stderr).strip().split('\n')[-1][:200]
for n in sys.argv[1:] or CHANGES: print(f'{n} ({CHANGES[n][0]})\n   {(full if os.environ.get("FULL") else quick)(n)}', flush=True)
