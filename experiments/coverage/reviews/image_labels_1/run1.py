"""run1.py COPY SLOT ID... : applies the changes ID of patches.py to a fresh copy and says how far each comes."""
import sys, pathlib, subprocess, hashlib, re, os, shutil, json, time
B = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(B)); import patches
src = pathlib.Path(sys.argv[1]).resolve(); slot = sys.argv[2]; ids = sys.argv[3:] or list(patches.P)
env = {'HOME': os.environ['HOME'], 'TMPDIR': str(B / 'tmp'), 'PATH': '/opt/homebrew/bin:/usr/bin:/bin'}
def sh(cmd, cwd, t=1500, **e):
    r = subprocess.run(cmd, cwd=cwd, env=env | e, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=t); return r.returncode, r.stdout
for id in ids:
    p = patches.P[id]; d = B / f'slot{slot}'
    if d.exists(): shutil.rmtree(d)
    d.mkdir(); (d / '.tools').symlink_to(__import__('os').environ['REPO']+'/.tools')
    (d / 'native').mkdir()
    for f in ('image_labels', 'images', 'watershed_texts', 'zones', 'areas'): shutil.copytree(src / 'native' / f, d / 'native' / f)
    shutil.copy(src / 'native/trusted.py', d / 'native')
    (d / 'reference').mkdir(); shutil.copytree(src / 'reference/image_labels', d / 'reference/image_labels')
    n = d / 'native'; bs = n / 'image_labels/build.sh'; sums = []
    for f, old, new in p['edits']:
        q = n / f; t = q.read_text()
        if old not in t: print(id, 'NO TEXT', f, repr(old[:90])); break
        if f != 'image_labels/build.sh': sums.append((f, hashlib.sha256(q.read_bytes()).hexdigest()))
        q.write_text(t.replace(old, new))
    else:
        t = bs.read_text()
        for f, h in sums: t = t.replace(h, hashlib.sha256((n / f).read_bytes()).hexdigest())
        bs.write_text(t); start = time.time(); out = {}
        full = p.get('full'); c, o = sh([str(bs)], n, ONLY='' if full else 'proof'); out['build'] = c; log = o
        if not full and c == 0:
            files = re.search(r'^files="([^"]*)"', t, re.M).group(1).split(); cm = []
            for m in files:
                if m == 'watershed_texts/text_laws': break
                cm.append(m.split('/')[-1] + '.cmx')
            b = n / 'build/image_labels'; c, o = sh([str(n / 'areas/voxc'), '-O3', '-w', '+228-222', *cm, 'run.ml', '-o', 'image_labels'], b, VOX=__import__('os').environ['REPO']+'/.tools/vox/_install/bin/ocamlopt'); log += o; out['link'] = c
            for name, cmd in (('examples', ['examples.py']), ('effects', ['effects.py']), ('reference', ['against_reference.py', '4', '50']), ('reference_big', ['against_reference.py', '1', '2000'])):
                a = [str(b / 'image_labels')] if 'reference' not in name else cmd[1:]
                c, o = sh(['/opt/homebrew/bin/python3', '-I', '-B', str(n / 'image_labels' / cmd[0]), *a], n); out[name] = c; log += f'\n== {name}\n' + o
            shutil.copy(b / 'image_labels', B / f'bin/{id}')
        (B / f'logs/{id}.txt').write_text(log); tail = [l for l in log.splitlines() if l.strip()][-1:] 
        if c: err = [l for l in log.splitlines() if 'rror' in l or 'WRONG' in l or 'File "' in l]; tail = err[:3] or tail
        print(id, json.dumps(out), round(time.time() - start), ' | '.join(x[:150] for x in tail), flush=True)
