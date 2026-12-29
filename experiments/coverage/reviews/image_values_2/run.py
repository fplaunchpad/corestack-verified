"""Applies changes to a clone of the built folder, compiles again what follows, and runs the tests. run.py [NUMBER ...]
BASE is a copy of the repository in which native/image_values/build.sh has run. The proofs of build.sh, marks.py and the tests are called as build.sh does.
Words of build.sh are changed in the files that it writes (contract.ml words.ml letters.ml premises.ml)."""
import os, pathlib, re, shutil, subprocess, sys
HERE = pathlib.Path(__file__).resolve().parent; BASE = pathlib.Path(os.environ.get('BASE', HERE/'base')); B = BASE/'native/build/image_values'; N = BASE/'native'
sys.path.insert(0, str(HERE)); from changes import CHANGES
PY = '/opt/homebrew/bin/python3'; STRICT = '-O3 -w +228-222 -warn-error +228'.split()
ORDER = (N/'image_values/order.txt').read_text().split(); GEN = ['contract', 'words', 'letters', 'premises']
def sh(*a, cwd=None, env=None): return subprocess.run([str(x) for x in a], cwd=cwd, capture_output=True, text=True, env={**os.environ, 'TMPDIR': str(HERE/'tmp'), **(env or {})})
def go(c):
    no, group, what, edits = c; W = HERE/f'work/{no}'; shutil.rmtree(W, ignore_errors=True); subprocess.run(['cp', '-cRP', B, W], check=True)
    T = HERE/f'work/{no}_t'; shutil.rmtree(T, ignore_errors=True); T.mkdir()
    for f in ('model.py', 'examples.py', 'effects.py'): shutil.copy(N/'image_values'/f, T)
    touched = set()
    for e in edits:
        f, old, new = e[:3]; many = e[3] if len(e) > 3 else 1; p = (T if f.endswith('.py') else W)/f; s = p.read_text(); n = s.count(old)
        if many != n: return f'{no}: PATCH {f}: {n} times: {old[:80]}'
        p.write_text(s.replace(old, new)); touched.add(f[:-3])
    first = min([i for i, m in enumerate(ORDER) if m.split('/')[-1] in touched] + [len(ORDER)]); say = []
    for m in ORDER[first:] + GEN:
        b = m.split('/')[-1]; flags = STRICT if not m.startswith('zones/') else '-O3 -w -222-228'.split()
        r = sh(N/'areas/voxc', *flags, '-c', b + '.ml', cwd=W)
        if r.returncode:
            t = re.sub(r'\s+', ' ', r.stderr); l = re.search(r'line[s]? (\d+)', t); src = (W/(b+'.ml')).read_text().split('\n'); k = int(l[1]) - 1 if l else 0
            while k and not src[k].startswith('let'): k -= 1
            say.append(f'REFUSED {b}: {src[k][:70]} // {t[-230:]}'); break
    else:
        own = [m.split('/')[-1] + '.ml' for m in ORDER if not m.startswith(('vox/', 'zones/'))]; shared = [m.split('/')[-1] + '.ml' for m in ORDER if m.startswith('zones/')]
        r = sh(PY, '-I', '-B', N/'image_values/marks.py', *own, *[g + '.ml' for g in GEN], '--', *shared, '--', 'words.ml', 'letters.ml', '--', *'plain.ml common_plain.ml root_plain.ml plain_values.ml rule_plain.ml tanh_spec.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml bit_laws.ml heart_laws.ml -- Question_spec.reply'.split(), cwd=W)
        say.append('proofs accepted, marks ' + ('ok' if r.returncode == 0 else 'REFUSED ' + r.stdout[:300]))
        cmx = []
        for m in ORDER:
            if m == 'watershed_texts/text_laws': break
            cmx.append(m.split('/')[-1] + '.cmx')
        r = sh(N/'areas/voxc', *STRICT, *cmx, 'run.ml', '-o', 'image_values', cwd=W)
        if r.returncode: say.append('LINK ' + r.stderr[-200:])
        else:
            P = W/'image_values'
            for name, a in (('literal examples', (T/'examples.py', P, 0)), ('all examples', (T/'examples.py', P)), ('effects', (T/'effects.py', P))):
                r = sh(PY, '-I', '-B', *a); bad = re.findall(r'^WRONG.*\n.*\n.*', r.stdout, re.M); say.append(f'{name}: ' + ('pass' if r.returncode == 0 else 'FOUND ' + (r.stdout + r.stderr)[-150:].strip() + ' || ' + ' '.join((bad or [''])[0].split())[:260]))
            if group == 'everywhere':       # the model of the author, unchanged
                r = sh(PY, '-I', '-B', N/'image_values/examples.py', P); say.append('unchanged model: ' + r.stdout.strip().split('\n')[-1][-60:])
            for seed, count in ((4, 50), (1, 2000)):
                r = sh(PY, '-I', '-B', N/'image_values/against_reference.py', seed, count, env={'IMAGE_VALUES': str(P), 'REFERENCE': str(BASE/'reference/image_values')}); say.append(f'second program {seed} {count}: ' + r.stdout.strip().split('\n')[-1] + ' ' + r.stderr[-100:])
            q = QUESTION.get(no)
            if q:
                for l in q:
                    (W/'q').write_text(l + '\n'); sh(P, W/'q', W/'a'); sh(B/'image_values', W/'q', W/'b'); say.append(f'input {l} | changed: {(W/"a").read_text().strip()} | right: {(W/"b").read_text().strip()}')
    if not os.environ.get('KEEP'): shutil.rmtree(W); shutil.rmtree(T)
    return f'{no} [{group}] {what}\n   ' + '\n   '.join(say)
try: from changes import QUESTION
except ImportError: QUESTION = {}
if __name__ == '__main__':
    want = sys.argv[1:]
    for c in CHANGES:
        if not want or c[0] in want: print(go(c), flush=True)
