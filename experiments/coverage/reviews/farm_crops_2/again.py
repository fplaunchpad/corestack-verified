#!/usr/bin/env python3
"""Makes the 60 changes again on a copy: again.py BASE WORK [number ...]
BASE has native/ and a link .tools; WORK gets one folder for each change, which is taken away afterwards. Two builds run at a time.
Each change goes through build.sh as it is. A change of kind b that is stopped is tried once more with an empty contract, to see what the tests say.
The results go to WORK/results.json."""
import json, pathlib, re, shutil, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from changes_list import C
BASE, WORK = (pathlib.Path(p).resolve() for p in sys.argv[1:3]); only = set(sys.argv[3:])
KEEP = ['farm_crops', 'zones', 'trusted.py', 'areas']
def copy(to):
    (to / 'native').mkdir(parents=True); os.symlink(os.path.realpath(BASE / '.tools'), to / '.tools')
    for k in KEEP:
        (shutil.copytree if (BASE / 'native' / k).is_dir() else shutil.copy)(BASE / 'native' / k, to / 'native' / k)
def edit(to, edits):
    for file, old, new in edits:
        d = to / 'native/farm_crops'; files = [p for p in d.glob('*.ml')] if file == '*' else [d / file]; hit = 0
        for f in files:
            t = f.read_text()
            if old in t: hit += t.count(old); f.write_text(t.replace(old, new))
        if not hit: return f'no such text in {file}: {old[:60]}'
def bare(to):
    b = to / 'native/farm_crops/build.sh'; t = b.read_text(); i = t.index("cat > $out/contract.ml <<'END'\n") + len("cat > $out/contract.ml <<'END'\n"); j = t.index('\nEND\n', i)
    b.write_text(t[:i] + 'let (nothing @ total) (u : unit) : unit = u' + t[j:])
def build(to):
    r = subprocess.run([str(to / 'native/farm_crops/build.sh')], capture_output=True, text=True, env={k: v for k, v in os.environ.items() if k in ('HOME', 'PATH', 'TMPDIR')}); return r.returncode, r.stdout + '\n' + r.stderr
def why(code, said):
    if code == 0: return 'nothing'
    m = re.search(r'File "([\w.]+)", lines? ([\d-]+)[^\n]*\n(?:(?!Error).*\n)*?(Error[^\n]*(?:\n[^\n]+){0,3})', said)
    if m: return ('contract' if m[1] == 'contract.ml' else 'proof') + f' {m[1]}:{m[2]} ' + ' '.join(m[3].split())[:200]
    for l in said.split('\n'):
        if re.match(r'(examples|effects): .*[1-9]\d* (wrong|questions not)', l): return l
    for l in said.split('\n'):
        if l.startswith('WRONG') : return 'runner_test ' + l[:160]
    return 'other: ' + ' | '.join(l for l in said.split('\n') if l.strip())[-300:]
def line_of(to, r):
    m = re.match(r'(?:proof|contract) (\w+\.ml):(\d+)', r)
    if not m: return ''
    f = to / 'native/build/farm_crops' / m[1]; l = f.read_text().split('\n')[:int(m[2])] if f.exists() else []
    for x in reversed(l):
        if g := re.match(r'(?:let|and)(?:\[@[^\]]*\])* (?:rec )?\(?(\w+)', x): return g[1]
    return ''
def one(c):
    n, kind, where, edits, inp, wrong, right = c; res = dict(number=n, kind=kind, where=where, input=inp, wrong=wrong, right=right)
    to = WORK / n; shutil.rmtree(to, ignore_errors=True); copy(to); bad = edit(to, edits)
    if bad: res['error'] = bad; print(n, bad, flush=True); return res
    code, said = build(to); res['stopped'] = why(code, said); res['law'] = line_of(to, res['stopped'])
    (WORK / f'{n}.log').write_text(said)
    if kind == 'b' and res['stopped'].startswith('contract'):
        bare(to); code, said = build(to); res['without_contract'] = why(code, said); (WORK / f'{n}.bare.log').write_text(said)
    if (e := to / 'native/build/farm_crops/farm_crops').exists(): shutil.copy(e, WORK / f'{n}.exe')
    shutil.rmtree(to); print(n, res['stopped'][:150], '#', res['law'], '#', res.get('without_contract', '')[:150], flush=True); return res
if __name__ == '__main__':
    WORK.mkdir(parents=True, exist_ok=True); p = WORK / 'results.json'; old = json.loads(p.read_text()) if p.exists() else {}
    with ThreadPoolExecutor(int(os.environ.get('AT_ONCE', 2))) as pool:
        for r in pool.map(one, [c for c in C if not only or c[0] in only]): old[r['number']] = r; p.write_text(json.dumps(old, indent=1))
