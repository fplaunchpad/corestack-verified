"""python3 try.py [NUMBER...]  Makes each change of changes.py in a copy of the built folder, compiles what it can reach, contract.ml and meanings.ml, and says what stops it.
Also builds the changed program without checking proofs into OUTPUT/prog/NUMBER. Two at a time."""
import os
import pathlib, re, shutil, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
O = pathlib.Path(__file__).resolve().parent; B = O / 'base/native/build/recharge'; VOXC = O / 'base/native/areas/voxc'
sys.path.insert(0, str(O)); import changes
os.environ['VOX'] = os.environ['REPO']+'/.tools/vox/_install/bin/ocamlopt'
ORDER = [pathlib.Path(f).name for f in (O / 'base/native/recharge/order.txt').read_text().split()]; ALL = ORDER + ['contract', 'meanings']
TEXT = {m: (B / f'{m}.ml').read_text() for m in ALL + ['run']}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}
def compile_(d, m, *flags): return subprocess.run([VOXC, '-O3', *flags, '-c', m + '.ml'], cwd=d, capture_output=True, text=True)
def one(n, reps, check=True):
    texts = {}
    for f, old, new in reps:
        m = f[:-3]; s = texts.get(m, TEXT[m]); many = old.startswith('*'); old = old[1:] if many else old; k = s.count(old)
        if k == 0 or (k > 1 and not many): return f'{f}: {k} matches of {old[:50]!r}'
        texts[m] = s.replace(old, new)
    found = set(texts)
    while more := {m for m in ALL if NEEDS[m] & found} - found: found |= more
    said = []
    for kind in (['proof'] if check else []) + ['prog']:
        d = O / 'w' / f'{n}_{kind}'; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
        for m in ALL + ['run']:
            for e in ('ml', 'mli', 'cmi', 'cmx', 'o'):
                p = B / f'{m}.{e}'
                if p.exists() and (m not in found or e in ('ml', 'mli')): shutil.copy2(p, d)
        for m, s in texts.items(): (d / f'{m}.ml').write_text(s)
        if kind == 'proof':
            broken = set()
            for m in ALL:
                if m not in found: continue
                if broken and m not in ('contract', 'meanings') : pass
                r = compile_(d, m, '-w', '+228-222-226', '-warn-error', '+228')
                if r.returncode:
                    e = r.stderr; at = e.find('Error'); line = re.findall(r'line[s]? (\d+)', e[:at])[-1:]; near = ''
                    if line:
                        L = (d / f'{m}.ml').read_text().split('\n'); k = int(line[0]) - 1
                        while k >= 0 and not (h := re.match(r'(?:let|and)\S*(?: rec)? \(?(\w+)', L[k])): k -= 1
                        near = h[1] if k >= 0 else ''
                    said.append(f'{m}.{near}: {e[at:at+110]!r}'); broken.add(m)
                    # go on without the proof of this file, so that later files are seen too
                    r = compile_(d, m, '-smt-assume-verified', '-w', '-a')
                    if r.returncode: said.append(f'{m} does not type: {r.stderr[-200:]!r}'); break
            shutil.rmtree(d)
        else:
            for m in ORDER:
                if m in found:
                    r = compile_(d, m, '-smt-assume-verified', '-w', '-a')
                    if r.returncode: said.append(f'program {m} not built {r.stderr[-300:]!r}'); break
            r = subprocess.run([VOXC, '-O3', '-w', '-a', *[m + '.cmx' for m in ORDER], 'run.ml', '-o', 'recharge'], cwd=d, capture_output=True, text=True)
            if r.returncode: said.append('not linked ' + r.stderr[-200:])
            else: (O / 'prog').mkdir(exist_ok=True); shutil.copy2(d / 'recharge', O / 'prog' / n)
            shutil.rmtree(d)
    return ' | '.join(said) or 'NOTHING STOPS IT'
if __name__ == '__main__':
    want = sys.argv[1:]; jobs = [(n, reps) for n, k, w, reps in changes.A if not want or n in want]
    with ThreadPoolExecutor(2) as pool:
        for (n, _), r in zip(jobs, pool.map(lambda j: one(*j), jobs)): print(n, r, sep='\t', flush=True)
