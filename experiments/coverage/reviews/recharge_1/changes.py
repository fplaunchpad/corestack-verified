"""Makes each change of changes_def.py alone in a copy, checks it as build.sh does, and writes results.json.
   changes.py NATIVE OUT [number ...]     NATIVE: a folder native in which recharge/build.sh has run."""
import json, os, pathlib, re, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
import importlib
CH = importlib.import_module(os.environ.get('CHANGES', 'changes_def')).CH
nat = pathlib.Path(sys.argv[1]).resolve(); out = pathlib.Path(sys.argv[2]).resolve(); out.mkdir(exist_ok=True)
here = nat / 'recharge'; built = nat / 'build/recharge'; vox = nat / 'areas/voxc'
os.environ.setdefault('VOX', str(nat.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
order = [l.split('/')[-1] for l in (here / 'order.txt').read_text().split()]; own = [l for l in (here / 'order.txt').read_text().split() if '/' not in l]
text = {m: (here / f'{m}.ml').read_text() for m in own + ['run']}; text['contract'] = (built / 'contract.ml').read_text()
caps = {m: re.compile(r'\b' + m.capitalize() + r'\b') for m in own}
def one(c):
    n, kind, what, patches = c; t0 = time.time(); d = out / n; shutil.rmtree(d, ignore_errors=True); shutil.copytree(built, d)
    new = dict(text)
    for f, a, b in patches:
        m = f[:-3]; assert a in new[m], (n, f, a); new[m] = new[m].replace(a, b)
    again = [m for m in new if new[m] != text[m]]; seen = set(again)
    for m in own + ['contract', 'run']:
        if m not in seen and any(caps[k].search(new[m]) for k in seen if k in caps): seen.add(m)
    todo = [m for m in own if m in seen] + (['contract'] if 'contract' in seen else [])
    for m in new: (d / f'{m}.ml').write_text(new[m])
    r = dict(number=n, kind=kind, what=what, compiles=True, stopped_by='', said='')
    for m in todo:
        for tries in range(2):
            p = subprocess.run([vox, *'-O3 -w +228-222-226 -warn-error +228 -c'.split(), f'{m}.ml'], cwd=d, capture_output=True, text=True)
            if p.returncode == 0: break
        if p.returncode:
            e = p.stderr; at = e.find('Error'); r.update(compiles=False, stopped_by='the contract in build.sh' if m == 'contract' else 'a proof', said=f"{m} line {(re.findall(r'line[s]? (\d+)', e[:at]) or ['?'])[-1]}: {e[at:at+160]!r}"); break
    if r['compiles']:
        p = subprocess.run([sys.executable, '-I', here / 'marks.py', *[f'{m}.ml' for m in own], 'contract.ml', '--', 'real_spec.ml', 'walk_spec.ml', 'maps_spec.ml'], cwd=d, capture_output=True, text=True) if 'MARKS' in os.environ else None
        if p and p.returncode: r.update(stopped_by='marks.py', said=p.stdout[-200:])
        p = subprocess.run([vox, *'-O3 -w +228-222-226 -warn-error +228'.split(), *[f'{m}.cmx' for m in order], 'run.ml', '-o', 'recharge'], cwd=d, capture_output=True, text=True)
        if p.returncode: r.update(compiles=False, stopped_by='link', said=p.stderr[-200:])
        else:
            for t in ('examples', 'effects', 'runner_test'):
                p = subprocess.run([sys.executable, '-I', here / f'{t}.py', d / 'recharge'], capture_output=True, text=True, env=os.environ | ({'FIRST': '1'} if t == 'runner_test' else {}))
                if p.returncode: r.update(stopped_by=t + '.py', said=(p.stdout.strip().split('\n')[0][:200] + ' ... ' + p.stdout.strip().split('\n')[-1][:80])); break
            else: r['stopped_by'] = 'nothing'
    r['seconds'] = round(time.time() - t0); json.dump(r, open(out / f'{n}.json', 'w')); 
    if r['stopped_by'] in ('a proof', 'the contract in build.sh'): shutil.rmtree(d)
    print(r['number'], r['kind'], '|', what, '|', r['stopped_by'], '|', r['said'][:230], r['seconds'], flush=True); return r
if __name__ == '__main__':
    pick = sys.argv[3:]; work = [c for c in CH if not pick or c[0] in pick]
    with ThreadPoolExecutor(int(os.environ.get('WORKERS', '2'))) as pool: list(pool.map(one, work))
