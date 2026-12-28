"""Applies one change (or all) to a copy of BASE and compiles what comes after it. usage: try.py CHANGES.py BASE OUT [NUMBER ...]
A change is (number, 'code'|'both', name, [(file, old, new), ...], [inputs]). BASE holds native/ with a finished build."""
import importlib.util, json, os, pathlib, shutil, subprocess, sys
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('changes', sys.argv[1]); C = importlib.util.module_from_spec(spec); spec.loader.exec_module(C)
base, out = pathlib.Path(sys.argv[2]).resolve(), pathlib.Path(sys.argv[3]).resolve(); want = set(sys.argv[4:])
order = [l.split('/')[-1] for l in (base/'native/near/order.txt').read_text().split()]
PY = 'REPOSITORY/.tools/venv/bin/python'
for num, where, name, patch, inputs in C.CHANGES:
    if want and str(num) not in want: continue
    d = out/f'c{num}'; shutil.rmtree(d, ignore_errors=True); shutil.copytree(base/'native', d/'native', symlinks=True); (d/'.tools').symlink_to(base/'.tools')
    n, b = d/'native/near', d/'native/build/near'; bad = None; first = len(order)
    for f, old, new in patch:
        t = (n/f).read_text()
        if t.count(old) != 1: bad = f'patch: {f} has it {t.count(old)} times'; break
        (n/f).write_text(t.replace(old, new)); shutil.copy(n/f, b/f)
        if f != 'run.ml': first = min(first, order.index(f[:-3]))
    if bad: print(num, name, bad, flush=True); continue
    stop = ''
    for m in order[first:]:
        r = subprocess.run([d/'native/areas/voxc', '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', m+'.ml'], cwd=b, capture_output=True, text=True)
        if r.returncode: stop = m; err = r.stderr; break
    if stop: print(json.dumps(dict(n=num, where=where, name=name, compiles=False, at=stop, err=' '.join(err.split())[:260])), flush=True); shutil.rmtree(d); continue
    cmx = [m+'.cmx' for m in order]
    for m, o in ('run', 'near'), ('edges', 'edges'):
        r = subprocess.run([d/'native/areas/voxc', '-O3', *cmx, m+'.ml', '-o', o], cwd=b, capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr)
    res = []
    for q in inputs:
        (d/'in').write_bytes(q.encode()); got = []
        for w in base, d: r = subprocess.run([w/'native/build/near/near', d/'in', d/'o'], capture_output=True, text=True); got.append((r.returncode, (d/'o').read_text()[:200]))
        res.append((q[:200], 'right', got[0], 'changed', got[1]))
    e = subprocess.run([b/'edges'], capture_output=True, text=True); t = subprocess.run([PY, n/'runner_test.py'], capture_output=True, text=True)
    print(json.dumps(dict(n=num, where=where, name=name, compiles=True, edges=e.returncode, tests=t.returncode, said=(t.stdout+t.stderr).strip()[-250:], results=res)), flush=True)
