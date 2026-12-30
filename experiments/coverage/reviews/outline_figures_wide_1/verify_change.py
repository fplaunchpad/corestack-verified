"""verify_change.py NUMBER ...: compiles each file that a change of changes.py reaches, with its proofs, and then contract.ml, readers.ml, words.ml and premises.ml as build.sh wrote them. Prints which are refused and why."""
import pathlib, re, shutil, subprocess, sys; here = pathlib.Path(__file__).resolve().parent; native = here.parent; base = native / 'build/outline_figures'; sys.path.insert(0, str(here)); import changes
order = (native / 'outline_figures/order.txt').read_text().split()
def name(m):
    g, _, p = m.rpartition(':'); b = p.split('/')[-1]; return (f'i{g[1:]}__{b[0].upper()}{b[1:]}' if g else b), g
def one(n):
    out = native / f'build/verify_{n}'; shutil.rmtree(out, ignore_errors=True); shutil.copytree(base, out); said = []
    new = changes.changed(n, lambda f: (native / 'outline_figures' / f).read_text()); dirty = {pathlib.Path(f).stem for f in new}
    for f, t in new.items(): (out / f).write_text(t)
    for m in order + ['contract', 'readers', 'words', 'older', 'letters', 'premises']:
        b, g = name(m); text = set(re.findall(r'\b[A-Z]\w*', (out / f'{b}.ml').read_text()))
        if b in dirty or any(d[0].upper() + d[1:] in text or '__' in d and d.split('__')[1] in text for d in dirty):
            dirty.add(b); a = [str(native / 'areas/voxc'), '-O3', '-w', '-a', *(['-no-alias-deps', '-open', g, '-o', b + '.cmx'] if g else []), '-c', b + '.ml']; r = subprocess.run(a, cwd=out, capture_output=True, text=True)
            if r.returncode:
                said.append(f'{b}: ' + ' '.join((r.stdout + r.stderr).split())[:700])
                if subprocess.run([*a[:2], '-smt-assume-verified', *a[2:]], cwd=out, capture_output=True).returncode: break
    shutil.rmtree(out); return n, len(dirty), said
if __name__ == '__main__':
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(4) as p:
        for n, k, said in p.map(one, map(int, sys.argv[1:])): print(n, changes.CHANGES[n][1], f'\n   {k} files compiled,', 'all proofs hold' if not said else 'refused:\n   ' + '\n   '.join(said), flush=True)
