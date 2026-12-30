"""screen.py : builds the program with each change, on trust, and asks the answers written out by the author and my own questions."""
import pathlib, shutil, subprocess, sys; from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import alike, mk; N = mk.N; base = N / 'build/r_base'; W = N / 'build/r_alike'
def one(k):
    words, edits = alike.A[k]; out = W / str(k); shutil.rmtree(out, ignore_errors=True); shutil.copytree(base, out)
    for f, a, b in edits:
        p = out / f.split('/')[-1]; t = p.read_text()
        if t.count(a) != 1: return k, words, f'PATCH {f} {t.count(a)} {a[:50]}'
        p.write_text(t.replace(a, b))
    order = [m.split('/')[-1] for m in (N / 'pattern_engine/order.txt').read_text().split()]; order = order[:order.index('text_laws')]; first = min(order.index(f.split('/')[-1][:-3]) for f, _, _ in edits)
    v = str(N / 'areas/voxc')
    for b in order[first:]:
        r = mk.sh([v, '-O3', '-w', '-222-228', '-smt-assume-verified', '-c', b + '.ml'], out)
        if r.returncode: return k, words, 'COMPILE ' + b + r.stderr[-700:]
    r = mk.sh([v, '-O3', '-w', '-222-228', *[b + '.cmx' for b in order], 'run.ml', '-o', 'pattern_engine'], out)
    if r.returncode: return k, words, 'LINK ' + r.stderr[-500:]
    r = subprocess.run(['python3', '-I', str(N / 'pattern_engine/examples.py'), str(out / 'pattern_engine'), 'written'], capture_output=True, text=True); s = r.stdout + r.stderr
    m = subprocess.run(['python3', str(N / 'zz_review/mine.py'), str(out / 'pattern_engine'), '77', '1500'], capture_output=True, text=True).stdout.split('\n')[0]
    return k, words, 'found by an example' if r.returncode else 'NO EXAMPLE FINDS IT', s.strip()[-230:].replace('\n', ' | '), m[:32]
if __name__ == '__main__':
    ks = [int(a) for a in sys.argv[1:]] or list(alike.A)
    with ThreadPoolExecutor(11) as p:
        for r in p.map(one, ks): print(*r, sep=' ; ', flush=True)
