"""Which programs of build/r_alike the written answers with the added ones find; first the program without a change."""
import pathlib, subprocess, sys; from concurrent.futures import ThreadPoolExecutor
N = pathlib.Path(__file__).resolve().parent.parent; X = N / 'build/r_pack/native/pattern_engine/examples.py'
def one(k):
    p = N / 'build' / ('r_base' if k == 'base' else f'r_alike/{k}') / 'pattern_engine'
    if not p.exists(): return k, 'no program', ''
    r = subprocess.run(['python3', '-I', '-B', X, p, 'written'], capture_output=True, text=True); l = (r.stdout + r.stderr).strip().split('\n')
    return k, 'passes' if not r.returncode else 'found', ' / '.join(x[:110] for x in l if x.startswith('WRONG'))[:400] + ' ... ' + l[-1][-60:]
if __name__ == '__main__':
    with ThreadPoolExecutor(8) as p:
        for r in p.map(one, ['base', *range(1, 35)]): print(*r, sep=' ; ')
