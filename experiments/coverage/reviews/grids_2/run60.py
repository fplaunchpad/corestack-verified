#!/usr/bin/env python3
"""Makes the changes of changes60.py on a copy that build.sh has built, and says what sees each: run60.py BASE [NAMES] > out
BASE has native/grids with native/build/grids. Every file is compiled with its proofs; one that fails is compiled again without, so all that fail are listed.
Kind b is then run as the definition alone against examples.py, and when that finds nothing against runner_test.py with the code changed too."""
import sys, pathlib, subprocess, shutil, json, threading
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode = True
me = pathlib.Path(__file__).resolve().parent; base = pathlib.Path(sys.argv[1]).resolve()
sys.path[:0] = [str(me), str(base / 'native/grids')]
import breaks as B
from changes60 import C
def chain(tag, changes, past):
    dir = B.folder('rev2', tag); again = B.copied(dir, B.altered(tag, changes)); failed = []
    for m in again:
        c = B.compiled(dir, [m], again if m in past else ())
        if c:
            failed.append((m, ''.join(c[1]), c[2][:90])); d = B.compiled(dir, [m], [m])
            if d: failed.append((m, ''.join(d[1]), 'ALSO WITHOUT PROOFS ' + d[2][:120])); break
    shutil.rmtree(dir); return failed
def one(n):
    k, where, ch, *_ = C[n]; r = dict(n=n, kind=k, where=where)
    if any(f == 'run' for f, *_ in ch): r['runner'] = B.tested('rev2t', n, ch); return r
    r['failed'] = chain(n, ch, B.CODE_FILES if k in 'ab' else ())
    spec = [c for c in ch if not c[0].startswith('plain')]
    if k == 'b' or 'shared' in where:
        r['examples'] = B.tested('rev2e', n, ('examples', spec + B.SLOW))
        if not r['examples'][0]: r['runner'] = B.tested('rev2r', n, ('runner_test', ch, ''))
    return r
if __name__ == '__main__':
    names = sys.argv[2:] or list(C)
    with ThreadPoolExecutor(2) as p:
        for r in p.map(one, names): print(json.dumps(r), flush=True)
