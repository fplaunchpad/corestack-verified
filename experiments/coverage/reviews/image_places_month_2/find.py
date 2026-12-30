"""Which of the changes of changes2.py do the examples by hand of month_et find? The proofs are left out here: each file is taken on trust, and the changed program answers the questions.   find.py [NUMBER ...]"""
import os, pathlib, shutil, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import alike2 as a
from changes2 import CHANGES
sys.path.insert(0, str(a.CHAINS['et'][0])); sys.modules.pop('examples', None); sys.modules.pop('model', None); import examples
HAND = examples.by_hand(); LINES = [examples.text(q) for _, _, q, _ in HAND]; WANT = [examples.text(w) for *_, w in HAND]
def one(name):
    texts = a.altered(CHANGES[name]); names = [n for n, _, _ in a.FILES['et']]; first = min(names.index(x) for x in texts if x in names)
    with tempfile.TemporaryDirectory(prefix='alike') as d:
        d = pathlib.Path(d); [shutil.copy2(f, d) for f in a.base('et').iterdir() if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o')]
        for x, path, group in a.FILES['et'][first:]:
            (d / f'{x}.ml').write_text(texts.get(x, a.TEXT[path])); r = a.run(d, x, group, ['-smt-assume-verified'])
            if r.returncode: return name, f'{x} does not compile: {r.stderr[-300:]}'
        r = a.link(d)
        if r.returncode: return name, r.stderr[-300:]
        got = a.ask(d / 'program', LINES); w = [h[:2] for h, g, b in zip(HAND, got, WANT) if g != b]; return name, f'{len(w)} of {len(LINES)} examples by hand find it: {w[:2]}'
asked = sys.argv[1:]
with ThreadPoolExecutor(int(os.environ.get('POOL', '4'))) as pool:
    for n, s in pool.map(one, [n for n in CHANGES if not asked or n.split()[0] in asked]): print(n[:110], '|', s, flush=True)
