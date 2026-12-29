#!/usr/bin/env python3
"""Makes the changed versions of the drawn proofs from mistakes/PROOF.py.
    plant.py ROOT patches          ROOT is a copy of the commit. Writes patches/PROOF_KIND_DEPTH.diff for each mistake and depth
    plant.py ROOT make PROOF KIND DEPTH DIR     changes the files of the proof below DIR, a copy of ROOT/native/PROOF
Depth 1 is the code alone, 2 adds the definition, 3 adds the second statement and the laws."""
import difflib, importlib.util, pathlib, posixpath, sys
HERE = pathlib.Path(__file__).resolve().parent
def load(proof):
    s = importlib.util.spec_from_file_location(proof, HERE / 'mistakes' / (proof + '.py')); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
def changed(root, proof, kind, depth):
    "The changed files of a proof: name, text before, text after."
    base = pathlib.Path(root) / 'native' / proof; new = {}
    for d, name, old, by, *n in load(proof).M[kind]:
        if d > depth: continue
        t = new.get(name) or (base / name).read_text(); want = n[0] if n else 1
        assert t.count(old) == want, (proof, kind, name, t.count(old), old); new[name] = t.replace(old, by)
    return {k: ((base / k).read_text(), v) for k, v in new.items()}
if __name__ == '__main__':
    root, what, *rest = sys.argv[1:]
    if what == 'make':
        proof, kind, depth, to = rest
        for k, (_, v) in changed(root, proof, int(kind), int(depth)).items(): (pathlib.Path(to) / k).write_text(v)
    else:
        out = HERE / 'patches'; out.mkdir(exist_ok=True)
        for f in sorted((HERE / 'mistakes').glob('*.py')):
            for kind in sorted(load(f.stem).M):
                for depth in (1, 2, 3):
                    t = ''.join(''.join(difflib.unified_diff(a.splitlines(True), b.splitlines(True), posixpath.normpath(f'a/native/{f.stem}/{k}'), posixpath.normpath(f'b/native/{f.stem}/{k}'))) for k, (a, b) in sorted(changed(root, f.stem, kind, depth).items()))
                    (out / f'{f.stem}_{kind:02}_{depth}.diff').write_text(t)
