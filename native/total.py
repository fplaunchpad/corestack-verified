#!/usr/bin/env python3
"""Asks the compiler which functions of the compiled proofs are total, and lists those that are not.

    total.py [FOLDER ...]        the folders with compiled files; without one, all under native/build

A function that is not total can raise or run for ever, and then what its type says about the result says nothing. Vox refuses such a one inside a
proof, but not a last theorem that nothing uses. This reads the types in the compiled files, in modules at any depth, so it sees only what was built.
A constant is made when the program starts, and the compiler calls it total even when it raises then. So a constant that is only a statement is listed too.
Code that is not total is listed as `only if it ends`: its promise holds when it gives a result. Only a theorem that is not total is an error."""
import itertools, os, pathlib, re, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parent; compiler = os.environ.get('VOX', str(root.parent / '.tools/vox/_install/bin/ocamlopt'))
LIBRARY = ('vox_', 'borrow_iarray', 'owned_array')  # the array library of others, which build.sh knows by its checksum

def values(folder):
    """(module, name, type) of each value in the compiled files of [folder]."""
    names = sorted(p.stem[0].upper() + p.stem[1:] for p in folder.glob('*.cmi') if not p.stem.startswith(LIBRARY) and '-' not in p.stem and p.with_suffix('.cmx').exists())
    if not names: return
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as d:
        ask = pathlib.Path(d) / 'ask.ml'
        while names:
            n = names.pop(0)
            # A part of a pack is only seen from inside. A module that takes another as an argument cannot be included.
            for text, pack in itertools.product((f'struct include {n} end', n), ([], ['-for-pack', folder.name.removesuffix('_part').capitalize()])):
                ask.write_text(f'module type T = module type of {text}\n')
                r = subprocess.run([compiler, '-extension', 'refinement_types', '-extension', 'small_numbers', '-i', '-I', '.', *pack, ask], cwd=folder, capture_output=True, text=True, stdin=subprocess.DEVNULL)
                if not r.returncode: break
            if r.returncode: yield n, None, r.stderr.strip().split('\n')[-1][:200]; continue
            names[:0] = re.findall(rf'\bmodule \S+ = ({re.escape(n)}\.[\w.]+)', r.stdout)  # a module inside is printed as its name only
            parts = re.split(r'(?:^|\bsig)\s*(?:val|external) (\S+|\( \S+ \)) :', r.stdout, flags=re.M)[1:]
            for name, type_ in zip(parts[::2], parts[1::2]):
                yield n, name, ' '.join(re.split(r'^ *(?:type|module|exception)\b|\bend\b', type_, flags=re.M)[0].split())

def promises(type_):
    """The result, behind the last arrow outside brackets, has a condition."""
    depth = last = 0
    for i, c in enumerate(type_):
        depth += (c in '({[') - (c in ')}]')
        if not depth and type_.startswith('->', i): last = i + 2
    return bool(re.match(r'\(?\{\w+ : ', type_[last:].strip()))

def fault(type_):
    if not re.search(r'@@ (?:\w+ )*total\b', type_): return None if not promises(type_) else 'a theorem that is not total' if re.search(r'\{\w+ : unit \|[^{}]*(\{[^{}]*\}[^{}]*)*\}\)? @@|\{\w+ : unit \|[^{}]*\}$', type_) else 'only if it ends'
    if re.match(r'\{\w+ : unit \|', type_): return 'a constant'

if __name__ == '__main__':
    RUNNERS = {'Run', 'Run_uses', 'Edges', 'Speed', 'Export'}
    folders = [pathlib.Path(a) for a in sys.argv[1:]] or sorted({p.parent for p in (root / 'build').rglob('*.cmi')})
    seen = bad = weak = 0
    for f in folders:
        before = seen
        for module, name, type_ in values(f):
            if module.split('.')[0] in RUNNERS: continue
            seen += 1; why = 'cannot be read' if name is None else fault(type_)
            if why in ('only if it ends', 'a constant'): weak += 1
            elif why: bad += 1
            if why: print(f'{os.path.relpath(f, root)}: {module}.{name}: {why}: {type_[:150]}')
        if sys.argv[1:] and seen == before: sys.exit(f'{f}: no compiled values here, so nothing was checked')
    print(f'{seen} values, {weak} say something only if they end or are constants, {bad} theorems are not total or could not be read'); sys.exit(bad > 0)
