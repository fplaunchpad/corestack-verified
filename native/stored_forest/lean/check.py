#!/usr/bin/env python3
"""Checks Root.lean, which says that ../root_spec.ml decides the comparison with the real root: python3 -I lean/check.py [NAME=PATH ...]. Takes no network.
It writes the definition of root_spec.ml in the signs of Lean as Defs.lean, and compiles this and then Root.lean. End.lean says that the definition in Root.lean
is that of Defs.lean. ../../lean/look.py then reads the compiled files as data, gives them to the kernel of Lean again, and compares what the theorems say, as Lean
has read them, and all definitions that they rest on, with Said.txt. So a comment, a notation or a name that means something else than it seems to mean is
refused. After a wanted change the new text is said.txt in the folder with the compiled files, build/stored_forest_lean, to be read before it is kept.
It needs Lean 4.33.1 and the part of Mathlib that is built in .tools/mathlib-local, which are trusted as they are. NAME=PATH takes another file for Root.lean or
root_spec.ml, and out=PATH another folder, for breaks.py. build.sh does not run it: it holds the checksums of the files."""
import pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; local = root / '.tools/mathlib-local'
version = (local / 'lean-toolchain').read_text().strip(); LEAN = pathlib.Path.home() / '.elan/toolchains' / version.replace('/', '--').replace(':', '---') / 'bin/lean'
MATHLIB = [local / d / '.lake/build/lib/lean' for d in ('.', 'aesop', 'batteries', 'Cli', 'importGraph', 'LeanSearchClient', 'mathlib', 'plausible', 'proofwidgets', 'Qq')]
ASKED = ['Root.proved', 'Root.proved_never_below_0', 'End.same']
def translated(spec):
    """The arguments and the body of root_at_most in the signs of Lean. Without its comments the file has to be this one definition, with nothing that could hide
    the end of a comment."""
    m = re.fullmatch(r'\s*open Bigint\s+let\[@def\] root_at_most \(red : t\) \(near : t\) \(limit : t\) : bool =\s*let s = (.*?) in (.*)\s*', re.sub(r'\(\*.*?\*\)', '', spec, flags=re.S))
    if not m or re.search('["{]', spec): sys.exit('root_spec.ml has another form')
    lean = lambda t: re.sub(r'\b([\d_]+)Z', lambda n: n[1].replace('_', ''), t).replace('<=', '≤').replace('||', '∨').strip()
    return f'(red near limit : ℤ) : Prop := let s := {lean(m[1])}; {lean(m[2])}'
def looked(folder):
    """What is wrong with the compiled files, by ../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = root / 'native' / 'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](LEAN, MATHLIB, folder, ['Defs', 'Root', 'End'], ['Defs'], ASKED, here / 'Said.txt')
def main():
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:])}; folder = other.get('out', root / 'native/build/stored_forest_lean')
    text = other.get('Root.lean', here / 'Root.lean').read_text(); body = translated(other.get('root_spec.ml', here.parent / 'root_spec.ml').read_text())
    if f'def Root.at_most {body}' not in text.split('\n'): sys.exit('the definition in Root.lean is not the text of root_spec.ml')
    if m := re.search(r'\b(?:sorry|axiom|macro\w*|syntax|\w*elab\w*|notation|infix\w*|prefix|postfix|attribute|instance|run_\w+|unsafe|extern|implemented_by|native_decide|set_option|open|namespace|initialize)\b|@\[|#', re.sub(r'/-.*?-/', '', text, flags=re.S)): sys.exit(f'Root.lean may not say {m[0]}')
    shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True)
    for name, t in (('Defs', f'import Mathlib.Analysis.Real.Sqrt\n\ndef Vox.root_at_most {body}\n'), ('Root', text), ('End', 'import Defs\nimport Root\n\ntheorem End.same : Vox.root_at_most = Root.at_most := rfl\n')):
        (folder / f'{name}.lean').write_text(t)
        r = subprocess.run([LEAN, '-j2', '-o', f'{name}.olean', f'{name}.lean'], cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'LEAN_PATH': ':'.join(map(str, [folder, *MATHLIB]))})
        if r.returncode or r.stdout or r.stderr: sys.exit('Lean: ' + (r.stdout + r.stderr)[:1000])
    if wrong := looked(folder): sys.exit(wrong)
    print(f'{version}: {len(ASKED)} results proved')
if __name__ == '__main__': main()
