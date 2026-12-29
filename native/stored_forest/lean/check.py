#!/usr/bin/env python3
"""Checks Root.lean, which says that ../root_spec.ml decides the comparison with the real root: python3 -I lean/check.py [FILE [SPEC]]
FILE is taken for Root.lean and SPEC for root_spec.ml, for a planted mistake. Takes no network and writes nothing in the repository. It needs Lean 4.33.1 and the
part of Mathlib that is built in .tools/mathlib-local, which are trusted as they are. build.sh does not run it: it holds the checksums of both files."""
import pathlib, re, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; local = here.parents[2] / '.tools/mathlib-local'
version = (local / 'lean-toolchain').read_text().strip(); LEAN = pathlib.Path.home() / '.elan/toolchains' / version.replace('/', '--').replace(':', '---') / 'bin/lean'
def translated(spec):
    """The body of root_at_most in the signs of Lean."""
    m = re.search(r'let\[@def\] root_at_most \(red : t\) \(near : t\) \(limit : t\) : bool =\s*let s = (.*?) in (.*)', spec)
    if not m: sys.exit('root_spec.ml has another form')
    lean = lambda t: re.sub(r'\b([\d_]+)Z', lambda n: n[1].replace('_', ''), t).replace('<=', '≤').replace('||', '∨').strip()
    return f'def Root.at_most (red near limit : ℤ) : Prop := let s := {lean(m[1])}; {lean(m[2])}'
def main():
    text = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else here / 'Root.lean').read_text(); spec = pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else here.parent / 'root_spec.ml').read_text()
    if translated(spec) not in text.split('\n'): sys.exit('the definition in Root.lean is not the text of root_spec.ml')
    if m := re.search(r'\b(?:sorry|axiom|macro\w*|syntax|\w*elab\w*|notation|infix\w*|prefix|postfix|attribute|instance|run_\w+|unsafe|extern|implemented_by|native_decide|set_option|open|namespace|initialize)\b|@\[|#', re.sub(r'/-.*?-/', '', text, flags=re.S)): sys.exit(f'Root.lean may not say {m[0]}')
    names = ('proved', 'proved_never_below_0'); asked = ('asked', 'never_below_0')
    with tempfile.TemporaryDirectory(prefix='root-') as t:
        f = pathlib.Path(t) / 'Root.lean'; f.write_text(text + ''.join(f'\ntheorem Root.end_{i} : Root.{a} := Root.{n}\n#print axioms Root.end_{i}\n' for i, (n, a) in enumerate(zip(names, asked))))
        path = ':'.join(str(local / d / '.lake/build/lib/lean') for d in ('.', 'aesop', 'batteries', 'Cli', 'importGraph', 'LeanSearchClient', 'mathlib', 'plausible', 'proofwidgets', 'Qq'))
        r = subprocess.run([LEAN, '-j2', f], cwd=t, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'HOME': str(pathlib.Path.home()), 'LEAN_PATH': path})
    said = (r.stdout + r.stderr).strip().split('\n')
    if r.returncode or said != [f"'Root.end_{i}' depends on axioms: [propext, Classical.choice, Quot.sound]" for i in range(len(names))]: sys.exit('Lean: ' + '\n'.join(said)[:1000])
    print(f'{version}: {len(names)} results proved, with the three usual axioms of Lean')
if __name__ == '__main__': main()
