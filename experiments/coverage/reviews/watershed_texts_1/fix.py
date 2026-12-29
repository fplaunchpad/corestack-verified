"""fix.py BUILD.SH: three changes. The files of the tests, marks.py, trusted.py and numbers_spec.ml get a checksum of the text that was read; and the file with settings of the
compiler is looked for in the library that this compiler really reads."""
import sys, hashlib, pathlib
p = pathlib.Path(sys.argv[1]); s = p.read_text(); n = p.parents[1]; sha = lambda f: hashlib.sha256((n/f).read_bytes()).hexdigest()
F = ['trusted.py'] + [f'watershed_texts/{m}.py' for m in ('marks', 'model', 'examples', 'effects', 'runner_test')] + ['watershed_texts/numbers_spec.ml']
if '--sums-from' in sys.argv: src = pathlib.Path(sys.argv[3]); sha = lambda f: hashlib.sha256((src/f).read_bytes()).hexdigest()
a = 'f5f2b4cb12b4d60ee5dfb9eed59cfc7fb7713f68aca19ced8a377082843651a7 zones/lean/translate.py\n'; assert s.count(a) == 1
s = s.replace(a, a + ''.join(f'{sha(f)} {f}\n' for f in F))
b = 'library=$("$VOX" -where)\n'; assert s.count(b) == 1
s = s.replace(b, b + 'if [ -e "$library/ocaml_compiler_internal_params" ] || [ -L "$library/ocaml_compiler_internal_params" ]; then echo "a file with settings of the compiler"; exit 1; fi\n')
p.write_text(s)
