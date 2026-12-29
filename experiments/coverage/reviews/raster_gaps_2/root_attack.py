"""root_attack.py COPY WORK: changes of root_plain.ml for lean/translate.py. For each: does Vox compile it, and what Lean text comes out for the changed line."""
import pathlib, subprocess, sys
copy, work = (pathlib.Path(a).resolve() for a in sys.argv[1:3]); work.mkdir(exist_ok=True); src = (copy/'native/raster_gaps/root_plain.ml').read_text(); V = copy/'.tools/vox/_install/bin/ocamlopt'
T = 'type falls = (a : t) -> '; END = ' -> {u : unit | falls_at a b k t1'
base = None
X = {
 'none': [], 'condition on an argument': [(T, 'type falls = (a : {a : t | 5Z <= a}) -> ')], 'condition on the last argument': [('(h : t) ->', '(h : {h : t | 5Z <= h}) ->')], 'condition on the unit': [('{u : unit |', '{u : {v : unit | 1Z <= 0Z} |')],
 'mode on an argument': [(T, 'type falls = (a : t @ total) -> ')], 'local argument': [(T, 'type falls = (a : t @ local) -> ')], 'a and b change places in the use': [('falls_at a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}', 'falls_at b a k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}')],
 'an int': [(T, 'type falls = (a : int) -> ')], 'Bigint.t in full': [(T, 'type falls = (a : Bigint.t) -> ')], 't is another type': [('type falls =', 'type t = Bigint.t\ntype falls =')], 'unit is another type': [('type falls =', 'type unit = Bigint.t\ntype falls =')],
 'two types with and': [('m4 n4 h}', 'm4 n4 h} and other = t')], 'an argument without a name': [('(h : t) ->', '(h : t) -> t ->')], 'the name of the unit is that of an argument': [('{u : unit | falls_at a b', '{h : unit | falls_at a b')],
 'condition on an argument of a definition': [('let[@def] is_quarter (t_ : t) (m : t) (n : t)', 'let[@def] is_quarter (t_ : t) (m : t) (n : {n : t | 1Z <= n})')], 'minus one as a number': [('0Z - 1Z else 0Z', '-1Z else 0Z')], 'a division': [('0Z - 1Z else 0Z', '(0Z - 7Z) / (x - x) else (0Z - 7Z) / 2Z')],
 'an attribute behind': [('m4 n4 h}', 'm4 n4 h} [@@deprecated "x"]')], 'a parameter': [('type falls =', "type 'a falls =")], 'more in the condition': [('m4 n4 h}', 'm4 n4 h && 1Z <= a}')],
 'minus the result of a function': [('0Z - 1Z else 0Z', '~- 1Z else 0Z')], 'truth of a comparison': [('1Z <= n && (', '(1Z <= n) = true && (')], 'if in a truth': [('let[@def] is_quarter (t_ : t) (m : t) (n : t) : bool = 1Z <= n && (', 'let[@def] is_quarter (t_ : t) (m : t) (n : t) : bool = (if 1Z <= n then true else false) && (')],
}
for k, l in X.items():
    s = src
    for a, b in l: assert s.count(a) == 1, (k, a, s.count(a)); s = s.replace(a, b)
    f = work/'root_plain.ml'; f.write_text(s)
    v = subprocess.run([copy/'native/areas/voxc', '-O3', '-w', '-222-228', '-c', 'root_plain.ml'], cwd=work, capture_output=True, text=True); t = subprocess.run([sys.executable, '-I', '-B', copy/'native/raster_gaps/lean/translate.py', V, f], capture_output=True, text=True)
    base = base or t.stdout; new = [x for x in t.stdout.split('\n') if x not in base.split('\n')]
    print(f'{k}: Vox {"takes" if v.returncode == 0 else "refuses"}, translate.py {"takes" if t.returncode == 0 else "refuses: " + t.stderr.strip().split(chr(10))[-1][:110]}', *(('\n    ' + x[:230]) for x in new) if t.returncode == 0 else '')
