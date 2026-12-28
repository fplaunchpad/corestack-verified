"""Writes the definitions of air.ml in Lean, over whole numbers. usage: translate.py VOX AIR.ml > Spec.lean
The compiler reads the file, and ../../lean/vox2lean.py its syntax tree, so comments and brackets are where OCaml has them.
Every operator is that of Bigint, whose division is Euclidean, as that of Lean's Int. The program stops at all that it does not
know: a file that opens anything but Bigint, a definition that is not a plain one, a new meaning for an operator or a name."""
import pathlib, re, subprocess, sys
source = (pathlib.Path(__file__).resolve().parents[2] / 'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, type_name, pattern_name, Unknown
SUMS = {'+', '-', '*', '/'}; ORDER = {'<': '<', '<=': '≤', '=': '='}; BOTH = {'&&': '∧', '||': '∨'}; TYPES = {'t': 'ℤ', 'bool': 'Prop'}
made = {}                            # definition -> the types of its arguments and of its result
def bound(x, local):
    if not re.fullmatch(r'[a-z][a-z0-9_]*', x) or x in made or x in local or x in ('t', 'bool'): raise Unknown(f'binds {x}')
    return x
def write(e, local):
    """The expression in Lean, and its type."""
    if is_(e.kids[0], 'Pexp_constraint'): return write(strip(e), local)
    def of(x, t):
        out, found = write(x, local)
        if found != t: raise Unknown(f'{found} where {t} should be: {x}')
        return out
    k = e.kids[0]
    if is_(k, 'Pexp_ident') and name(k) in local: return f'«{name(k)}»', local[name(k)]
    if is_(k, 'Pexp_constant'):
        m = re.fullmatch(r'PConst_int \(([\d_]+),Some Z\)', k.kids[0].text if k.kids else e.kids[1].kids[0].text)
        if m: return m[1].replace('_', ''), 't'
    if is_(k, 'Pexp_construct') and name(k) in ('true', 'false'): return name(k).capitalize(), 'bool'
    if is_(k, 'Pexp_ifthenelse'):
        a, b, c = e.kids[1], e.kids[2], e.kids[3].kids[0]
        return f'(if {of(a, "bool")} then {of(b, "t")} else {of(c, "t")})', 't'
    if is_(k, 'Pexp_let') and 'Nonrec' in ' '.join(x.text for x in e.kids[:2]):
        d, = [x for x in next(x for x in e.kids if x.text == '[').kids if x.text == '<def>']
        x = bound(pattern_name(next(x for x in d.kids if is_(x, 'pattern'))), local)
        value = of([y for y in d.kids if is_(y, 'expression')][-1], 't'); rest, t = write(e.kids[-1], local | {x: 't'})
        return f'let «{x}» : ℤ := {value}\n  {rest}', t
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f in SUMS and len(a) == 2: return f'({of(a[0], "t")} {f} {of(a[1], "t")})', 't'
        if f in ORDER and len(a) == 2: return f'({of(a[0], "t")} {ORDER[f]} {of(a[1], "t")})', 'bool'
        if f in BOTH and len(a) == 2: return f'({of(a[0], "bool")} {BOTH[f]} {of(a[1], "bool")})', 'bool'
        if f in made and len(made[f][0]) == len(a): return f'(«{f}» {" ".join(of(x, t) for x, t in zip(a, made[f][0]))})', made[f][1]
    raise Unknown(e)
def define(d):
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]; f = bound(pattern_name(p), {}); local = {}
    if not any(x.text == 'attribute "def"' for x in d.kids) or not is_(e.kids[0], 'Pexp_function'): raise Unknown(f)
    for x in items(e.kids[1]):
        q = next(y for y in x.kids if is_(y, 'pattern')); a = bound(pattern_name(q), local); local[a] = type_name(q.kids[2])
        if local[a] not in TYPES: raise Unknown(q)
    body, t = write(e.kids[-1].kids[0], local); made[f] = list(local.values()), t
    said = ''.join(f' («{a}» : {TYPES[t]})' + (f' [Decidable «{a}»]' if t == 'bool' else '') for a, t in local.items())
    return f'def «{f}»{said} : {TYPES[t]} :=\n  {body}\n'
r = subprocess.run([sys.argv[1], '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers', sys.argv[2]], capture_output=True, text=True)
if r.returncode: sys.exit(r.stderr)
text = r.stdout + r.stderr
if re.search(r'^\s*attribute (?!"def"\n\s*\[\]\n)', text, re.M): sys.exit('error: an attribute that is not [@def]')
if re.search(r'^ {70}', text, re.M): sys.exit('error: an expression is nested too deeply')      # the compiler indents by the depth modulo 36
first, *rest = tree(text).kids[0].kids
said = re.sub(r' \([^()"]+\.ml\[[^()"]+\)', '', repr(first.kids))      # without the places in the file
if said != '[Pstr_open Fresh, module_expr[Pmod_ident "Bigint"]]': sys.exit(f'error: the file has to begin with open Bigint and nothing else: {said}')
print('import Mathlib.Tactic\n/-! Written by translate.py. -/\nnamespace Vox\n')
for item in rest:
    if not is_(item.kids[0], 'Pstr_value') or 'Nonrec' not in item.kids[0].text: raise Unknown(item.kids[0].text)
    for d in items(item.kids[1]): print(define(d))
print('end Vox')
