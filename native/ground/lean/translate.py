"""Writes the definitions of ground_spec.ml in Lean, over whole numbers. usage: translate.py VOX FILE.ml > Defs.lean
The compiler parses the file, and ../../lean/vox2lean.py reads its syntax tree. Every operator there is that of
Bigint, whose division is Euclidean, as that of Lean's Int, also by 0. The program stops at anything else: a file
that does not begin with `open Bigint` and nothing else opened, a definition that is not a plain one, a new meaning
for an operator or a name that is bound twice."""
import pathlib, re, subprocess, sys
source = (pathlib.Path(__file__).resolve().parents[2] / 'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, Unknown
SUMS = {'+', '-', '*', '/', 'mod'}; ORDER = {'<': '<', '<=': '≤', '>': '>', '>=': '≥', '=': '='}
made = {}                            # definition -> how many arguments, 0 for one of unit
def simple(x):
    if not re.fullmatch(r'[a-z][a-z0-9_]*', x) or x in LEAN or x in ('mod', 'if', 'let'): raise Unknown(f'binds {x}')
    return x
def is_unit(e): return is_(e.kids[0], 'Pexp_construct') and name(e.kids[0]) == '()'
def term(e, local):
    k = e.kids[0]
    if is_(k, 'Pexp_ident'):
        if name(k) not in local: raise Unknown(f'{name(k)} is not local')
        return name(k)
    if is_(k, 'Pexp_constant'):
        m = re.fullmatch(r'PConst_int \((-?[\d_]+),Some Z\)', k.kids[0].text if k.kids else e.kids[1].kids[0].text)
        if not m: raise Unknown(f'not a Bigint: {e}')
        return m[1].replace('_', '')
    if is_(k, 'Pexp_let'):
        if 'Nonrec' not in ' '.join(x.text for x in e.kids[:2]): raise Unknown(e)
        d, = [x for x in next(x for x in e.kids if x.text == '[').kids if x.text == '<def>']
        x = simple(pattern_name(next(x for x in d.kids if is_(x, 'pattern'))))
        if x in made or x in local: raise Unknown(f'binds {x} twice')
        return f'let {x} : Int := {term(strip([y for y in d.kids if is_(y, "expression")][-1]), local)}' \
            f'\n  {term(e.kids[-1], local | {x})}'
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f in ('&&', '||') or f in ORDER: raise Unknown('a truth where a number should be')
        if f in SUMS and len(a) == 2: return f'({term(a[0], local)} {"%" if f == "mod" else f} {term(a[1], local)})'
        if f == '~-' and len(a) == 1: return f'(-{term(a[0], local)})'
        if made.get(f) == 0 and len(a) == 1 and is_unit(a[0]): return f
        if f in made and made[f] == len(a): return f'({f} {" ".join(term(x, local) for x in a)})'
    raise Unknown(e)
def truth(e, local):
    k = e.kids[0]
    if is_(k, 'Pexp_let'):
        d, = [x for x in next(x for x in e.kids if x.text == '[').kids if x.text == '<def>']
        x = simple(pattern_name(next(x for x in d.kids if is_(x, 'pattern'))))
        if x in made or x in local or 'Nonrec' not in ' '.join(y.text for y in e.kids[:2]): raise Unknown(e)
        return f'let {x} : Int := {term(strip([y for y in d.kids if is_(y, "expression")][-1]), local)}' \
            f'\n  {truth(e.kids[-1], local | {x})}'
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f == '&&' and len(a) == 2: return f'({truth(a[0], local)} ∧ {truth(a[1], local)})'
        if f in ORDER and len(a) == 2: return f'({term(a[0], local)} {ORDER[f]} {term(a[1], local)})'
    raise Unknown(e)
def define(d):
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]
    f = simple(pattern_name(p)); args = []
    if f in made or not any(x.text == 'attribute "def"' for x in d.kids) or not is_(e.kids[0], 'Pexp_function'): raise Unknown(f)
    for x in items(e.kids[1]):
        q = next(y for y in x.kids if is_(y, 'pattern')).kids
        args.append((simple(pattern_name(next(y for y in x.kids if is_(y, 'pattern')))), type_name(q[2])))
    body = strip(e.kids[-1].kids[0]); unit = [t for _, t in args] == ['unit']
    if len(dict(args)) != len(args) or not unit and any(t != 't' for _, t in args): raise Unknown(args)
    local = set() if unit else {a for a, _ in args}; said = ''.join(f' ({a} : Int)' for a, _ in args if not unit)
    try: out = f'def {f}{said} : Int :=\n  {term(body, local)}\n'
    except Unknown: out = f'def {f}{said} : Prop :=\n  {truth(body, local)}\n'; made[f] = -1; return out
    made[f] = 0 if unit else len(args); return out
r = subprocess.run([sys.argv[1], '-dparsetree', '-stop-after', 'parsing',
                    '-extension', 'refinement_types', '-extension', 'small_numbers', sys.argv[2]], capture_output=True, text=True)
if r.returncode: sys.exit(r.stderr)
# The compiler indents by the depth modulo 36, so a deeper tree could be read wrongly.
if re.search(r'^ {70}', r.stdout+r.stderr, re.M): sys.exit('an expression is nested too deeply')
first, *rest = tree(r.stdout+r.stderr).kids[0].kids
if not is_(first.kids[0], 'Pstr_open') or not re.search(r'Pmod_ident "Bigint"', repr(first)):
    sys.exit('the file has to begin with open Bigint')
print('/-! Written by translate.py from ground_spec.ml. -/\nnamespace Ground.Vox\n')
for item in rest:
    if not is_(item.kids[0], 'Pstr_value') or 'Nonrec' not in item.kids[0].text: raise Unknown(item.kids[0].text)
    for d in items(item.kids[1]): print(define(d))
print('end Ground.Vox')
