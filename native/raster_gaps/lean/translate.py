"""Writes the definitions of root_plain.ml in Lean, over whole numbers. usage: translate.py VOX FILE.ml ... > Defs.lean
The compiler parses each file, and ../../lean/vox2lean.py reads its syntax tree. Every operator is that of Bigint, which is that of Lean's Int: the division
of both is Euclidean. A file has to begin with `open Bigint` and may open nothing else. The program stops at anything that it does not know: another
operator, a name that is bound twice, a definition without [@def], an argument that is no Bigint. A type is taken when it says that something holds for all whole numbers, see `statement`."""
import pathlib, re, subprocess, sys
source = (pathlib.Path(__file__).resolve().parents[2]/'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, Unknown, pattern_name, type_name, LEAN
SUMS = {'+', '-', '*', '/'}; ORDER = {'<': '<', '<=': '≤', '>': '>', '>=': '≥', '=': '=', '<>': '≠'}
made = {}                            # definition -> how many arguments, 0 for one of unit, and whether it is a truth
def simple(x):
    if not re.fullmatch(r'[a-z][a-z0-9_]*', x) or x in LEAN or x in ('mod', 'if', 'let', 'not', 'else', 'then'): raise Unknown(f'binds {x}')
    return x
def is_unit(e): return is_(e.kids[0], 'Pexp_construct') and name(e.kids[0]) == '()'
def used(f, a, local, truth_): 
    many, true_or_not = made[f]
    if true_or_not != truth_: raise Unknown(f'{f} is of the other kind')
    if many == 0 and len(a) == 1 and is_unit(a[0]): return f
    if many != len(a) or many == 0: raise Unknown(f'{f} has {len(a)} arguments')
    return f'({f} {" ".join(term(x, local) for x in a)})'
def term(e, local):
    k = e.kids[0]
    if is_(k, 'Pexp_ident'):
        if name(k) not in local: raise Unknown(f'{name(k)} is not local')
        return name(k)
    if is_(k, 'Pexp_constant'):
        m = re.fullmatch(r'PConst_int \(([\d_]+),Some Z\)', k.kids[0].text if k.kids else e.kids[1].kids[0].text)
        if not m: raise Unknown(f'not a Bigint: {e}')
        return m[1].replace('_', '')
    if is_(k, 'Pexp_ifthenelse'):
        if e.kids[3].text != 'Some': raise Unknown(e)
        return f'(if {truth(e.kids[1], local)} then {term(e.kids[2], local)} else {term(e.kids[3].kids[0], local)})'
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f in SUMS and len(a) == 2: return f'({term(a[0], local)} {f} {term(a[1], local)})'
        if f in made: return used(f, a, local, False)
    raise Unknown(e)
def truth(e, local):
    if is_(e.kids[0], 'Pexp_apply'):
        f, a = call(e)
        if f == '&&' and len(a) == 2: return f'({truth(a[0], local)} ∧ {truth(a[1], local)})'
        if f == '||' and len(a) == 2: return f'({truth(a[0], local)} ∨ {truth(a[1], local)})'
        if f == 'not' and len(a) == 1: return f'(¬ {truth(a[0], local)})'
        if f in ORDER and len(a) == 2: return f'({term(a[0], local)} {ORDER[f]} {term(a[1], local)})'
        if f in made: return f'({used(f, a, local, True)} = true)'
    raise Unknown(e)
def define(d, again):
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]; f = simple(pattern_name(p)); args = []
    if f in made or not any(x.text == 'attribute "def"' for x in d.kids) or not is_(e.kids[0], 'Pexp_function'): raise Unknown(f)
    for x in items(e.kids[1]):
        q = next(y for y in x.kids if is_(y, 'pattern')); args.append((simple(pattern_name(q)), type_name(q.kids[2])))
    unit = [t for _, t in args] == ['unit']
    if len(dict(args)) != len(args) or not unit and any(t != 't' for _, t in args): raise Unknown(args)
    body = strip(e.kids[-1].kids[0]); local = set() if unit else {a for a, _ in args}; said = ''.join(f' ({a} : Int)' for a, _ in args if not unit)
    if again: made[f] = (len(args), False)
    # A definition that is no number has to be a truth, and one that is neither ends the program.
    try: text = term(body, local); made[f] = (0 if unit else len(args), False)
    except Unknown:
        if again or unit: raise
        out = f'def {f}{said} : Bool :=\n  decide {truth(body, local)}\n'; made[f] = (len(args), True); return out
    # A definition that calls itself does so behind a test of its last argument, which goes down by 1.
    if again:
        n = args[-1][0]
        if not text.startswith(f'(if ({n} ≤ 0) then ') or f'({n} - 1))' not in text: raise Unknown(f'{f} does not count {n} down')
        text = text.replace(f'(if ({n} ≤ 0) then ', f'(if h_ : {n} ≤ 0 then ', 1); return f'def {f}{said} : Int :=\n  {text}\ntermination_by {n}.toNat\ndecreasing_by omega\n'
    return f'def {f}{said} : Int :=\n  {text}\n'
def statement(item):
    """`type f = (a : t) -> ... -> {u : unit | ...}` in Lean: for all whole numbers a, ... the truth holds. A total function of this type is what a law of Vox
    takes as its premise. No other type is taken, so `t` and `unit` are those of Bigint and of OCaml, and no argument has a condition of its own."""
    d, *more = items(item.kids[1]); f = simple(name(d)); said = {k.text: k.kids for k in d.kids}; args = []
    if more or f in made or f in ('t', 'unit', 'bool') or list(said) != ['ptype_params =', 'ptype_cstrs =', 'ptype_kind =', 'ptype_private = Public', 'ptype_manifest =', 'ptype_jkind_annotation =']: raise Unknown(f'the type {f}')
    if [x.text for k in ('ptype_params =', 'ptype_cstrs =', 'ptype_kind =', 'ptype_jkind_annotation =') for x in said[k]] != ['[]', '[]', 'Ptype_abstract', 'None'] or [x.text for x in said['ptype_manifest =']] != ['Some']: raise Unknown(f'the type {f}')
    e, = said['ptype_manifest ='][0].kids; of = lambda e, what: is_(e, 'core_type') and len(e.kids) == 2 and is_(e.kids[0], 'Ptyp_constr') and name(e.kids[0]) == what and e.kids[1].text == '[]'
    while is_(e.kids[0], 'Ptyp_arrow'):
        _, label, some, a, e = e.kids
        if label.text != 'Nolabel' or some.text != 'Some' or not of(a, 't'): raise Unknown(f'an argument of {f}')
        args.append(simple(name(some.kids[0])))
    if not args or len(set(args)) != len(args) or not is_(e.kids[0], 'Ptyp_refine') or len(e.kids) != 3 or not of(e.kids[1], 'unit'): raise Unknown(f'the end of {f}')
    made[f] = (-1, False); return f'def {f} : Prop :=\n  ∀ {" ".join(args)} : Int, {truth(e.kids[2], set(args))}\n'
if __name__ == '__main__':
    print('/-! Written by translate.py from root_plain.ml. -/\nset_option linter.all false\nnamespace Gaps.Vox\n')
    for file in sys.argv[2:]:
        r = subprocess.run([sys.argv[1], '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers', file], capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr)
        # The compiler indents by the depth modulo 36, so a deeper tree could be read wrongly.
        if re.search(r'^ {70}', r.stdout + r.stderr, re.M): sys.exit('an expression is nested too deeply')
        first, *rest = tree(r.stdout + r.stderr).kids[0].kids
        if not is_(first.kids[0], 'Pstr_open') or not re.search(r'Pmod_ident "Bigint"', repr(first)): sys.exit('a file has to begin with open Bigint')
        for item in rest:
            if is_(item.kids[0], 'Pstr_type'): print(statement(item)); continue
            if not is_(item.kids[0], 'Pstr_value'): raise Unknown(item.kids[0].text)
            for d in items(item.kids[1]): print(define(d, 'Nonrec' not in item.kids[0].text))
    print('end Gaps.Vox')
