"""Writes the definitions of curve_spec.ml, table_spec.ml and plain_month.ml in Lean, over whole numbers.
usage: translate.py VOX curve_spec.ml table_spec.ml plain_month.ml > Defs.lean
The compiler parses the first file and the last, and ../../lean/vox2lean.py reads its syntax tree. Every operator is that of Bigint, which is that of Lean's Int: the
division of both is Euclidean. Each file has to begin with `open Bigint` and may open nothing else. The program stops at anything that it does not know:
another operator, a name that is bound twice, a definition without [@def], an argument that is no Bigint and no list of them. The second file is a list that is too deep for
this, so its text is read: a comment, `open Bigint`, one definition, and nothing but numbers in it.
A name of an earlier file has to be written with its file, and all names have to be different, as Lean has them in one space."""
import pathlib, re, subprocess, sys
source = (pathlib.Path(__file__).resolve().parents[2]/'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, Unknown, pattern_name, type_name, LEAN
SUMS = {'+', '-', '*', '/'}; ORDER = {'<': '<', '<=': '≤', '>': '>', '>=': '≥', '=': '=', '<>': '≠'}
made = {}                            # definition -> the types of its arguments, none for one of unit, and its own: Int, List, Option or Bool
names = set()                        # as Lean has them, without the file
TYPES = {'t': 'Int', 'list t': 'List', 'option t': 'Option', 'bool': 'Bool'}; IN_LEAN = {'Int': 'Int', 'List': 'List Int', 'Option': 'Option Int', 'Bool': 'Bool'}
def simple(x):
    if not re.fullmatch(r'[a-z][a-z0-9_]*', x) or x in LEAN or x in ('mod', 'if', 'let', 'not', 'else', 'then'): raise Unknown(f'binds {x}')
    return x
def is_unit(e): return is_(e.kids[0], 'Pexp_construct') and name(e.kids[0]) == '()'
def used(f, a, local):
    many, _ = made[f]; f = f.split('.')[-1]
    if not many and len(a) == 1 and is_unit(a[0]): return f
    if len(many) != len(a) or not many: raise Unknown(f'{f} has {len(a)} arguments')
    return f'({f} {" ".join(term(x, local, t) for x, t in zip(a, many))})'
def bound(p):
    """The name that a pattern binds."""
    if not is_(p.kids[0], 'Ppat_var'): raise Unknown(p)
    return simple(name(p.kids[0]))
def cases(e, local, want, say):
    """A match on a list or on an option, with its two cases in the order of the type and nothing else in it. `say` writes a case of the type `want`."""
    of = e.kids[1]; found = []
    for c in items(e.kids[2]):
        if len(c.kids) != 2 or not is_(c.kids[0].kids[0], 'Ppat_construct'): raise Unknown(c)
        found.append((name(c.kids[0].kids[0]), c.kids[0].kids[1:], c.kids[1]))
    if [x for x, _, _ in found] == ['[]', '::']:
        pair = found[1][1][0].kids[1]
        if [x.text for x in found[0][1]] != ['None'] or [x.text for x in pair.kids] != ['Ppat_tuple', '[']: raise Unknown(e)
        parts = pair.kids[1].kids
        if [x.text for x in parts] != ['None', 'pattern', 'None', 'pattern']: raise Unknown(e)
        # A part that is not used has no name.
        x, r = ('_' if is_(p.kids[0], 'Ppat_any') else bound(p) for p in (parts[1], parts[3]))
        if x == r or {x, r} & set(local): raise Unknown(f'binds {x} and {r}')
        return f'(match {term(of, local, "List")} with | [] => {say(found[0][2], local, want)} | {x} :: {r} => {say(found[1][2], {**local, x: "Int", r: "List"}, want)})'
    if [x for x, _, _ in found] == ['Some', 'None']:
        if [x.text for x in found[1][1]] != ['None'] or len(found[0][1][0].kids) != 2: raise Unknown(e)
        v = bound(found[0][1][0].kids[1])
        if v in local: raise Unknown(f'binds {v} twice')
        return f'(match {term(of, local, "Option")} with | some {v} => {say(found[0][2], {**local, v: "Int"}, want)} | none => {say(found[1][2], local, want)})'
    raise Unknown(e)
def term(e, local, want='Int'):
    k = e.kids[0]
    if is_(k, 'Pexp_ident'):
        if local.get(name(k)) != want: raise Unknown(f'{name(k)} is not local, or no {want}')
        return name(k)
    if is_(k, 'Pexp_ifthenelse'):
        if e.kids[3].text != 'Some': raise Unknown(e)
        return f'(if {truth(e.kids[1], local)} then {term(e.kids[2], local, want)} else {term(e.kids[3].kids[0], local, want)})'
    if is_(k, 'Pexp_match'): return cases(e, local, want, term)
    if is_(k, 'Pexp_construct') and want == 'Option':
        if name(k) == 'None' and e.kids[1].text == 'None': return 'none'
        if name(k) == 'Some': return f'(some {term(e.kids[1].kids[0], local)})'
    if is_(k, 'Pexp_let') and want == 'Int':
        lists = [x for x in e.kids if x.text == '[']
        if 'Nonrec' not in ' '.join(x.text for x in e.kids[:2]) or len(lists) != 1 or len(lists[0].kids) != 1: raise Unknown(e)
        d = lists[0].kids[0]
        if [x.text for x in d.kids] != ['pattern', 'expression']: raise Unknown(d)
        x = bound(d.kids[0])
        if x in local: raise Unknown(f'binds {x} twice')
        return f'(let {x} : Int := {term(d.kids[1], local)}; {term(e.kids[-1], {**local, x: "Int"})})'
    if is_(k, 'Pexp_constant') and want == 'Int':
        m = re.fullmatch(r'PConst_int \(([\d_]+),Some Z\)', k.kids[0].text if k.kids else e.kids[1].kids[0].text)
        if not m: raise Unknown(f'not a Bigint: {e}')
        return m[1].replace('_', '')
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f in SUMS and len(a) == 2 and want == 'Int': return f'({term(a[0], local)} {f} {term(a[1], local)})'
        if f in made and made[f][1] == want: return used(f, a, local)
    raise Unknown(e)
def truth(e, local, _=None):
    if is_(e.kids[0], 'Pexp_ifthenelse') and e.kids[3].text == 'Some':
        return f'(if {truth(e.kids[1], local)} then {truth(e.kids[2], local)} else {truth(e.kids[3].kids[0], local)})'
    if is_(e.kids[0], 'Pexp_apply'):
        f, a = call(e)
        if f == '&&' and len(a) == 2: return f'({truth(a[0], local)} ∧ {truth(a[1], local)})'
        if f == '||' and len(a) == 2: return f'({truth(a[0], local)} ∨ {truth(a[1], local)})'
        if f == 'not' and len(a) == 1: return f'(¬ {truth(a[0], local)})'
        if f in ORDER and len(a) == 2: return f'({term(a[0], local)} {ORDER[f]} {term(a[1], local)})'
        if f in made and made[f][1] == 'Bool': return f'({used(f, a, local)} = true)'
    raise Unknown(e)
def define(d, again):
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]; f = simple(pattern_name(p)); args = []
    if f in names or not any(x.text == 'attribute "def"' for x in d.kids) or not is_(e.kids[0], 'Pexp_function'): raise Unknown(f)
    for x in items(e.kids[1]):
        q = next(y for y in x.kids if is_(y, 'pattern')); args.append((simple(pattern_name(q)), kind(q.kids[2])))
    unit = [t for _, t in args] == ['unit']
    if len(dict(args)) != len(args) or not unit and any(t not in ('Int', 'List') for _, t in args): raise Unknown(args)
    own = [x for x in e.kids if x.text == 'Some']
    if len(own) != 1 or own[0].kids[0].text != 'Pconstraint': raise Unknown(f'{f} has no type')
    own = kind(own[0].kids[0].kids[0])
    if own not in ('Int', 'Option', 'Bool') or again and unit: raise Unknown(f'the type of {f}')
    body = strip(e.kids[-1].kids[0]); local = {} if unit else dict(args); said = ''.join(f' ({a} : {IN_LEAN[t]})' for a, t in args if not unit)
    names.add(f); this = [t for _, t in args if not unit], own
    if again: made[f] = this
    head = f'def {f}{said} : {IN_LEAN[own]} :=\n  '; down = [x for x in d.kids if x.text == 'attribute "decreases"']
    if not again or is_(body.kids[0], 'Pexp_match') and not down:      # Lean finds for itself that a list becomes shorter
        out = head + (f'decide {truth(body, local)}' if own == 'Bool' else term(body, local, own)) + '\n'
    elif own == 'Bool' and is_(body.kids[0], 'Pexp_apply') and call(body)[0] in ('&&', '||') and len(down) == 1:
        # The first part is a test, and the rest is only asked for behind it. That it is not asked for otherwise is what makes the measure go down.
        f_, (a, b) = call(body); a, b = truth(a, local), truth(b, local); measure = term(find(down[0], 'expression'), local)
        out = head + (f'if h_ : {a} then true else decide {b}' if f_ == '||' else f'if h_ : {a} then decide {b} else false') + f'\ntermination_by {measure}.toNat\ndecreasing_by (repeat\' split) <;> omega\n'
    else:
        # A number that calls itself does so behind a test of its last argument, which goes down by 1.
        n = args[-1][0]; text = term(body, local, own)
        if not text.startswith(f'(if ({n} ≤ 0) then ') or f'({n} - 1))' not in text: raise Unknown(f'{f} does not count {n} down')
        text = text.replace(f'(if ({n} ≤ 0) then ', f'(if h_ : {n} ≤ 0 then ', 1); out = f'{head}{text}\ntermination_by {n}.toNat\ndecreasing_by omega\n'
    made[f] = this; return out
def kind(t):
    """The type of an argument or a result: t, t list, t option, bool or unit, and no refinement."""
    if not is_(t.kids[0], 'Ptyp_constr'): raise Unknown(t)
    n = name(t.kids[0]); of = items(t.kids[1])
    if n == 'unit' and not of: return n
    said = n if not of else f'{n} {name(of[0].kids[0])}' if len(of) == 1 and is_(of[0].kids[0], 'Ptyp_constr') and not items(of[0].kids[1]) else ''
    if said not in TYPES: raise Unknown(t)
    return TYPES[said]
def written(vox, file):
    """The definitions of a file. Behind it they have the name of the file in front. The compiler is run in the folder of the file, so that each place in the tree
    has the bare name of the file, which tree() takes off."""
    path = pathlib.Path(file).resolve()
    r = subprocess.run([vox, '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers', path.name], cwd=path.parent, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr)
    # `Closed` stands at the margin below a tuple, and says that all its parts are written.
    said = re.sub(r'(?m)( Ppat_tuple)\n Closed$', r'\1', r.stdout + r.stderr)
    # The compiler indents by the depth modulo 36, so a deeper tree could be read wrongly.
    if re.search(r'^ {70}', said, re.M): sys.exit('an expression is nested too deeply')
    first, *rest = tree(said).kids[0].kids; before = set(made)
    if not is_(first.kids[0], 'Pstr_open') or not re.search(r'Pmod_ident "Bigint"', repr(first)): sys.exit('a file has to begin with open Bigint')
    for item in rest:
        if not is_(item.kids[0], 'Pstr_value'): raise Unknown(item.kids[0].text)
        for d in items(item.kids[1]): print(define(d, 'Nonrec' not in item.kids[0].text))
    for f in set(made) - before: made[path.stem.capitalize() + '.' + f] = made.pop(f)
if __name__ == '__main__':
    print('/-! Written by translate.py from curve_spec.ml, table_spec.ml and plain_month.ml. -/\nset_option linter.all false\nnamespace Spei.Vox\n')
    vox, first_file, table_file, last_file = sys.argv[1:]; written(vox, first_file)
    m = re.fullmatch(r'\(\*(?:(?!\*\)|\(\*)[^"{|\'])*\*\)\nopen Bigint\n\nlet\[@def\] known_edges \(u : unit\) : t list =\n  \[ ((?:[ \n]*\d{1,3}(?:_\d{3})*Z;?)+)\n  \]\n', pathlib.Path(table_file).read_text())
    if not m or 'known_edges' in names: sys.exit('the table is not a list of numbers')
    print('def known_edges : List Int :=\n  [' + m[1].replace('_', '').replace('Z', '').replace(';', ',') + ']\n')
    names.add('known_edges'); made['Table_spec.known_edges'] = [], 'List'; written(vox, last_file)
    print('end Spei.Vox')
