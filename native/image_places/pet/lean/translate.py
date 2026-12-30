"""Writes the definitions of bounds_spec.ml and line_plain.ml in Lean, over whole numbers. usage: translate.py VOX FILE.ml FILE.ml > Defs.lean
It is translate.py of native/overlaps with options, and with more than one file. All names of all files have to be different, as Lean has them in one space.
The compiler parses the files, and ../../../lean/vox2lean.py reads its syntax tree. Every operator there is that of Bigint, whose division is Euclidean, as that of Lean's Int,
also by 0. Types, matches, records, lists and options are written as they stand. A measure in Vox only says why a recursion ends, and MEASURE has one for Lean, which checks it.
The compiler reads the text, so comments and strings are its work. The program stops at everything else that it does not translate: a definition without [@def], a name, a type
or a constructor that is there already, an attribute, a string, a module, or an open of another one than Bigint and the files before."""
import pathlib, re, subprocess, sys
source = (pathlib.Path(__file__).resolve().parents[3] / 'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, Unknown, pattern_name
SUMS = {'+': '+', '-': '-', '*': '*', '/': '/', 'mod': '%'}; ORDER = {'<': '<', '<=': '≤', '=': '='}
MEASURE = {'cosine_sum': 'n.toNat'}
WORDS = LEAN | {'if', 'let', 'match', 'with', 'else', 'do', 'mod', 'fun', 'for', 'theorem', 'true', 'false', 'by', 'is'}
done = set()
before = []     # the modules that are written already
made = {}; types = {'t': 'Int', 'bool': 'Bool'}; records = {}; cases = {'Some': 1, 'None': 0}
def flat(text):
    """The compiler indents by the depth modulo 36. Between two lines the depth rises by at most 2, and every list has a
    line that closes it. The words Closed and Open of a tuple stand without a depth."""
    out, was = [], 0
    for l in text.split('\n'):
        if not l.strip() or l.strip() in ('Closed', 'Open'): continue
        d = (len(l) - len(l.lstrip())) // 2; d += (was + 2 - d) // 36 * 36
        out.append(' ' * (2 * d) + l.lstrip()); was = d
    return '\n'.join(out)
def plain(x):
    if not re.fullmatch(r'[a-z][a-z0-9_]*', x): raise Unknown(f'binds {x}')
    return f'«{x}»' if x in WORDS else x
def bound(x):
    if x in made: raise Unknown(f'{x} is a definition and a local name')
    return x
def kind(t):
    k = t.kids[0]
    if not is_(k, 'Ptyp_constr'): raise Unknown(t)
    n = name(k); a = items(t.kids[1]) if len(t.kids) > 1 else items(k.kids[0]) if k.kids else []
    if n == 'list' and len(a) == 1: return f'List ({kind(a[0])})' if ' ' in kind(a[0]) else f'List {kind(a[0])}'
    if n == 'option' and len(a) == 1: return f'Option {kind(a[0])}' if ' ' not in kind(a[0]) else (_ for _ in ()).throw(Unknown(t))
    if n == 'unit' and not a: return 'unit'
    if a or n not in types: raise Unknown(f'type {n}')
    return types[n]
def several(e, tag):
    """The things of a pair or a longer tuple."""
    if not is_(e.kids[0], tag): return [e]
    l = next(x for x in e.kids if x.text == '['); what = 'pattern' if tag == 'Ppat_tuple' else 'expression'
    if any(x.text != 'None' and not is_(x, what) for x in l.kids): raise Unknown(e)
    return [x for x in l.kids if is_(x, what)]
def pattern(p, names):
    """A constructor with plain names, or a plain name."""
    k = p.kids[0]
    if is_(k, 'Ppat_any'): return '_'
    if is_(k, 'Ppat_var'):
        if name(k) in names: raise Unknown(f'binds {name(k)} twice')
        names.add(bound(name(k))); return plain(name(k))
    if not is_(k, 'Ppat_construct'): raise Unknown(p)
    n = name(k)
    if p.kids[1].text == 'None': return '[]' if n == '[]' else f'.{n.lower()}' if cases.get(n) == 0 else (_ for _ in ()).throw(Unknown(n))
    q = several(next(x for x in p.kids[1].kids if is_(x, 'pattern')), 'Ppat_tuple')
    if any(not is_(x.kids[0], t) for x in q for t in ['Ppat_any'] if not is_(x.kids[0], 'Ppat_var')): raise Unknown(p)
    q = [pattern(x, names) for x in q]
    if n == '::' and len(q) == 2: return ' :: '.join(q)
    if cases.get(n) == len(q): return f'.{n.lower()} {" ".join(q)}'
    raise Unknown(p)
def value(e, local):
    e = strip(e); k = e.kids[0]; go = lambda x: value(x, local)
    if is_(k, 'Pexp_ident'):
        if name(k) not in local: raise Unknown(f'{name(k)} is not local')
        return plain(name(k))
    if is_(k, 'Pexp_constant'):
        m = re.fullmatch(r'PConst_int \((-?[\d_]+),Some Z\)', e.kids[1].kids[0].text)
        if not m: raise Unknown(f'not a Bigint: {e}')
        return f'({m[1].replace("_", "")} : Int)'
    if is_(k, 'Pexp_field'): return f'{go(e.kids[1])}.{plain(re.match(r"\"(\w+)\"", e.kids[2].text)[1])}'
    if is_(k, 'Pexp_ifthenelse'):
        if e.kids[3].text != 'Some': raise Unknown(e)
        return f'(if {go(e.kids[1])} then {go(e.kids[2])} else {go(e.kids[3].kids[0])})'
    if is_(k, 'Pexp_sequence'):
        if not is_(e.kids[1].kids[0], 'Pexp_ghost'): raise Unknown(e)
        return go(e.kids[2])
    if is_(k, 'Pexp_let'):
        if 'Nonrec' not in ' '.join(x.text for x in e.kids[:2]): raise Unknown(e)
        d, = [x for x in next(x for x in e.kids if x.text == '[').kids if x.text == '<def>']
        x = bound(pattern_name(next(x for x in d.kids if is_(x, 'pattern'))))
        return f'(let {plain(x)} := {go([y for y in d.kids if is_(y, "expression")][-1])}; {value(e.kids[-1], local | {x})})'
    if is_(k, 'Pexp_match'):
        out = []
        for c in items(e.kids[2]):
            if len(c.kids) != 2: raise Unknown(c)
            names = set(); p = pattern(c.kids[0], names); out.append(f'| {p} => {value(c.kids[1], local | names)}')
        return f'(match {go(e.kids[1])} with {" ".join(out)})'
    if is_(k, 'Pexp_record'):
        l = next(x for x in e.kids if x.text == '[').kids; f = [re.match(r'"(\w+)"', x.text)[1] for x in l]
        if e.kids[-1].text != 'None': raise Unknown(e)
        r, = [r for r, g in records.items() if g == f]
        return '({ ' + ', '.join(f'{plain(a)} := {go(x.kids[0])}' for a, x in zip(f, l)) + f' }} : {r})'
    if is_(k, 'Pexp_construct'):
        n = name(k)
        if n in ('[]', 'true', 'false') and e.kids[1].text == 'None': return n
        a = [] if e.kids[1].text == 'None' else [go(x) for x in several(e.kids[1].kids[0], 'Pexp_tuple')]
        if n == '::' and len(a) == 2: return f'({a[0]} :: {a[1]})'
        if cases.get(n) == len(a): return f'(.{n.lower()} {" ".join(a)})' if a else f'.{n.lower()}'
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f in local: raise Unknown(f'{f} is local')
        if f in ('&&', '||') and len(a) == 2: return f'({go(a[0])} {f} {go(a[1])})'
        if f == 'not' and len(a) == 1: return f'(!{go(a[0])})'
        if f in ORDER and len(a) == 2: return f'(decide ({go(a[0])} {ORDER[f]} {go(a[1])}))'
        if f in SUMS and len(a) == 2: return f'({go(a[0])} {SUMS[f]} {go(a[1])})'
        if made.get(f) == ['unit'] and is_(a[0].kids[0], 'Pexp_construct') and name(a[0].kids[0]) == '()': return plain(f)
        if f in made and len(made[f]) == len(a): return f'({plain(f)} {" ".join(go(x) for x in a)})'
    raise Unknown(e)
def new(x, kind):
    """Every name at the top is bound once."""
    if (kind, x) in done: raise Unknown(f'binds {x} twice')
    done.add((kind, x)); return x
def attributes(n):
    """The attributes in and under a node, which are read at a definition alone."""
    return [x for k in n.kids for x in ([k.text] if k.text.startswith('attribute') else []) + attributes(k)]
def define(d):
    said = [x.text for x in d.kids if x.text.startswith('attribute')]; f = new(pattern_name(next(x for x in d.kids if is_(x, 'pattern'))), 'value')
    if said not in (['attribute "def"'], ['attribute "def"', 'attribute "decreases"']): raise Unknown(f'{f} is no definition: {said}')
    if attributes(d) != said: raise Unknown(f'{f} has more attributes: {attributes(d)}')
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]; f = pattern_name(p); args = []
    if f in made or f in SUMS or not is_(e.kids[0], 'Pexp_function'): raise Unknown(f)
    for x in items(e.kids[1]):
        q = next(y for y in x.kids if is_(y, 'pattern'))
        if not is_(q.kids[0], 'Ppat_constraint') or not is_(x, 'Pparam_val'): raise Unknown(q)
        t = kind(q.kids[2]); args.append(('_' if t == 'unit' else pattern_name(q), t))
    if len(dict(args)) != len(args): raise Unknown(args)
    made[f] = [t for _, t in args]
    said = ''.join(f' ({plain(bound(a))} : {t})' for a, t in args if t != 'unit')
    end = f'\ntermination_by {MEASURE[f]}\ndecreasing_by all_goals (simp_all; try omega)' if any(x.text == 'attribute "decreases"' for x in d.kids) else ''
    if end and f == 'divisor': end = end.replace('(simp_all; try omega)', '(rename_i h; have h := of_decide_eq_true h; have := Int.emod_lt_of_pos a h; have := Int.emod_nonneg a (Int.ne_of_gt h); omega)')
    c = next((x for y in e.kids for x in ([y] if is_(y, 'Pconstraint') else y.kids) if is_(x, 'Pconstraint')), None)
    if c is None: raise Unknown(f'{f} has no type for its result')
    return f'def {plain(f)}{said} : {kind(c.kids[0])} :=\n  {value(e.kids[-1].kids[0], {a for a, t in args if t != "unit"})}{end}\n'
def declared(item):
    out = ''
    for d in items(item.kids[-1]):
        if not is_(d, 'type_declaration') or attributes(d): raise Unknown(d)
        t = new(name(d), 'type'); r = t.capitalize(); parts = {x.text: x.kids for x in d.kids}
        if t in ('t', 'bool', 'list', 'unit') or any(repr(parts[f'ptype_{x} =']) != y for x, y in (('params', '[[]]'), ('cstrs', '[[]]'), ('manifest', '[None]'))): raise Unknown(d)
        l = next((x for x in d.kids if x.text == 'ptype_kind ='), None).kids[0]; types[t] = r
        if is_(l, 'Ptype_record'):
            f = [x for y in l.kids[0].kids for x in y.kids if x.text.startswith('"')]
            if any('Immutable' not in repr(y) for y in l.kids[0].kids): raise Unknown(l)
            f = [(name(x), kind(x)) for x in f]; records[r] = [a for a, _ in f]
            out += f'structure {r} where\n' + ''.join(f'  {plain(a)} : {k}\n' for a, k in f)
        elif is_(l, 'Ptype_variant'):
            out += f'inductive {r} where\n'
            for x in l.kids[0].kids:
                n = new(name(x.kids[0]), 'constructor'); a = [y.kids[0] for y in items(x.kids[1])]
                if any(kind(y) != 'Int' for y in a): raise Unknown(x)
                cases[n] = len(a); out += f'  | {n.lower()}' + ''.join(' (_ : Int)' for _ in a) + '\n'
        else: raise Unknown(l)
    return out
def opened(item):
    """The name of the module that the item opens, when it is `open` and a name and nothing else, and None for each other item."""
    words = lambda n: [w for k in n.kids for w in (re.sub(r' \(.*\)$', '', k.text), *words(k))]
    l = words(item); m = re.fullmatch(r'Pmod_ident "(\w+)"', l[-1]) if len(l) == 3 else None
    return m[1] if m and l[0] == 'Pstr_open Fresh' and l[1] == 'module_expr' else None
def written(vox, file):
    r = subprocess.run([vox, '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers', file], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr)
    if r.stderr and r.stdout: sys.exit(r.stderr)
    top = tree(flat(r.stdout + r.stderr)).kids
    if [x.text for x in top] != ['[']: sys.exit('more than one syntax tree')
    first, *rest = top[0].kids
    if opened(first) != 'Bigint': sys.exit('each file has to begin with open Bigint')
    for x in before:
        if rest and opened(rest[0]) == x: rest.pop(0)
    before.append(pathlib.Path(file).stem.capitalize())
    for item in rest:
        if not is_(item, 'structure_item'): raise Unknown(item.text)
        k = item.kids[0]
        if is_(k, 'Pstr_type'): print(declared(item))
        elif is_(k, 'Pstr_value'):
            for d in items(item.kids[1]) if len(item.kids) > 1 else items(k.kids[0]):
                if d.text != '<def>': raise Unknown(d.text)
                print(define(d))
        else: raise Unknown(k.text)
if __name__ == '__main__':
    print(f'/-! Written by translate.py from {" and ".join(pathlib.Path(f).name for f in sys.argv[2:])}. -/\nset_option linter.all false\nnamespace Pet.Vox\n')
    for f in sys.argv[2:]: written(sys.argv[1], f)
    print('end Pet.Vox')
