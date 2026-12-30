"""Writes the words of ../edge_plain.ml in Lean, and those of the other files on which they rest. usage: translate.py VOX [NAME=PATH ...] > Words.lean
The compiler parses each file, and ../../lean/vox2lean.py reads its syntax tree. WANTED has the words that the statements use, and each word that one of
them needs is taken with it, from the file from which Vox takes it: ../order.txt has the files in their order. `x` of the file edge_plain.ml is
`Edge_plain.x` in Lean. Every operator is that of Bigint, whose division is Euclidean, as that of Lean's Int, also by 0. A number is an Int. A type that
only holds the numbers for which something is true is the type without that. For a field of a record it is said by itself: `height_spot.right`.
A measure in Vox only says why a recursion ends, and MEASURE has one for Lean, which checks it. The program stops at all that it does not know in a word that it takes,
and at a file that binds a name twice, gives an operator another meaning or has an open or a module that it does not know. NAME=PATH takes another file for one of ours."""
import pathlib, re, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]
source = (native/'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, Unknown, pattern_name
WANTED = ['spot_of', 'turns_at', 'begin_at', 'end_at', 'have_point', 'begins_at', 'ends_at', 'has_point', 'edge_at', 'counted_if', 'is_in_shape', 'one_direction',
    'all_lowest', 'all_in_order', 'Shape_spec.on_one', 'Shape_spec.all_edges', 'Shape_spec.outline_times']
SUMS = {'+': '+', '-': '-', '*': '*', '/': '/', 'mod': '%'}; ORDER = {'<': '<', '<=': '≤', '=': '=', '<>': '≠'}
MEASURE = {'Area_spec.divisor': 'b.toNat\ndecreasing_by rename_i h; have h := of_decide_eq_true h; have := Int.emod_lt_of_pos a h; have := Int.emod_nonneg a (Int.ne_of_gt h); omega'}
WORDS = LEAN | {'if', 'let', 'match', 'with', 'else', 'do', 'mod', 'for', 'theorem', 'true', 'false', 'is', 'not', 'Type', 'variable', 'instance', 'structure'}
BUILT = {'t': 'Int', 'bool': 'Bool'}
class File:
    def __init__(s, module, path): s.module, s.path, s.opens, s.values, s.types, s.labels, s.cases = module, path, [], {}, {}, {}, {}
files = {}; out = []; made = {}; said = {}; records = {}; busy = []
def flat(text):
    """The compiler indents by the depth modulo 36. Between two lines the depth rises by at most 2, and every list has a
    line that closes it. The words Closed and Open of a tuple stand without a depth."""
    lines, was = [], 0
    for l in text.split('\n'):
        if not l.strip() or l.strip() in ('Closed', 'Open'): continue
        d = (len(l) - len(l.lstrip())) // 2; d += (was + 2 - d) // 36 * 36
        lines.append(' ' * (2 * d) + l.lstrip()); was = d
    return '\n'.join(lines)
def attributes(n): return [x for k in n.kids for x in ([k.text] if k.text.startswith('attribute') else []) + attributes(k)]
def several(e, tag):
    """The things of a pair or a longer tuple."""
    if not is_(e.kids[0], tag): return [e]
    l = next(x for x in e.kids if x.text == '['); what = 'pattern' if tag == 'Ppat_tuple' else 'expression'
    if any(x.text != 'None' and not is_(x, what) for x in l.kids): raise Unknown(e)
    return [x for x in l.kids if is_(x, what)]
def once(table, x, thing):
    if x in table: raise Unknown(f'binds {x} twice')
    table[x] = thing
def read(vox, module, path):
    """What stands where in a file: nothing is translated yet."""
    f = files[module] = File(module, path)
    r = subprocess.run([vox, '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers', path], capture_output=True, text=True)
    if r.returncode or r.stderr and r.stdout: sys.exit(r.stderr)
    top = tree(flat(r.stdout + r.stderr)).kids
    if [x.text for x in top] != ['[']: sys.exit('more than one syntax tree')
    for at, item in enumerate(top[0].kids):
        k = item.kids[0]
        if is_(k, 'Pstr_open'):
            m = re.fullmatch(r"\[module_expr\[Pmod_ident \"([A-Za-z_]+)\"\]\]", repr(item.kids[1:])) or re.search(r'Pmod_ident "([A-Za-z_]+)"', repr(item))
            if f.values or f.types: raise Unknown(f'{module} opens {m[1]} behind a definition')
            f.opens.append(m[1])
        elif is_(k, 'Pstr_type'):
            for d in items(item.kids[-1]):
                once(f.types, name(d), (at, d)); parts = {x.text: x.kids for x in d.kids}; l = parts['ptype_kind ='][0]
                if is_(l, 'Ptype_record'): f.labels[name(d)] = [name(x) for y in l.kids[0].kids for x in y.kids if x.text.startswith('"')]
                if is_(l, 'Ptype_variant'):
                    for x in l.kids[0].kids: once(f.cases, name(x.kids[0]), (name(d), len(items(x.kids[1]))))
        elif is_(k, 'Pstr_value'):
            for d in items(item.kids[1]) if len(item.kids) > 1 else items(k.kids[0]):
                p = next(x for x in d.kids if is_(x, 'pattern'))
                try: x = pattern_name(p)
                except Unknown:
                    if module in ('Area_spec', 'Shape_spec', 'Edge_plain', 'Edge_spec'): raise
                    continue
                if x in SUMS or x in ORDER or x in ('&&', '||', 'not', '~-'): raise Unknown(f'{module} binds {x}')
                once(f.values, x, (at, 'Rec' in ' '.join(y.text for y in item.kids[:1] + [k]) and 'Nonrec' not in k.text, d))
        else: raise Unknown(f'{module}: {k.text}')
def found(f, at, x, table, itself=False):
    """The file and the name that `x` means at the item number `at` of the file."""
    if '.' in x:
        m, x = x.rsplit('.', 1)
        if m not in files or x not in getattr(files[m], table): raise Unknown(f'{m}.{x}')
        return files[m], x
    t = getattr(f, table)
    if x in t and (table == 'cases' or t[x][0] < at or t[x][0] == at and itself): return f, x
    for m in reversed(f.opens):
        if m in files and x in getattr(files[m], table): return files[m], x
    raise Unknown(f'{x} in {f.module}')
def plain(x):
    if not re.fullmatch(r'[a-z_][a-z0-9_]*', x) or x == '_': raise Unknown(f'binds {x}')
    return f'«{x}»' if x in WORDS else x
def full(f, x): return f'{f.module}.{plain(x)}'
def kind(f, at, t):
    k = t.kids[0]
    if is_(k, 'Ptyp_refine'): return kind(f, at, next(x for x in t.kids if is_(x, 'core_type')))
    if not is_(k, 'Ptyp_constr'): raise Unknown(t)
    n = name(k); a = items(t.kids[1]) if len(t.kids) > 1 else items(k.kids[0]) if k.kids else []
    if n in ('list', 'option') and len(a) == 1:
        x = kind(f, at, a[0]); return f'{n.capitalize()} ' + (f'({x})' if ' ' in x else x)
    if a: raise Unknown(f'type {n}')
    if n in BUILT: return BUILT[n]
    g, x = found(f, at, n, 'types', True); return declared(g, x)
def declared(f, x):
    """The name in Lean of a type, which is written when it is not there yet."""
    if (f.module, x) in said: return said[f.module, x]
    said[f.module, x] = r = full(f, x); at, d = f.types[x]; parts = {y.text: y.kids for y in d.kids}
    if x in BUILT or x in ('list', 'option', 'unit') or x in f.values or attributes(d) or any(repr(parts[f'ptype_{y} =']) != '[[]]' for y in ('params', 'cstrs')): raise Unknown(d)
    l = parts['ptype_kind ='][0]; m = parts['ptype_manifest =']
    if is_(l, 'Ptype_abstract'): text = f'abbrev {r} := {kind(f, at, m[0].kids[0])}\n'
    elif repr(m) != '[None]': raise Unknown(d)
    elif is_(l, 'Ptype_record'):
        if any('Immutable' not in repr(y) for y in l.kids[0].kids): raise Unknown(l)
        fields = [(name(y), y) for z in l.kids[0].kids for y in z.kids if y.text.startswith('"')]
        text = f'structure {r} where\n' + ''.join(f'  {plain(a)} : {kind(f, at, y)}\n' for a, y in fields); records[r] = [a for a, _ in fields]; right = []
        for a, y in fields:
            if is_(y.kids[0], 'Ptyp_refine'):
                b = re.search(r'\w+$', (y.kids[0].kids or y.kids[1:])[0].text)[0]
                right.append(f'(let {plain(b)} := w.{plain(a)}; {value(f, at, y.kids[-1], {b})})')
        if right: text += f'def {r}.right (w : {r}) : Bool := {" && ".join(right)}\n'
    elif is_(l, 'Ptype_variant'):
        if any(items(y.kids[1]) for y in l.kids[0].kids): raise Unknown(l)
        text = f'inductive {r} where ' + ' '.join(f'| {name(y.kids[0])}' for y in l.kids[0].kids) + '\n'
    else: raise Unknown(l)
    out.append(text); return r
def case(f, at, n):
    g, x = found(f, at, n, 'cases'); return f'{declared(g, g.cases[x][0])}.{x}'
def pattern(f, at, p, names):
    k = p.kids[0]
    if is_(k, 'Ppat_any'): return '_'
    if is_(k, 'Ppat_var'):
        if name(k) in names: raise Unknown(f'binds {name(k)} twice')
        names.add(name(k)); return plain(name(k))
    if not is_(k, 'Ppat_construct'): raise Unknown(p)
    n = name(k)
    if p.kids[1].text == 'None': return {'[]': '[]', 'None': 'none'}.get(n) or case(f, at, n)
    q = several(next(x for x in p.kids[1].kids if is_(x, 'pattern')), 'Ppat_tuple')
    if any(not is_(x.kids[0], 'Ppat_var') and not is_(x.kids[0], 'Ppat_any') for x in q): raise Unknown(p)
    q = [pattern(f, at, x, names) for x in q]
    if n == '::' and len(q) == 2: return ' :: '.join(q)
    if n == 'Some' and len(q) == 1: return f'some {q[0]}'
    raise Unknown(p)
def label(f, at, text, near=None):
    """The field that a label names. Its file has it in one record or more, and Lean finds the record by the type."""
    m = re.fullmatch(r'"([\w.]+)".*', text)[1]; g, _, x = m.rpartition('.'); hold = [files[g]] if g else near or [f] + [files[m] for m in f.opens if m in files]
    if not any(x in l for h in hold for l in h.labels.values()): raise Unknown(f'field {m}')
    return x
def value(f, at, e, local):
    e = strip(e); k = e.kids[0]; go = lambda x: value(f, at, x, local)
    if is_(k, 'Pexp_ident'):
        if name(k) not in local: raise Unknown(f'{name(k)} is not local')
        return plain(name(k))
    if is_(k, 'Pexp_constant'):
        m = re.fullmatch(r'PConst_int \((-?[\d_]+),Some Z\)', e.kids[1].kids[0].text)
        if not m: raise Unknown(f'not a Bigint: {e}')
        return f'({m[1].replace("_", "")} : Int)'
    if is_(k, 'Pexp_field'): return f'{go(e.kids[1])}.{plain(label(f, at, e.kids[2].text))}'
    if is_(k, 'Pexp_ifthenelse'):
        if e.kids[3].text != 'Some': raise Unknown(e)
        return f'(if {go(e.kids[1])} then {go(e.kids[2])} else {go(e.kids[3].kids[0])})'
    if is_(k, 'Pexp_let'):
        if 'Nonrec' not in ' '.join(x.text for x in e.kids[:2]): raise Unknown(e)
        d, = [x for x in next(x for x in e.kids if x.text == '[').kids if x.text == '<def>']
        x = pattern_name(next(x for x in d.kids if is_(x, 'pattern')))
        return f'(let {plain(x)} := {go([y for y in d.kids if is_(y, "expression")][-1])}; {value(f, at, e.kids[-1], local | {x})})'
    if is_(k, 'Pexp_match'):
        cases = []
        for c in items(e.kids[2]):
            if len(c.kids) != 2: raise Unknown(c)
            names = set(); p = pattern(f, at, c.kids[0], names); cases.append(f'| {p} => {value(f, at, c.kids[1], local | names)}')
        return f'(match {go(e.kids[1])} with {" ".join(cases)})'
    if is_(k, 'Pexp_record'):
        l = next(x for x in e.kids if x.text == '[').kids; m = re.match(r'"(\w+)\.', l[0].text); hold = [files[m[1]]] if m else [f] + [files[m] for m in f.opens if m in files]
        have = [label(f, at, x.text, hold) for x in l]
        if e.kids[-1].text != 'None': raise Unknown(e)
        r, = [(g, r) for g in hold for r, ls in g.labels.items() if ls == have]
        return '({ ' + ', '.join(f'{plain(a)} := {go(x.kids[0])}' for a, x in zip(have, l)) + f' }} : {declared(*r)})'
    if is_(k, 'Pexp_construct'):
        n = name(k)
        if e.kids[1].text == 'None': return {'[]': '[]', 'true': 'true', 'false': 'false', 'None': 'none'}.get(n) or case(f, at, n)
        a = [go(x) for x in several(e.kids[1].kids[0], 'Pexp_tuple')]
        if n == '::' and len(a) == 2: return f'({a[0]} :: {a[1]})'
        if n == 'Some' and len(a) == 1: return f'(some {a[0]})'
    if is_(k, 'Pexp_apply'):
        g, a = call(e)
        if g in local: raise Unknown(f'{g} is local')
        if g in ('&&', '||') and len(a) == 2: return f'({go(a[0])} {g} {go(a[1])})'
        if g == 'not' and len(a) == 1: return f'(!{go(a[0])})'
        if g in ORDER and len(a) == 2: return f'(decide ({go(a[0])} {ORDER[g]} {go(a[1])}))'
        if g in SUMS and len(a) == 2: return f'({go(a[0])} {SUMS[g]} {go(a[1])})'
        h, x = found(f, at, g, 'values', busy and busy[-1][1] and busy[-1][0] == (f.module, g)); n = defined(h, x)
        if len(a) != n: raise Unknown(f'{g} with {len(a)} arguments')
        return f'({full(h, x)} {" ".join(go(x) for x in a)})'
    raise Unknown(e)
def defined(f, x):
    """How many arguments a word has. It is written when it is not there yet."""
    if (f.module, x) in made: return made[f.module, x]
    at, again, d = f.values[x]; tags = [y.text for y in d.kids if y.text.startswith('attribute')]
    if tags not in (['attribute "def"'], ['attribute "def"', 'attribute "decreases"']) or attributes(d) != tags: raise Unknown(f'{x} is no definition: {attributes(d)}')
    e = [y for y in d.kids if is_(y, 'expression')][-1]; args = []
    if not is_(e.kids[0], 'Pexp_function') or x in f.types: raise Unknown(x)
    for y in items(e.kids[1]):
        q = next(z for z in y.kids if is_(z, 'pattern'))
        if not is_(q.kids[0], 'Ppat_constraint') or not is_(y, 'Pparam_val'): raise Unknown(q)
        args.append((pattern_name(q), kind(f, at, q.kids[2])))
    if len(dict(args)) != len(args): raise Unknown(args)
    made[f.module, x] = len(args); c = next((z for y in e.kids for z in ([y] if is_(y, 'Pconstraint') else y.kids) if is_(z, 'Pconstraint')), None)
    k = ' : ' + kind(f, at, c.kids[0]) if c else ''      # Lean finds the one that is not said
    busy.append(((f.module, x), again)); body = value(f, at, e.kids[-1].kids[0], {a for a, _ in args}); busy.pop()
    end = f'\ntermination_by {MEASURE[full(f, x)]}' if len(tags) > 1 else ''
    out.append(f'def {full(f, x)}' + ''.join(f' ({plain(a)} : {t})' for a, t in args) + f'{k} :=\n  {body}{end}\n'); return len(args)
if __name__ == '__main__':
    other = dict(a.split('=', 1) for a in sys.argv[2:]); order = (here.parent/'order.txt').read_text().split(); need = ['Area_spec', 'Shape_spec', 'Sort_laws', 'Edge_spec', 'Edge_plain']
    for l in order:
        place = l.removeprefix('In_shapes:'); module = place.split('/')[-1].capitalize()
        if module not in need: continue
        if module in files: sys.exit(f'{module} is there twice')
        p = place+'.ml'; read(sys.argv[1], module, other.pop(p, str(native/p if '/' in p else here.parent/p)))
    if sorted(files) != sorted(need) or other: sys.exit(f'not there: {set(need)-set(files)} {other}')
    # A file that is opened and not read must have none of the words: In_shapes only has modules, and the others are asked here.
    for w in WANTED:
        f, x = found(files['Edge_plain'], 10**9, w, 'values'); defined(f, x)
    print('/-! The words of edge_plain.ml, and those on which they rest. Written by translate.py. -/\nset_option linter.all false\n')
    print('\n'.join(out))
