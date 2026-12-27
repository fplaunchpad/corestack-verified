"""Writes the definitions of a Vox specification as Lean.

    vox2lean.py [--contract MODULE] VOX NAMESPACE FILE.ml... > Out.lean

With --contract, `Contract.f` in the files is the function `f` of the Lean module MODULE,
which takes and gives natural numbers (../voxlean).

The compiler parses each file and prints the syntax tree (-dparsetree). This program
turns every [@def] into a Lean definition over Int. Each +, - and * is wrapped to the
63 bits of OCaml's int, as in the compiler's own model for the solver.

Names are read as they are spelled, so the program stops wherever a name could mean
something else: a module, an include, an external, an open of a file that is not
translated, or a new meaning for an operator, for a name used here or for a translated
definition. It also stops at anything that it does not know. Other parts of the files are left out: proofs, code and
refinements. A refinement can only restrict a definition, never change its value."""
import re, subprocess, sys

class Node:
    def __init__(s, text): s.text, s.kids = text, []
    def __repr__(s): return s.text + (repr(s.kids) if s.kids else '')

def tree(text):
    root = Node('root'); stack = [(-1, root)]
    for line in text.split('\n'):
        body = line.lstrip()
        if not body or body == ']': continue
        at = len(line) - len(body)
        while stack[-1][0] >= at: stack.pop()
        n = Node(re.sub(r' \([\w./]+\.ml\[.*$', '', body)); stack[-1][1].kids.append(n); stack.append((at, n))
    return root

class Unknown(Exception): pass
def name(n): return re.search(r'"(.*)"', n.text)[1]
def items(n):
    if n.text == '[]': return []
    assert n.text == '[', n
    return n.kids
def is_(n, tag): return n.text.split(' ')[0] == tag

LEAN = {'end', 'from', 'at', 'in', 'then', 'open', 'def', 'where', 'section', 'example', 'meta', 'by', 'fun', 'show', 'have'}
def ident(x):
    if '.' in x: raise Unknown(x)
    return f'«{x}»' if x in LEAN else x
FLAGS = set()          # the arguments of type bool of the definition at hand
PLAIN = []             # not empty inside a termination measure
COMPARE = {'<': '<', '<=': '≤', '>': '>', '>=': '≥', '=': '=', '<>': '≠'}
KNOWN = {'Int.Refined.div', 'Iarray.length', 'Iarray.Refined.get'}
HELPERS = {'wrap', 'length', 'get'}      # names in Int63.lean
SCOPE = set()         # the arguments and local names of the definition at hand
def fresh(x):
    """A name that a translated file may bind."""
    if not re.fullmatch(r"[a-z_][A-Za-z0-9_']*", x) or x in HELPERS: raise Unknown(f'binds {x}')
    return x
kinds = {}            # function -> 'int', 'bool', 'list' or the name of a type
constructors = {}     # constructor -> type

def pattern_name(p):
    k = p.kids
    if is_(k[0], 'Ppat_constraint'): return pattern_name(k[1])
    if is_(k[0], 'Ppat_var'): return name(k[0])
    raise Unknown(p)
def type_name(t):
    k = t.kids[0]
    if is_(k, 'Ptyp_refine'): return type_name(t.kids[2])
    if not is_(k, 'Ptyp_constr'): raise Unknown(t)
    n = name(k); arg = items(t.kids[1])
    if n in ('iarray', 'list'): return f'{n} {type_name(arg[0])}'
    return ALIAS.get(n, n)
ALIAS = {}
CONTRACT = []         # the Lean module of the contracts
def lean_type(t): return {'int': 'Int', 'bool': 'Bool', 'iarray int': 'Array Int', 'list int': 'List Int'}.get(t) or (t.capitalize() if t in constructors.values() else (_ for _ in ()).throw(Unknown(t)))

def call(e):
    """The function and the arguments of an application."""
    f = e.kids[1].kids[0]
    if not is_(f, 'Pexp_ident') or name(f) in SCOPE: raise Unknown(e)
    given = [a for a in items(e.kids[2]) if a.text != '<arg>']
    if any(not is_(a, 'Nolabel') for a in given): raise Unknown(e)
    return name(f), [a.kids[0] for a in given]

def number(e):
    m = re.match(r'PConst_int \((-?[\d_]+),None\)', e.kids[1].kids[0].text)
    if not m: raise Unknown(e)
    return int(m[1].replace('_', ''))

def prop(e):
    k = e.kids[0]
    if is_(k, 'Pexp_ident') and name(k) in FLAGS: return f'({ident(name(k))} = true)'
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if f in ('&&', '||'): return f"({prop(a[0])} {'∧' if f == '&&' else '∨'} {prop(a[1])})"
        if f in COMPARE: return f'({value(a[0])} {COMPARE[f]} {value(a[1])})'
        if kinds.get(f) == 'bool': return f'({value(e)} = true)'
    raise Unknown(e)

def value(e, want=None):
    k = e.kids[0]
    if is_(k, 'Pexp_ident'):
        if name(k) not in SCOPE: raise Unknown(f'{name(k)} is not an argument or a local name')
        return ident(name(k))
    if is_(k, 'Pexp_constant'): v = number(e); return f'({v})' if v < 0 else str(v)
    if is_(k, 'Pexp_ifthenelse'):
        if not e.kids[3].text == 'Some': raise Unknown(e)
        return f'(if {prop(e.kids[1])} then {value(e.kids[2], want)} else {value(e.kids[3].kids[0], want)})'
    if is_(k, 'Pexp_let'):
        if 'Nonrec' not in ' '.join(x.text for x in e.kids[:2]): raise Unknown(e)
        lists = [x for x in e.kids if x.text == '[']; d = [x for x in lists[0].kids if x.text == '<def>']
        if len(d) != 1: raise Unknown(e)
        inner = [x for x in d[0].kids if is_(x, 'expression')][-1]; p = [x for x in d[0].kids if is_(x, 'pattern')][0]
        x = fresh(pattern_name(p)); bound = value(strip(inner)); had = x in SCOPE, x in FLAGS
        SCOPE.add(x); FLAGS.discard(x); rest = value(e.kids[-1], want)
        if not had[0]: SCOPE.discard(x)
        if had[1]: FLAGS.add(x)
        return f'(let {ident(x)} := {bound}; {rest})'
    if is_(k, 'Pexp_match'):
        cases = []
        for c in items(e.kids[2]):
            p = c.kids[0].kids
            if not is_(p[0], 'Ppat_construct') or p[1].text != 'None' or len(c.kids) != 2: raise Unknown(c)
            cases.append(f'| .{name(p[0]).lower()} => {value(c.kids[1], want)}')
        return f'(match {value(e.kids[1])} with {" ".join(cases)})'
    if is_(k, 'Pexp_construct'):
        n = name(k)
        if n == '[]': return '[]'
        if n in ('true', 'false'): return n
        if n == '::':
            pair = e.kids[1].kids[0]; both = [x for x in items(pair.kids[1])]
            both = [x if is_(x, 'expression') else x.kids[0] for x in both if is_(x, 'expression') or x.kids]
            if len(both) != 2: raise Unknown(e)
            return f'({value(both[0])} :: {value(both[1])})'
        if n in constructors and e.kids[1].text == 'None': return f'{constructors[n].capitalize()}.{n.lower()}'
    if is_(k, 'Pexp_apply'):
        f, a = call(e)
        if want == 'bool' and (f in COMPARE or f in ('&&', '||')): return f'(decide {prop(e)})'
        if f in ('+', '-', '*') and len(a) == 2:
            sum_ = f'({value(a[0])} {f} {value(a[1])})'
            return sum_ if PLAIN else f'(wrap {sum_})'
        if f == 'Int.Refined.div': return f'(wrap (Int.tdiv {value(a[0])} {value(a[1])}))'
        if f == 'Iarray.length': return f'(length {value(a[0])})'
        if f == 'Iarray.Refined.get': return f'(get {value(a[0])} {value(a[1])})'
        if CONTRACT and re.fullmatch(r'Contract\.[a-z][a-z0-9_]*', f):
            return f"(Int.ofNat (_root_.{ident(f[9:])} {' '.join(f'(Int.toNat {value(x)})' for x in a)}))"
        if f in kinds: return f"({ident(f)} {' '.join(value(x) for x in a)})"
    raise Unknown(e)

def strip(e):
    """An expression without a type annotation around it."""
    return strip(e.kids[1]) if is_(e.kids[0], 'Pexp_constraint') else e

def result(e):
    k = e.kids[0]
    if is_(k, 'Pexp_ifthenelse'):
        found = [result(e.kids[2]), result(e.kids[3].kids[0])]
    elif is_(k, 'Pexp_let'): return result(e.kids[-1])
    elif is_(k, 'Pexp_match'): found = [result(c.kids[1]) for c in items(e.kids[2])]
    elif is_(k, 'Pexp_construct'): n = name(k); return {'true': 'bool', 'false': 'bool', '[]': 'list int', '::': 'list int'}.get(n) or constructors[n]
    elif is_(k, 'Pexp_apply'):
        f, _ = call(e)
        return 'bool' if f in COMPARE or f in ('&&', '||') else kinds.get(f, 'int')
    else: return 'int'
    if len(set(found)) != 1: raise Unknown((found, e))
    return found[0]

def definition(d):
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]
    f = pattern_name(p); parts = e.kids
    if not is_(parts[0], 'Pexp_function'): raise Unknown(e)
    args = []
    for x in items(parts[1]):
        if is_(x, 'Pparam_val'):
            q = next(y for y in x.kids if is_(y, 'pattern'))
            if not is_(q.kids[0], 'Ppat_constraint'): raise Unknown(q)
            args.append((ident(fresh(pattern_name(q))), type_name(q.kids[2])))
        else: raise Unknown(x)
    FLAGS.clear(); FLAGS.update(a for a, t in args if t == 'bool')
    SCOPE.clear(); SCOPE.update(a.strip('«»') for a, t in args)
    if len(SCOPE) != len(args): raise Unknown(f'{f} has two arguments of one name')
    body = strip(parts[-1].kids[0]); kinds[f] = kind = result(body)
    down = [x for x in d.kids if x.text == 'attribute "decreases"']
    out = f"def {ident(f)} {' '.join(f'({a} : {lean_type(t)})' for a, t in args)} : {lean_type(kind)} :=\n  {value(body, kind)}\n"
    if down:
        measure = find(down[0], 'expression')
        # Lean checks for itself that the measure goes down, so it needs no wrapping.
        PLAIN.append(1); text = value(measure); PLAIN.clear()
        out += f"termination_by ({text}).toNat\ndecreasing_by all_goals (simp only [wrap, length] at *; (repeat' split) <;> omega)\n"
    return out
def constants(d):
    """An array of numbers, a hundred to a definition."""
    p = next(x for x in d.kids if is_(x, 'pattern')); f = ident(pattern_name(p))
    e = strip([x for x in d.kids if is_(x, 'expression')][-1])
    if not is_(e.kids[0], 'Pexp_array'): raise Unknown(f)
    v = [number(x) for x in items(e.kids[1])]
    parts = [v[i:i+100] for i in range(0, len(v), 100)]
    out = [f"def {f}{i} : List Int := [{', '.join(map(str, q))}]" for i, q in enumerate(parts)]
    return '\n'.join(out) + f"\ndef {f} : Array Int := (List.flatten [{', '.join(f'{f}{i}' for i in range(len(parts)))}]).toArray\n"
def find(n, tag):
    for k in n.kids:
        if is_(k, tag): return k
        r = find(k, tag)
        if r: return r

def main():
    if sys.argv[1] == '--contract': CONTRACT.append(sys.argv[2]); del sys.argv[1:3]
    vox, space, *files = sys.argv[1:]
    print(''.join(f'import {m}\n' for m in CONTRACT) + f'import Envspec.Int63\n\n/-! Written by `native/lean/vox2lean.py` from {", ".join(f.split("/")[-1] for f in files)}. Do not edit. -/\n\nnamespace {space}\nopen Envspec.Int63\n')
    done = set()      # modules of the files that are translated
    top = set()       # every name that these files bind at the top
    for f in files:
        r = subprocess.run([vox, '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers', f], capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr)
        for item in tree(r.stdout + r.stderr).kids[0].kids:
            if not is_(item, 'structure_item'): raise Unknown(item.text)
            k = item.kids
            if is_(k[0], 'Pstr_open'):
                m = re.search(r'Pmod_ident "(\w+)"', repr(item))
                if not m or m[1] not in done: raise Unknown('open of a file that is not translated')
                continue
            if not any(is_(k[0], t) for t in ('Pstr_type', 'Pstr_value', 'Pstr_attribute')): raise Unknown(k[0].text)
            if is_(k[0], 'Pstr_type'):
                for t in items(k[1]):
                    text = repr(t)
                    if 'Ptype_variant' in text:
                        cs = re.findall(r'(?:^|[\[, ])"(\w+)"', text.split('Ptype_variant')[1].split('ptype_private')[0]); n = name(t)
                        if not cs or 'Ptyp_' in text or set(cs) & set(constructors): raise Unknown(t)
                        for c in cs: constructors[c] = n
                        print(f"inductive {n.capitalize()} | {' | '.join(c.lower() for c in cs)}\nderiving DecidableEq, Repr\n")
                    else:
                        m = next(x for x in t.kids if x.text == 'ptype_manifest =').kids[0]
                        if m.text == 'Some':
                            try: ALIAS[name(t)] = type_name(m.kids[0])
                            except Unknown: ALIAS[name(t)] = 'not known'
            elif is_(k[0], 'Pstr_value'):
                for d in [x for x in items(k[1]) if x.text == '<def>']:
                    for x in re.findall(r'Ppat_(?:var|alias) "([^"]*)"', repr(next(y for y in d.kids if is_(y, 'pattern')))):
                        if fresh(x) in top: raise Unknown(f'binds {x} twice')
                        top.add(x)
                    if any(x.text == 'attribute "def"' for x in d.kids): print(definition(d))
                    elif find(d, 'Pexp_array'): print(constants(d))
        done.add(f.split('/')[-1][:-3].capitalize())
    print(f'end {space}')
main()
