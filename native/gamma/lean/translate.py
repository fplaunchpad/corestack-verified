"""Writes the definitions of gamma_spec.ml in Lean, over whole numbers. usage: translate.py VOX [FILE.ml] > Spec.lean
The compiler parses the file, and ../../lean/vox2lean.py reads its syntax tree. Same.lean proves that every definition is
the one of Answer.lean. The program stops at anything that it does not know. Machine integers are written as whole numbers:
they occur only as numbers of the list, answers, halvings and in `n - 1` below a test `0 < n`, where nothing overflows."""
import pathlib, re, subprocess, sys
here = pathlib.Path(__file__).resolve().parent
source = (here.parents[1] / 'lean/vox2lean.py').read_text(); assert source.endswith('\nmain()\n')
exec(source[:-len('main()\n')])      # tree, items, is_, name, call, strip, Unknown, pattern_name
TYPES = {'Bigint.t': 'ℤ', 'int': 'ℤ', 'list int': 'List ℤ', 'span': 'ℤ × ℤ', 'chain': 'Answer.Chain', 'certificate': 'Answer.Certificate'}
DECLARED = {'chain': 'Stop Bigint.t Bigint.t Step Bigint.t Bigint.t chain', 'span': 'low Bigint.t high Bigint.t', 'answer': 'g_low int g_high int proof certificate',
    'certificate': 'window Bigint.t halvings int ratio span square span odd chain log span shape span rate span below chain above chain'}
FIELDS = {'low': '1', 'high': '2'} | {f: f for f in 'window halvings ratio square odd log shape rate below above'.split()}
ANSWER = {'g_low': 'low', 'g_high': 'high', 'proof': 'c'}
SUMS = {'+', '-', '*', 'Bigint.add', 'Bigint.mul'}; SIGN = {'Bigint.add': '+', 'Bigint.mul': '*'}; ORDER = {'<': '<', '<=': '≤', '=': '='}
made = {}                            # name -> arguments
def flat(text):
    """The compiler indents by the depth modulo 36. Between two lines the depth rises by at most 2, and every list has a line that closes it."""
    out, was = [], 0
    for l in text.split('\n'):
        if not l.strip() or l.strip() in ('Closed', 'Open'): continue          # of a tuple, printed without its depth
        d = (len(l) - len(l.lstrip())) // 2; d += (was + 2 - d) // 36 * 36
        out.append(' ' * (2 * d) + l.lstrip()); was = d
    return '\n'.join(out)
def value(e, local, answer):
    e = strip(e); k = e.kids[0]; go = lambda x: value(x, local, answer)
    if is_(k, 'Pexp_ident'):
        x = name(k).replace("'", "₁")
        if x not in local: raise Unknown(f'{x} is not local')
        return x
    if is_(k, 'Pexp_constant'):
        m = re.fullmatch(r'PConst_int \(([\d_]+),(?:Some Z|None)\)', e.kids[1].kids[0].text)
        if not m: raise Unknown(f'not a whole number: {e}')
        return m[1].replace('_', '')
    if is_(k, 'Pexp_field'):
        f = re.match(r'"(\w+)"', e.kids[2].text)[1]
        if is_(e.kids[1].kids[0], 'Pexp_ident') and name(e.kids[1].kids[0]) == answer: return ANSWER[f]
        return f'{go(e.kids[1])}.{FIELDS[f]}'
    if is_(k, 'Pexp_ifthenelse'):
        return f'(if {go(e.kids[1])} then {go(e.kids[2])} else {go(e.kids[3].kids[0])})'
    if is_(k, 'Pexp_let'):
        if 'Nonrec' not in ' '.join(x.text for x in e.kids[:2]): raise Unknown(e)
        d, = [x for x in next(x for x in e.kids if x.text == '[').kids if x.text == '<def>']
        x = fresh(pattern_name(next(x for x in d.kids if is_(x, 'pattern'))), local)
        return f'(let {x} : ℤ := {go([y for y in d.kids if is_(y, "expression")][-1])}; {value(e.kids[-1], local | {x}, answer)})'
    if is_(k, 'Pexp_match'):
        out = []
        for c in items(e.kids[2]):
            p = c.kids[0].kids; n = name(p[0])
            if n == '[]' and len(c.kids) == 2: out.append(f'| [] => {value(c.kids[1], local, answer)}'); continue
            inner = p[1].kids[1] if len(p[1].kids) == 2 else None
            if len(c.kids) != 2 or n not in ('Stop', 'Step', '::') or inner is None: raise Unknown(c)
            q = [x for x in next(x for x in inner.kids if x.text == '[').kids if is_(x, 'pattern')]; bound = []
            for x in q: bound.append('_' if x.kids[0].text.startswith('Ppat_any') else fresh(pattern_name(x), local | set(bound)))
            if len(bound) != (3 if n == 'Step' else 2): raise Unknown(c)
            head = ' :: '.join(bound) if n == '::' else f'.{n.lower()} {" ".join(bound)}'
            out.append(f'| {head} => {value(c.kids[1], local | set(bound), answer)}')
        return f'(match {go(e.kids[1])} with {" ".join(out)})'
    if is_(k, 'Pexp_apply'):
        f, a = call(e); f = f.removeprefix('Whole.')
        if f in ('&&', '||') and len(a) == 2: return f'({go(a[0])} {f} {go(a[1])})'
        if f in ORDER and len(a) == 2: return f'decide ({go(a[0])} {ORDER[f]} {go(a[1])})'
        if f in SUMS and len(a) == 2: return f'({go(a[0])} {SIGN.get(f, f)} {go(a[1])})'
        if f in ('of_int', 'Bigint.of_int') and len(a) == 1: return go(a[0])
        if made.get(f) == ['unit'] and is_(a[0].kids[0], 'Pexp_construct') and name(a[0].kids[0]) == '()': return f'«{f}»'
        if f in made and len(made[f]) == len(a): return f'(«{f}» {" ".join(go(x) for x in a)})'
    raise Unknown(e)
def fresh(x, local):
    x = x.replace("'", "₁")
    if not re.fullmatch(r'[a-z][a-z0-9_₁]*', x) or x in LEAN or x in ('mod', 'if', 'let') or x in made or x in local: raise Unknown(f'binds {x}')
    return x
def define(d):
    p = next(x for x in d.kids if is_(x, 'pattern')); e = [x for x in d.kids if is_(x, 'expression')][-1]; f = pattern_name(p); args = []
    if f in made or not re.fullmatch(r'[a-z_]+', f) or not any(x.text == 'attribute "def"' for x in d.kids) or not is_(e.kids[0], 'Pexp_function'): raise Unknown(f)
    for x in items(e.kids[1]):
        q = next(y for y in x.kids if is_(y, 'pattern')); unit = q.kids[0].text.startswith('Ppat_construct "()"')
        args.append(('()', 'unit') if unit else (pattern_name(q).replace("'", "₁"), type_name(q.kids[2])))
    if len(dict(args)) != len(args): raise Unknown(args)
    made[f] = [t for _, t in args]; e = strip(e.kids[-1].kids[0]); said = ''; answer = None; end = ''
    for a, t in args:
        if t == 'answer': answer = a; said += ' (c : Answer.Certificate) (low high : ℤ)'
        elif t != 'unit': said += f' ({a} : {TYPES[t]})'
    local = {a for a, _ in args}; out = value(e, local, answer)
    boolean = f.endswith('_ok') or f in ('valid', 'bounded')
    if made[f][-1] == 'int' and f'«{f}»' in out:       # over a machine integer that is tested first
        n = args[-1][0]
        if not out.startswith(f'(if decide (0 < {n}) then '): raise Unknown(f'{f} does not begin with a test of {n}')
        out = out.replace(f'(if decide (0 < {n}) then ', f'(if h : 0 < {n} then ', 1); end = f'\ntermination_by {n}.toNat\ndecreasing_by omega'
    return f'def «{f}»{said} : {"Bool" if boolean else "ℤ"} :=\n  {out}{end}\n'
def declared(item):
    d, = items(item.kids[0].kids[0]) if item.kids[0].kids else items(item.kids[1]); t = name(Node(d.text.split(' (')[0]))
    words = re.findall(r'(?<!attribute )"([\w.]+)"', repr(d)); said = ' '.join(w for w in words if w != 'inductive').replace(f'{t} ', '', 1) if words[0] == t else ' '.join(words)
    if said != DECLARED.get(t): raise Unknown(f'type {t}: {said}')
if __name__ == '__main__':
    r = subprocess.run([sys.argv[1], '-dparsetree', '-stop-after', 'parsing', '-extension', 'refinement_types', '-extension', 'small_numbers',
        sys.argv[2] if len(sys.argv) > 2 else here.parent / 'gamma_spec.ml'], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr)
    print('import Answer\n/-! Written by translate.py from gamma_spec.ml. -/\nset_option linter.all false\nnamespace Vox\n')
    def walk(rest, opened, inside):
        if opened: first, *rest = rest
        if opened and (not is_(first.kids[0], 'Pstr_open') or f'Pmod_ident "{opened}"' not in repr(first)): raise Unknown(f'has to begin with open {opened}')
        for item in rest:
            k = item.kids[0]
            if is_(k, 'Pstr_value'):
                for d in items(item.kids[1]): print(define(d))
            elif is_(k, 'Pstr_type') and not inside: declared(item)
            elif is_(k, 'Pstr_module') and not inside and 'module "Whole"' in repr(item) + '"': walk(next(x for x in every(item) if x.text == '[').kids, 'Bigint', True)
            elif is_(k, 'Pstr_module') and not inside: walk(next(x for x in every(item) if x.text == '[').kids, 'Bigint', True)
            else: raise Unknown(k.text)
    def every(n):
        yield n
        for x in n.kids: yield from every(x)
    walk(tree(flat(r.stdout + r.stderr)).kids[0].kids, None, False)
    print('end Vox')
