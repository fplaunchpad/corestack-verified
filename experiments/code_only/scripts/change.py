"""change.py TREE CONTRACTS PROOF OUT.json: every place in the code of a proof where a change of the list fits, in the order of the build and of the text."""
import json, pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import ml, split
KINDS = 'strict more less swap turn unguard always drop andor sign skip start refuse field loop raise'.split()
def is_specification(path): return bool(re.search(r'(^|_)(spec|laws|plain|meaning|says)$', path.split('/')[-1]))
FLIP = {'<': '<=', '<=': '<', '>': '>=', '>=': '>'}
def records(p):
    "Each field with the fields of its record, in the order of the type."
    out = {}
    for u in p.units:
        for i in u.items:
            if i.kind != 'type': continue
            w = i.words
            for k, t in enumerate(w):
                if t.s in ('{', '#{') and w[k + 1].k == 'id' and w[k + 2].s == ':' :
                    q = ml.close(w, k); names = [w[k + 1].s]; z = k + 1
                    while z < q:
                        if w[z].k == 'br' and w[z].s in ml.OPEN: z = ml.close(w, z) + 1; continue
                        if w[z].s == '|' : names = []; break
                        if w[z].s == ';' and z + 1 < q: names.append(w[z + 2].s if w[z + 1].s == 'mutable' else w[z + 1].s)
                        z += 1
                    for n in names: out.setdefault(n, []).append((u, names))
    return out
def places(u, i, fields, bare=False):
    """(kind, start, end, new text, what) for each place in the body of a function."""
    text = u.text; w = i.body; t = ml.tree(w); out = []
    S = lambda n: text[w[n.a].a:w[n.b - 1].b]
    def put(kind, a, b, new, end=None): out.append([kind, a, b, new])
    whole = lambda kind, n, new: put(kind, w[n.a].a, w[n.b - 1].b, new)
    atom = lambda n: S(n) if n.kind in ('id', 'num', 'paren', 'unit', 'field', 'list', 'record', 'str', 'chr') else f'({S(n)})'
    def go(n, funs, branch=False):
        if n.kind == 'ghost': return
        if n.kind == 'none': return
        k = n.kids; kind = n.kind
        def swap(a, b):
            if a.kind == 'ghost' or b.kind == 'ghost' or S(a) == S(b) or 'ghost_' in (S(a) if a.kind == 'ghost' else ''): return
            x, y = w[a.a].a, w[b.b - 1].b; put('swap', x, y, S(b) + text[w[a.b - 1].b:w[b.a].a] + S(a))
        if kind == 'op':
            s, at = n.x; tok = w[at]
            if s in FLIP: put('strict', tok.a, tok.b, FLIP[s])
            if s in ('-', '/'): x, y = k; (S(x) != S(y)) and whole('swap', n, f'(({S(y)}) {s} ({S(x)}))')
            if s in ('+', '-', '&&', '||'): whole('drop', n, S(k[0]))
            if s in ('&&', '||'): whole('andor', n, f'(({S(k[0])}) {"||" if s == "&&" else "&&"} ({S(k[1])}))')
            if s in ('+', '-'): put('sign', tok.a, tok.b, '-' if s == '+' else '+')
            if s == '::': whole('skip', n, S(k[1]))
        if kind == 'app':
            f, args = k[0], k[1:]
            if f.kind == 'sign' or f.kind == 'id':
                name = w[f.b - 2].s if f.kind == 'sign' else f.x.split('.')[-1]
                if f.kind == 'sign':
                    tok = w[f.b - 2]
                    if tok.s in FLIP: put('strict', tok.a, tok.b, FLIP[tok.s])
                    if tok.s in ('+', '-') and len(args) == 2: put('sign', tok.a, tok.b, '-' if tok.s == '+' else '+'); whole('drop', n, atom(args[0]))
                    if len(args) == 2 and tok.s in ('-', '/'): swap(*args)
                else:
                    if name in ('add', 'sub') and len(args) == 2: put('sign', w[f.b - 1].a, w[f.b - 1].b, 'sub' if name == 'add' else 'add'); whole('drop', n, atom(args[0]))
                    if name == 'Some' and len(args) == 1: whole('refuse', n, 'None')
                    for a, b in zip(args, args[1:]): swap(a, b)
                    if f.x in funs and funs[f.x]: whole('loop', n, '(' + ' '.join([S(f)] + [f'(ghost_ {p})' if g else p for p, g in funs[f.x]]) + ')')
            for a in args:
                if a.kind == 'num' and S(a) in ('0', '0Z'): whole('start', a, S(a).replace('0', '1'))
        if kind == 'tuple' and k[0].kind != 'tuple': swap(k[0], k[1])
        elif kind == 'tuple': swap(k[0].kids[1], k[1])
        if kind == 'num' and re.fullmatch(r'[\d_]+Z?', S(n)):
            v = S(n); z = 'Z' if v.endswith('Z') else ''; m = int(v.rstrip('Z').replace('_', ''))
            whole('more', n, f'{m + 1}{z}'); whole('less', n, f'{m - 1}{z}' if m else f'(-1{z})')
        if kind == 'id':
            if n.x in ('true', 'false'): whole('refuse', n, 'false' if n.x == 'true' else 'true')
        if kind == 'if':
            c = S(k[0])
            if len(k) == 3:
                whole('turn', n, f'(if not ({c}) then ({S(k[1])}) else ({S(k[2])}))'); whole('unguard', n, f'({S(k[2])})'); whole('always', n, f'({S(k[1])})')
                whole('raise', k[1], 'RAISE'); whole('raise', k[2], 'RAISE')
        if kind == 'arm': whole('raise', k[-1], 'RAISE')
        if kind == 'field' :
            tok = w[n.x]; put('field', tok.a, tok.b, tok.s)
        if kind == 'arm':   # numbers in the pattern
            for z in range(n.x, k[0].a):
                if w[z].s == '->': break
                if w[z].k == 'num' and re.fullmatch(r'[\d_]+Z?', w[z].s):
                    v = w[z].s; Zs = 'Z' if v.endswith('Z') else ''; m = int(v.rstrip('Z').replace('_', '')); put('more', w[z].a, w[z].b, f'{m + 1}{Zs}'); put('less', w[z].a, w[z].b, f'{m - 1}{Zs}' if m else f'-1{Zs}')
        inner = funs
        if kind == 'let':
            names, rec = n.x
            for h, rhs in zip(names, k):
                if rhs.kind == 'num' and S(rhs) in ('0', '0Z'): whole('start', rhs, S(rhs).replace('0', '1'))
                q = ml.params(h) if h and (h[0].s == '(' or h[0].k == 'id') else None
                if rec and h[0].k == 'id' and q: inner = {**inner, h[0].s: None if any(x is None for x, _ in q) else [(x, g) for x, g in q]}
        for z in k: go(z, inner)
    own = i.params if i.rec else None
    funs = {i.name: own if own and all(x for x, _ in own) else None} if i.rec else {}
    go(t, funs)
    good = []
    for kind, a, b, new in out:
        if kind == 'field':
            options = []
            for _, names in fields.get(new, []):
                k = names.index(new); options += [x for x in names[k + 1:] + names[:k] if x not in options]
            if options: good.append((kind, a, b, options))
        elif text[a:b] != new: good.append((kind, a, b, [new]))
    good.sort(key=lambda z: (z[1], z[2])); return good
def main():
    tree, contracts, proof, to = sys.argv[1:5]; p = split.Proof(tree, contracts, proof); fields = records(p); out = {'code': [], 'outside': []}; said = []
    for u, i in p.code():
        if is_specification(u.path): continue
        said.append((u.path, i.name))
        for kind, a, b, new in places(u, i, fields): out['code'].append(dict(kind=kind, file=u.path, function=i.name, start=a, end=b, old=u.text[a:b], new=new, line=u.text.count('\n', 0, a) + 1))
    for u in p.runs:
        for i in u.items:
            if i.kind != 'let': continue
            try: l = places(u, i, fields)
            except SyntaxError as e: print('not read', u.path, i.name, e); continue
            for kind, a, b, new in l: out['outside'].append(dict(kind=kind, file=u.path, function=i.name, start=a, end=b, old=u.text[a:b], new=new, line=u.text.count('\n', 0, a) + 1))
    json.dump(out, open(to, 'w'), indent=0)
    print(f'== {proof}'); by = {}
    for f, n in said: by.setdefault(f, []).append(n)
    for f, n in by.items(): print(f'code     {f}.ml: {" ".join(n)}')
    print('outside ', ' '.join(u.path + '.ml' for u in p.runs))
    spec = sorted({v.path for v, j in p.statement.values() if j.kind == 'let'} | {u.path for u in p.units if is_specification(u.path)}); print('files with specification:', ' '.join(spec))
    for part in out: print(f'places in {part}:', ' '.join(f'{k} {sum(x["kind"] == k for x in out[part])}' for k in KINDS))
if __name__ == '__main__': main()
