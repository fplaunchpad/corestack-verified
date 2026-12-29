"""A first script for the link between Vox and Lean: link.py FOLDER (native/spei). It reads the premises out of for_lean in build.sh and out of Asked.month and Asked.scale, and evaluates both on whole
numbers at and beside each limit. It does the same for height, beyond and edge of plain_index.ml by their text. It compares; it does not prove."""
import itertools, pathlib, re, sys
p = pathlib.Path(sys.argv[1]); b = (p / 'build.sh').read_text(); lean = (p / 'lean/Asked.lean').read_text(); plain = (p / 'plain_index.ml').read_text()
t = b[b.index('let (for_lean @ total)'):]; t = t[t.index('{u : unit |') + 11:]; t = t[:t.index('} =\n')]
t = t.replace('Asked_spec.', '').replace('Plain_index.', ''); t = re.sub(r'Bigint\.\( (\S+) \)', lambda g: f'op["{g[1]}"]', t); t = re.sub(r'(\d)Z', r'\1', t)
def parse(s):
    """prefix applications op[".."] x y of OCaml as Python calls"""
    k = re.findall(r'op\["[^"]+"\]|let|in|&&|\(|\)|=|[A-Za-z_][\w.]*|-?\d[\d_]*', s); i = 0
    def atom():
        nonlocal i; x = k[i]; i += 1
        if x == '(': e = app(); assert k[i] == ')'; i += 1; return e
        return x if not x.startswith('op[') else x
    def app():
        nonlocal i; h = atom()
        if h == 'month_at': i += 3; return 'n'
        return f'{h}({atom()}, {atom()})' if h.startswith('op[') else h
    lets = []
    while k[i] == 'let': n = k[i + 1]; i += 3; e = app(); assert k[i] == 'in'; i += 1; lets.append((n, e))
    parts = [app()]
    while i < len(k): assert k[i] == '&&', k[i]; i += 1; parts.append(app())
    return lets, parts
lets, parts = parse(t); OP = {'*': lambda x, y: x * y, '-': lambda x, y: x - y, '<=': lambda x, y: x <= y, '<': lambda x, y: x < y}
class R: pass
def vox(m, s, b0, l2, l3, a, b_, far):
    n, q, g = R(), R(), R(); n.m, n.s, n.together, n.two, n.three = m, s, b0, l2, l3; g.a, g.b = a, b_; q.scale, q.far = g, far; e = {'op': OP, 'n': n, 'q': q}
    for x, v in lets:
        if x != 'n': e[x] = eval(v, e)
    return all(eval(x, e) for x in parts)
def body(name): x = re.search(rf'def {re.escape(name)} [^\n]*Prop := (.*?)\n\n|def {re.escape(name)} [^\n]*Prop := ([^\n]*)', lean, re.S); return (x[1] or x[2]).split('\n/--')[0]
def python(x): x = re.sub(r'\|([^|]*)\|', r'abs(\1)', x); return ' and '.join(re.sub('≤', '<=', c.strip()) for c in x.replace('\n', ' ').split('∧'))
month, scale = python(body('Asked.month')), python(body('Asked.scale'))
def asked(m, s, b0, l2, l3, a, b_, far): return eval(month, {}, dict(m=m, s=s, b0=b0, l2=l2, l3=l3)) and eval(scale, {}, dict(a=a, b=b_, far=far))
n = yes = 0; near = lambda x: (x - 1, x, x + 1)
for m, l2 in itertools.product((2, 3, 4, 102, 201), (0, 1, 2, *near(10 ** 15), *near(10 ** 17))):
    for l3 in {0, *near((m - 2) * l2), *near(-(m - 2) * l2)}:
        for d in {0, *near(10 ** 16 // max(1, m - 1)), *near(-(10 ** 16 // max(1, m - 1)))}:
            for a, b_, far in ((1, 8, 1), (1, 9, 1), (0, 1, 1), (100, 1, 800), (100, 1, 801), (5, 0, 1), (5, 1, 0)):
                x, y = vox(m, 0, -d, l2, l3, a, b_, far), asked(m, 0, -d, l2, l3, a, b_, far); n += 1; yes += y
                if x and not y: sys.exit(f'Vox gives less than Lean asks: {(m, -d, l2, l3, a, b_, far)}')
                if y and not x: sys.exit(f'Vox gives more than Lean asks: {(m, -d, l2, l3, a, b_, far)}')
flat = ' '.join(plain.split()); told = {'height': 'Curve_spec.exponent n.m n.s n.together n.two n.three (Curve_spec.sine_for n.m n.two n.three)', 'beyond': 'Curve_spec.r_top n.m n.s n.together n.two n.three <= 0Z', 'edge': 'if 1Z <= k then edge_above s k else 0Z - edge_above s (1Z - k)'}
for x, w in told.items():
    if w not in flat: sys.exit(f'{x} is another text')
print(f'{n} points, {yes} meet the premises, the same in both; height, beyond and edge have the text that Asked.lean names')
