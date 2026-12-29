"""Compares each equation of words.ml with the text of the definition in its file, token by token, without the names of modules. Prints those that are not alike, and those without a definition."""
import re, pathlib
H = pathlib.Path('base/native/shapes'); nc = lambda t: re.sub(r'\(\*.*?\*\)', ' ', t, flags=re.S)
w = nc((H / 'words.ml').read_text()); F = {f.stem.capitalize(): nc(f.read_text()) for f in H.glob('*.ml')}
def tok(t): t = re.sub(r'\b[A-Z]\w*\.(?=[a-zA-Z(])', '', t); return re.findall(r'\w+|[^\w\s]', t)
n = bad = 0
for m in re.finditer(r'^let(?: rec)? \((\w+)_means @ total\)(.*?)(?=^let |\Z)', w, re.S | re.M):
    body = re.sub(r'\s+', ' ', m[2]); k = re.search(r': \{u_ : unit \| (.*)\}\s*=\s*(.*)$', body, re.S); 
    if not k: print('??', m[1]); continue
    lhs, _, rhs = k[1].partition('==='); q = re.match(r'\s*([A-Z]\w+)\.(\w+)', lhs)
    if not q: print('LHS', m[1], lhs[:80]); continue
    mod, fn = q[1], q[2]; t = F.get(mod)
    d = t and re.search(r'^let\[@def[^\]]*\] (?:rec )?(?:\()?' + re.escape(fn) + r'\b(.*?)(?=^let|^type|^\[@@decreases|^and|^open|^module|\Z)', t, re.S | re.M)
    if not d: print('NODEF', mod, fn); continue
    n += 1; s = d[1]; s = s[s.index('=', 0):] ; 
    # the body begins behind the first = that is outside brackets
    depth = 0
    for i, c in enumerate(d[1]):
        if c in '({': depth += 1
        elif c in ')}': depth -= 1
        elif c == '=' and depth == 0: s = d[1][i + 1:]; break
    a, b = tok(s), tok(rhs)
    if a and a[0] == 'ghost_': a = a[1:]
    strip = lambda l: [x for x in l if x not in '()']
    if strip(a) != strip(b): bad += 1; i = next((i for i, (x, y) in enumerate(zip(strip(a), strip(b))) if x != y), -1); print('UNLIKE', mod, fn, '|', ' '.join(strip(a)[max(0, i - 6):i + 14]), '|', ' '.join(strip(b)[max(0, i - 6):i + 14]))
print(n, 'equations compared,', bad, 'unlike')
