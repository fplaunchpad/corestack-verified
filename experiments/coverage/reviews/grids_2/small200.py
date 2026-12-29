#!/usr/bin/env python3
"""Small changes of the second statement alone: small200.py BASE COUNT SEED > out.  Every file that uses the changed one is compiled with its proofs, and
the first that fails is written down. Changes that have a wrong type are drawn again. [then] is what still fails when that file is taken as proved: here only words.ml."""
import sys, pathlib, re, random, json, shutil
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode = True
base = pathlib.Path(sys.argv[1]).resolve(); sys.path[:0] = [str(base / 'native/grids')]; import breaks as B
FILES = ['plain', 'plain_land', 'plain_years', 'plain_series', 'plain_small', 'plain_profile', 'plain_join', 'plain_grid', 'plain_said', 'text_laws', 'whole_laws']
WORDS = set(re.findall(r'\((\w+)_means @ total', B.TEXT['words']))
def spans(t):
    """The bodies of the definitions that words.ml speaks of, without comments and without what makes them end."""
    out = []
    for m in re.finditer(r'^let\[@def[^\]]*\] (?:rec )?(\w+)', t, re.M):
        if m[1] not in WORDS: continue
        end = min(x for x in (t.find('\nlet', m.end()), t.find('\n\n', m.end()), t.find('\n(*', m.end()), t.find('\n[@@', m.end()), t.find('\ntype', m.end()), len(t)) if x > 0); out.append((t.index('=', re.compile(r'\) : |\) =').search(t, m.end(), end).end() - 2 if re.compile(r'\) : |\) =').search(t, m.end(), end) else m.end()), end, m[1]))
    return out
OPS = [('operator', a, b) for a, b in ((' < ', ' <= '), (' <= ', ' < '), (' && ', ' || '), (' || ', ' && '), (' + ', ' - '), (' - ', ' + '), (' = ', ' <> '), (' <> ', ' = '), (' * ', ' + '), ('not ', ''), (' / ', ' mod '), ('true', 'false'), ('false', 'true'))]
def places(f):
    t = B.TEXT[f]
    for a, z, name in spans(t):
        s = t[a:z]
        for kind, x, y in OPS:
            for m in re.finditer(re.escape(x), s):
                if x == ' = ' and re.search(r'(let[^=]*|\{[^}]*|; *\w+|with \w+)$', s[:m.start()]) and not s[:m.start()].rstrip().endswith(')') and re.search(r'(let (rec )?[\w@ :.]*|[{;] *[\w.]+|with [\w.]+)$', s[:m.start()]): continue
                yield f, name, kind, a + m.start(), a + m.end(), y
        for m in re.finditer(r'(?<![\w.])(\d[\d_]*)(Z?)\b', s):
            v = int(m[1].replace('_', ''))
            for w in (v - 1, v + 1): yield f, name, 'number', a + m.start(), a + m.end(), (f'({w}{m[2]})' if w < 0 else f'{w}{m[2]}')
        for m in re.finditer(r'(?<![\w.~])([a-z]\w*) ([a-z]\w*)(?= [a-z(]|\)| \|| =| in| then| else)', s):
            if m[1] != m[2] and not {m[1], m[2]} & {'let', 'in', 'if', 'then', 'else', 'match', 'with', 'not', 'rec', 'mod', 'true', 'false', 'begin', 'end', 'function', 'fun', 'when'}: yield f, name, 'names swapped', a + m.start(), a + m.end(), f'{m[2]} {m[1]}'
        for m in re.finditer(r'(?<=[ (])([\w.]+ (?:<|<=|=|<>) [\w.]+) (&&|\|\|) ', s): yield f, name, 'condition left out', a + m.start(), a + m.end(), ''
        for m in re.finditer(r' (&&|\|\|) ([\w.]+ (?:<|<=|=|<>) [\w.]+)(?=[ )\n])', s): yield f, name, 'condition left out', a + m.start(), a + m.end(), ''
def one(job):
    n, (f, name, kind, a, z, new) = job; t = B.TEXT[f]; text = t[:a] + new + t[z:]; r = dict(n=n, file=f, word=name, kind=kind, at=t.count('\n', 0, a) + 1, old=t[max(0, a - 30):z + 30].replace('\n', ' '), change=[t[a:z], new], pos=a)
    dir = B.folder('small', str(n)); again = B.copied(dir, {f: text}); c = None
    for m in again:
        c = B.compiled(dir, [m])
        if c: break
    if c:
        r['stopped'] = c[0]; r['why'] = c[2][:100]; proof = any(w in c[2] for w in B.PROOF); r['typed'] = proof
        if proof and c[0] != 'words' and '--words' in sys.argv:
            d = B.compiled(dir, again[again.index(c[0]):], [m for m in again if m != 'words']); r['then'] = d and [d[0], d[2][:60]]
    else: r['stopped'] = None; r['typed'] = True
    shutil.rmtree(dir); return r
if __name__ == '__main__':
    want, seed = int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); every = [p for f in FILES for p in places(f)]
    by = {}
    for p in every: by.setdefault((p[0], p[2]), []).append(p)
    for l in by.values(): r.shuffle(l)
    order = [p for k in range(400) for key in sorted(by) for p in by[key][k:k + 1]]; print(json.dumps(dict(places=len(every))), flush=True); good = 0
    with ThreadPoolExecutor(int(sys.argv[4]) if len(sys.argv) > 4 and sys.argv[4].isdigit() else 2) as pool:
        i = 0
        while good < want and i < len(order):
            for x in pool.map(one, [(i + k, p) for k, p in enumerate(order[i:i + 20])]): print(json.dumps(x), flush=True); good += x['typed']
            i += 20
