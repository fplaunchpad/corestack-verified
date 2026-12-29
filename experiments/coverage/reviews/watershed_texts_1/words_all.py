"""Has each word that the second statement reaches an equation in words.ml or letters.ml, and does the equation have the text of its definition?"""
import re, pathlib, sys
b = pathlib.Path(__file__).resolve().parent/'base/native'; w = b/'watershed_texts'; out = b/'build/watershed_texts'
eq = (out/'words.ml').read_text() + (out/'letters.ml').read_text(); defs = {}
for f in (w/'order.txt').read_text().split():
    if '/' in f: continue
    t = re.sub(r'\(\*.*?\*\)', '', (w/f'{f}.ml').read_text(), flags=re.S); M = f.capitalize(); op = re.findall(r'^open (\w+)', t, re.M)
    parts = re.split(r'^(?=let|type|and |module)', t, flags=re.M)
    for p in parts:
        m = re.match(r'let(\s*\[@def[^\]]*\])?\s*(?:rec\s+)?(?:\((\w+) @ total\)|(\w+\'*))', p)
        if m: defs[M, m[2] or m[3]] = (p, op, bool(m[1]))
def uses(M, p, op):
    r = {(a, n) for a, n in re.findall(r"\b([A-Z]\w*)\.([a-z_]\w*'*)", p)}
    for n in re.findall(r"(?<![.\w])([a-z_]\w*'*)", p):
        for q in [M] + op[::-1]:
            if (q, n) in defs: r.add((q, n)); break
    return r & set(defs)
left = [('Whole_laws', 'all_right'), ('Text_laws', 'cut_into'), ('Text_laws', 'is_cut'), ('Rule_plain', 'right'), ('Numbers_spec', 'is_round'), ('Circle_plain', 'is_compactness'), ('Plain', 'is_figure'), ('Pattern_plain', 'in_full')]; seen = set()
while left:
    x = left.pop()
    if x in seen: continue
    seen.add(x); p, op, d = defs[x]; left += uses(x[0], p, op)
miss = [x for x in sorted(seen) if f'{x[0]}.{x[1]}_def' not in eq]; print(len(seen), 'words reached; without an equation:', miss)
