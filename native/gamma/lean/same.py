"""gamma_spec.ml and Answer.lean say the same, as text: from `odd_ok` to `bounded` they have the same comparisons, sums and calls in the
same order, once names and signs are written alike; and the unit is the same. The years before (`count` to `doubled`) are
written differently in the two languages. For those, and for how `&&` and `||` are nested, join.py runs both.
usage: same.py [SPEC [LEAN]]"""
import pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent
spec = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else here.parent / 'gamma_spec.ml').read_text()
lean = pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else here / 'Answer.lean').read_text()
def change(text, *rules):
    for a, b in rules: text = re.sub(a, b, text)
    return text
def pieces(text):
    """What stands between the words and signs that hold the text together, without brackets around the whole."""
    out = []
    for p in re.split(r'&&|\|\||:=|=>|->|;|\n|\||\b(?:let|in|if|then|else|match|with)\b', text):
        p = ' '.join(p.split())
        while p.count('(') > p.count(')') and (p.startswith('(') or p.endswith('(')): p = (p[1:] if p.startswith('(') else p[:-1]).strip()
        while p.count(')') > p.count('(') and p.endswith(')'): p = p[:-1].strip()
        if re.search(r'\w', p): out.append(p)
    return out
SPANS = r'\b(c\.ratio|c\.square|c\.log|c\.shape|c\.rate|q|a|l|y)\.'
vox = change(spec[spec.index('  let[@def] rec odd_ok'):], (r'\(\*[\s\S]*?\*\)', ''), (r'type answer.*', ''), (r'\[@@decreases.*', ''), (r'\bend\b', ''),
    (r'let\[@def\] (rec )?(\w+)[^\n]*=\n', r'\n@ \2\n'), (r'let (\w+) : Bigint\.t =', r'let \1 =\n'), (r'\b(\d[\d_]*)Z\b|\b\d[\d_]*\b', lambda m: m[0].rstrip('Z').replace('_', '')),
    (r'one \(\)', 'D'), (r'<=', '≤'), (SPANS + 'low', r'\1.1'), (SPANS + 'high', r'\1.2'), (r'\bleast ([\w.]+)', r'\1.low'), (r'\bmost ([\w.]+)', r'\1.high'),
    (r"m'", 'm'), (r'r\.g_', ''), (r'r\.proof', 'c'), (r'\(Iarray\.length p\)', 'n'), (r'\((?:Bigint\.)?of_int (\w+)\)|(?:Bigint\.)?of_int ', lambda m: m[1] or ''),
    (r'Whole\.', ''), (r'(\w)_(\w)', lambda m: m[1] + m[2].upper()), (r'\bStop \(a, b\)|Stop \(l, h\)|Step \(\w, \w, next\)', ''), (r'\bmatch c with', ''), (r'(\w+) =\n', '\n'))
start, stop = lean.index('def oddOk'), lean.index('/-! ## The logarithm -/')
ln = change(lean[start:stop], (r'/--[\s\S]*?-/', ''), (r'(?:^|\n)def (\w+)[^\n]*?\) : (?:Bool|ℤ|Chain → Bool)( :=)?', r'\n@ \1\n'),
    (r'10 \^ (\d+)', lambda m: str(10 ** int(m[1]))), (r'\.toNat', ''), (r'\| \.(stop|step) \w+ \w+( next)? =>', '\n'), (r'let (\w+) :=', 'let\n'))
a, b = pieces(vox), pieces(ln)
for x, y in zip(a, b):
    if x != y: sys.exit(f'gamma_spec.ml has   {x}\nAnswer.lean has     {y}')
if len(a) != len(b): sys.exit(f'{len(a)} pieces in gamma_spec.ml, {len(b)} in Answer.lean: {(a + b)[min(len(a), len(b))]}')
if len(a) < 70: sys.exit(f'only {len(a)} pieces were found')
unit = [re.search(r'let\[@def\] one \(\) = ([\d_]+)Z\n', spec)[1].replace('_', ''), str(10 ** int(re.search(r'def D : ℤ := 10 \^ (\d+)\n', lean)[1]))]
if unit[0] != unit[1]: sys.exit(f'the unit: {unit}')
if '-v' in sys.argv: print('\n'.join(a))
