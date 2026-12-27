"""Two texts are written twice, and have to stay the same: the rule in change_spec.ml and in
spec/Envspec/Change.lean, and the placing of pixels in window.ml and ../areas/run.ml.
Usage: copies.py. Prints what differs."""
import pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent; root = here.parents[1]
def bare(s): return re.sub(r'\s+', '', re.sub(r'\(\*.*?\*\)|/-.*?-/|--[^\n]*', '', s, flags=re.S))
def ocaml(s):
    """The definitions by name, without types."""
    parts = re.split(r'^let\[@def\] ', re.sub(r'\(\*.*?\*\)', '', s, flags=re.S), flags=re.M)[1:]; out = {}
    for p in parts:
        head, body = re.split(r'\) =\n', p, maxsplit=1)
        for a, b in ((r' : (bool|int) =', '='), (r'\bin\b', ''), (r'\blet\b', '')): body = re.sub(a, b, body)
        out[head.split()[0]] = re.findall(r'\((\w+) :', head + ')'), bare(body)
    return out
def lean(s):
    s = s[s.index('namespace Numbers'):s.index('end Numbers')]; out = {}
    for p in re.split(r'^def ', s, flags=re.M)[1:]:
        head, body = re.split(r':= *\n|: Int :=\n', p, maxsplit=1)
        for a, b in (('≤', '<='), ('≠', '<>'), (r' : Bool :=', '='), (':=', '='), (r'\blet\b', '')): body = re.sub(a, b, body)
        out[head.split()[0]] = re.findall(r'\w+', ' '.join(g.split(':')[0] for g in re.findall(r'\(([^)]*)\)', head))), bare(body)
    return out
a, b = ocaml((here/'change_spec.ml').read_text()), lean((root/'spec/Envspec/Change.lean').read_text()); bad = 0
for name in sorted(a.keys() | b.keys()):
    same = a.get(name) == b.get(name); bad += not same; print('same     ' if same else 'DIFFERENT', name, '' if same else (a.get(name), b.get(name)))
assert len(a) == 5
def placing(p):
    s = p.read_text(); return bare(s[s.index('let rad'):s.index('Input.areas height') + 60].split('(* Writes')[0])
same = placing(here/'window.ml') == placing(here.parent/'areas/run.ml'); bad += not same
print('same     ' if same else 'DIFFERENT', 'placing of pixels'); sys.exit(bad > 0)
