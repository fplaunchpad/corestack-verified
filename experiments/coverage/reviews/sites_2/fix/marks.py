#!/usr/bin/env python3
"""Ends with 1 unless every function of the given files is total and none of them does anything when the program starts: marks.py FILE.ml ... [-- SHARED.ml ...]

A function that is not total can raise or run for ever, and then its statement says nothing. Vox refuses such a one inside a proof, but not a last
theorem that nothing uses. The compiler says which functions are total when it prints the types of a file. It says it of every constant too, also
of one that raises while it is made, and it says nothing of a step without a name. So the syntax tree of the compiler is searched as well: in the
first files, at the top and in modules at any depth, a `let` may only give a name to a function or to a number that is written out, as in
`let n : {v : int | v = 5} = 5`, and there is nothing else that runs.
The shared files after -- have constants, and only their functions are looked at. One of these is not total and is named in MAKES: it makes an
array, and the library function in it stops the program when there is no memory.
No file, shared or not, may hold a module with the name of a file or of a module of OCaml that is used here: where the file is opened it would
stand for the other. build.sh runs this in its folder, on the files that it has compiled."""
import pathlib, re, subprocess, sys, tempfile
VOXC = pathlib.Path(__file__).resolve().parents[1] / 'areas/voxc'
FILES = {pathlib.Path(a).stem.capitalize() for a in sys.argv[1:]} | {'Run', 'Vox_sequence', 'Vox_int_sequence', 'Vox_iarray', 'Vox_string_view', 'Borrow_iarray', 'Stdlib', 'Bigint', 'Iarray', 'List', 'String', 'Array', 'Char', 'Buffer', 'Sys', 'In_channel', 'Printexc', 'Option', 'Int'}
MAKES = {('fill', 'blank')}
NUMBER = re.compile(rb'let \w+ : \{v : int \| v = (-?[\d_]+)\} = \1')
bad = seen = 0
def wrong(*said):
    global bad
    bad += 1; print('not total:', *said)

PLACE = r'\(\S*\[\d+,(\d+)\+(\d+)\]\.\.\[\d+,(\d+)\+(\d+)\]\)'
class Node:
    """A part of the program: its kind in the tree, what kind of it in the next line, and from where to where it stands in the file."""
    def __init__(self, n, m, next_): a, b, c, d = map(int, m.groups()[1:]); self.n, self.sort, self.kind, self.start, self.end = n, m[1], next_, a + b, c + d
    def holds(self, o): return self is not o and self.start <= o.start and o.end <= self.end and (self.end - self.start, o.n) > (o.end - o.start, self.n)
class Tree:
    """The syntax tree of the compiler. It moves deep lines to the left, so what holds what is read from the places in the file."""
    def __init__(self, file):
        self.bytes = pathlib.Path(file).read_bytes(); r = subprocess.run([VOXC, '-stop-after', 'parsing', '-dparsetree', file], capture_output=True, text=True); self.lines = [l.strip() for l in (r.stdout + r.stderr).split('\n')]
        self.nodes = [Node(n, m, self.lines[n + 1]) for n, l in enumerate(self.lines) if (m := re.match('(structure_item|expression|pattern|module_expr) ' + PLACE, l))]
        self.items = [n for n in self.nodes if n.sort == 'structure_item']; self.good = r.returncode == 0 and bool(self.items)
        self.good &= len(self.items) == sum(l.startswith('structure_item') for l in self.lines) == sum(l.startswith('Pstr_') for l in self.lines)
        self.parts = {i: [] for i in self.items}; self.owner = {}  # the parts that belong to no smaller item, and the item around an item
        for n in self.nodes:
            around = [i for i in self.items if i.holds(n)]; o = min(around, key=lambda i: (i.end - i.start, -i.n), default=None)
            if n.sort == 'structure_item': self.owner[n] = o
            elif o: self.parts[o].append(n)
    def runs(self, i):
        """The item stands at the top or in modules only, and not in an expression or in an attribute."""
        o = self.owner[i]; return o is None or o.kind.startswith('Pstr_module') and self.runs(o)
    def outer(self, i, *sorts):
        """The parts of these sorts that no other of them holds."""
        l = [p for p in self.parts[i] if p.sort in sorts]; return [p for p in l if not any(q.holds(p) for q in l)]
    def modules(self):
        """The names that are given to modules: a line of its own, or behind the word for one inside an expression."""
        return [m[1] for l in self.lines if (m := re.match(r'(?:Pexp_letmodule )?"([A-Z]\w*)" ' + PLACE, l))]
    def steps(self):
        """What runs at the start: each item but types, modules, and names of functions."""
        for i in filter(self.runs, self.items):
            kind = i.kind.split()[0]; at = self.lines[i.n]
            if kind == 'Pstr_value':
                if NUMBER.fullmatch(self.bytes[i.start:i.end]): continue
                outer = self.outer(i, 'pattern', 'expression'); names = [p for p in outer if p.sort == 'pattern']; bodies = [p for p in outer if p.sort == 'expression']
                for p in names:
                    while p.kind == 'Ppat_constraint': p = next(q for q in self.parts[i] if q.n > p.n and q.sort == 'pattern')
                    if not p.kind.startswith('Ppat_var'): yield 'a let without a name: ' + at
                if len(names) != len(bodies) or any(e.kind != 'Pexp_function' for e in bodies): yield 'a constant: ' + ' '.join(p.kind for p in names)
            elif kind in ('Pstr_module', 'Pstr_open'):
                if any(not m.kind.startswith(('Pmod_structure', 'Pmod_ident')) for m in self.outer(i, 'module_expr', 'expression')): yield 'a module that is made: ' + at
            elif kind not in ('Pstr_type', 'Pstr_attribute'): yield f'{kind}: {at}'
        # A text of several lines could look like other parts.
        if any(l.startswith('PConst_string') for l in self.lines): yield 'a string'

NAMES = r'^(?:val|external) (\( ?\S+ ?\)|\S+) :'
def names_in(text): return {re.sub(r'[() ]', '', n) for n in re.findall(NAMES, text, re.M)}
def of_library():
    """The names that OCaml opens by itself."""
    with tempfile.TemporaryDirectory() as d:
        (pathlib.Path(d)/'lib0.ml').write_text('include Stdlib\n'); r = subprocess.run([VOXC, '-i', 'lib0.ml'], cwd=d, capture_output=True, text=True); return names_in(r.stdout)
# What a file *_plain.ml opens may hide nothing: build.sh compiles these files a second time with a few lines of number_spec.ml and pixel_spec.ml,
# and a name that hides another in the rest of the two would mean one thing there and another thing here.
library = of_library(); types = {}
if not {'+', '*', '<=', 'not', '&&'} <= library: wrong('the names of the library of OCaml cannot be read')
own = True
for file in sys.argv[1:]:
    if file == '--': own = False; continue
    m = pathlib.Path(file).stem; r = subprocess.run([VOXC, '-i', file], capture_output=True, text=True)
    if r.returncode: wrong(m, 'has no types:', r.stderr[:300]); continue
    types[m] = names_in(r.stdout)
    parts = re.split(r'\bval (\( ?\S+ ?\)|\S+) :', r.stdout)[1:]; values = [(n, re.split(r'^ *(?:type|module|exception)\b|\bend\b', t, flags=re.M)[0]) for n, t in zip(parts[::2], parts[1::2])]
    seen += len(values)
    for name, type_ in values:
        if not re.search(r'@@\s*total\s*$', type_) and (own or (m, name) not in MAKES): wrong(m, name)
    t = Tree(file)
    if not t.good: wrong(m, 'has no syntax tree that can be read'); continue
    for n in t.modules():
        if n in FILES: wrong(m, 'has a module with the name of another file:', n)
    if not own: continue
    for l in t.steps(): wrong(m, 'does something at the start,', l[:120])
for file in sys.argv[1:]:
    if not file.endswith('_plain.ml') and file != 'plain.ml': continue
    before = {'the library of OCaml': library}
    for n in re.findall(r'\bopen!?\s+(\w+)', pathlib.Path(file).read_text()):
        for other, names in before.items():
            if both := types.get(n.lower(), set()) & names: wrong(file, f'opens {n}, which hides', *sorted(both), 'of', other)
        before[n] = types.get(n.lower(), set())
print(f'{seen} values of {len(set(sys.argv[1:]) - {"--"})} files, {bad} not total'); sys.exit(bad > 0)
