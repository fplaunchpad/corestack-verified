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
stand for the other. In the files on which the second statement stands, SECOND, each name has one meaning: none is given twice, and none hides one of
OCaml or of a file that is opened before. Else a later line could turn a word of the second statement into another one. Only Bigint may hide the signs
of OCaml. build.sh runs this in its folder, on the files that it has compiled."""
import pathlib, re, subprocess, sys, tempfile
VOXC = pathlib.Path(__file__).resolve().parents[1] / 'areas/voxc'
FILES = {pathlib.Path(a).stem.capitalize() for a in sys.argv[1:]} | {'Run', 'Vox_sequence', 'Vox_int_sequence', 'Vox_iarray', 'Vox_string_view', 'Borrow_iarray', 'Stdlib', 'Bigint', 'Iarray', 'List', 'String', 'Array', 'Char', 'Buffer', 'Sys', 'In_channel', 'Printexc', 'Option', 'Int'}
SECOND = {'bytes_spec', 'form_spec', 'shape_spec', 'number_spec', 'area_spec', 'sphere_spec', 'names_plain', 'shapes_plain', 'tehsil_plain', 'site_plain', 'within_plain', 'middle_plain', 'nearest_plain', 'group_plain', 'refusal_plain', 'whole_plain'}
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
        self.nodes = [Node(n, m, self.lines[n + 1]) for n, l in enumerate(self.lines) if (m := re.match('(structure_item|expression|pattern|module_expr|core_type) ' + PLACE, l))]
        self.items = [n for n in self.nodes if n.sort == 'structure_item']; self.good = r.returncode == 0 and bool(self.items)
        self.good &= len(self.items) == sum(l.startswith('structure_item') for l in self.lines) == sum(l.startswith('Pstr_') for l in self.lines)
        self.parts = {i: [] for i in self.items}; self.owner = {}  # the parts that belong to no smaller item, and the item around an item
        for n in self.nodes:
            around = [i for i in self.items if i.holds(n)]; o = min(around, key=lambda i: (i.end - i.start, -i.n), default=None)
            if n.sort == 'structure_item': self.owner[n] = o
            elif o: self.parts[o].append(n)
    def given(self):
        """The names that a `let` gives at the top or in modules, each as often as it is given."""
        for i in filter(self.runs, self.items):
            if i.kind.startswith('Pstr_value'):
                for p in self.outer(i, 'pattern', 'expression', 'core_type'):
                    if p.sort != 'pattern': continue
                    while p.kind == 'Ppat_constraint': p = next(q for q in self.parts[i] if q.n > p.n and q.sort == 'pattern')
                    if m := re.match(r'Ppat_var "(\S+)" ', p.kind): yield 'value ' + m[1]
    def opened(self):
        """The modules that are opened at the top, and whether one is opened elsewhere, where it could hide a name for a part of an expression."""
        top = [i for i in self.items if i.kind.startswith('Pstr_open')]
        return [re.match(r'Pmod_ident "(\S+)"', self.lines[e.n + 1])[1] for i in top for e in self.parts[i] if e.sort == 'module_expr'], any(l.startswith(('Pexp_open', 'Ppat_open')) for l in self.lines)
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
        """What runs at the start: each item but types, modules, and names of functions. A formula in the type of a name does not run."""
        for i in filter(self.runs, self.items):
            kind = i.kind.split()[0]; at = self.lines[i.n]
            if kind == 'Pstr_value':
                if NUMBER.fullmatch(self.bytes[i.start:i.end]): continue
                outer = self.outer(i, 'pattern', 'expression', 'core_type'); names = [p for p in outer if p.sort == 'pattern']; bodies = [p for p in outer if p.sort == 'expression']
                for p in names:
                    while p.kind == 'Ppat_constraint': p = next(q for q in self.parts[i] if q.n > p.n and q.sort == 'pattern')
                    if not p.kind.startswith('Ppat_var'): yield 'a let without a name: ' + at
                if len(names) != len(bodies) or any(e.kind != 'Pexp_function' for e in bodies): yield 'a constant: ' + ' '.join(p.kind for p in names)
            elif kind == 'Pstr_open' and any(not m.kind.startswith('Pmod_ident') for m in self.outer(i, 'module_expr', 'expression')): yield 'a module that is opened where it is made: ' + at
            elif kind in ('Pstr_module', 'Pstr_open'):
                if any(not m.kind.startswith(('Pmod_structure', 'Pmod_ident')) for m in self.outer(i, 'module_expr', 'expression')): yield 'a module that is made: ' + at
            elif kind not in ('Pstr_type', 'Pstr_attribute'): yield f'{kind}: {at}'
        # A text of several lines could look like other parts.
        if any(l.startswith('PConst_string') for l in self.lines): yield 'a string'

def names_of(types):
    """The names of a file by its types, as `voxc -i` prints them, each behind its kind, as a type does not hide a value. Fields are left out: their type says which is meant. A name that comes twice is twice in the list."""
    out = []
    for item in re.split(r'^(?=(?:val|external|type|and|module|exception)\b)', types, flags=re.M):
        if m := re.match(r'(?:val|external) (?:\( ?(\S+) ?\)|(\S+)) :', item): out.append('value ' + (m[1] or m[2]))
        elif m := re.match(r'(?:type|and)\s[^=]*?(\w+)(?: : [^=]*)?(?: =|\s*$|\s@@)', item): out += ['type ' + m[1], *('form ' + f for f in re.findall(r'(?<![.\w])[A-Z]\w*(?![.\w])', item))]
        elif m := re.match(r'(?:module|exception) (?:type )?(\w+)', item): out.append('module ' + m[1])
        elif item.strip(): wrong('a line of the types that cannot be read:', item[:80])
    return out
def library(name):
    """The values of a module of OCaml."""
    with tempfile.TemporaryDirectory() as d:
        (pathlib.Path(d)/'it.ml').write_text(f'include {name}\n'); r = subprocess.run([VOXC, '-i', 'it.ml'], cwd=d, capture_output=True, text=True)
    found = {'value ' + n for n in re.findall(r'^\s*(?:val|external) (?:\( ?)?([^\s:)]+)', r.stdout, re.M)}
    if r.returncode or not {'value +', 'value <=', 'value ='} <= found: wrong('the names of', name, 'cannot be read')
    return found
def one_meaning(m, t):
    """Says what is wrong with the names of a file of the second statement."""
    before = {'OCaml': LIBRARY}; opened, inside = t.opened(); mine = sorted([*t.given(), *(n for n in names[m] if n not in set(t.given()))])
    if inside: wrong(m, 'opens a module inside an expression')
    for a, b in zip(mine, mine[1:]):
        if a == b: wrong(m, 'gives a name twice:', a)
    for o in opened:
        there = BIGINT if o == 'Bigint' else set(names.get(o.lower(), ()))
        if not there: wrong(m, 'opens', o, 'whose names are not known')
        for other, l in before.items():
            if both := there & l if (o, other) != ('Bigint', 'OCaml') else set(): wrong(m, 'opens', o, 'which hides', *sorted(both), 'of', other)
        before[o] = there
    for other, l in before.items():
        if both := set(mine) & l: wrong(m, 'hides', *sorted(both), 'of', other)
# Three files name a unit or an empty sum of their own like one of Bigint.
LIBRARY, BIGINT = library('Stdlib'), library('Bigint') - {'value one', 'value zero'}; names, trees = {}, {}  # of each file
own = True
for file in sys.argv[1:]:
    if file == '--': own = False; continue
    m = pathlib.Path(file).stem; r = subprocess.run([VOXC, '-i', file], capture_output=True, text=True)
    if r.returncode: wrong(m, 'has no types:', r.stderr[:300]); continue
    parts = re.split(r'\bval (\( ?\S+ ?\)|\S+) :', r.stdout)[1:]; values = [(n, re.split(r'^ *(?:type|module|exception)\b|\bend\b', t, flags=re.M)[0]) for n, t in zip(parts[::2], parts[1::2])]
    seen += len(values)
    for name, type_ in values:
        if not re.search(r'@@\s*total\s*$', type_) and (own or (m, name) not in MAKES): wrong(m, name)
    t = Tree(file)
    if not t.good: wrong(m, 'has no syntax tree that can be read'); continue
    names[m] = names_of(r.stdout); trees[m] = t
    for n in t.modules():
        if n in FILES: wrong(m, 'has a module with the name of another file:', n)
    if not own: continue
    for l in t.steps(): wrong(m, 'does something at the start,', l[:120])
for m in sorted(SECOND): one_meaning(m, trees[m]) if m in trees else wrong(m, 'is not among the files')
print(f'{seen} values of {len(set(sys.argv[1:]) - {"--"})} files, {bad} not total'); sys.exit(bad > 0)
