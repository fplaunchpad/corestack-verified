#!/usr/bin/env python3
"""Ends with 1 unless every function of the given files is total and none of them does anything when the program starts:
marks.py FILE.ml ... [-- SHARED.ml ... [-- WORDS.ml ... -- FILE.ml ...]]

A function that is not total can raise or run for ever, and then its statement says nothing. Vox refuses such a one inside a proof, but not a last
theorem that nothing uses. The compiler says which functions are total when it prints the types of a file. It says it of every constant too, also
of one that raises while it is made, and it says nothing of a step without a name. So the syntax tree of the compiler is searched as well: in the
first files, at the top and in modules at any depth, a `let` may only give a name to a function, and there is nothing else that runs.
The shared files after -- have constants, and only their functions are looked at.
No file, shared or not, may hold a module with the name of a file or of a module of OCaml that is used here: where the file is opened it would
stand for the other. In the first files no name of a function is given twice at the top, none is one that Vox makes for a definition, and no name of a
function or a type hides one of a file that is opened, or one of Bigint.
Each name of a value at the top of the last files, as the syntax tree has it and however it is written, has to have an equation in the files WORDS in front of
them: `M.name a b === ...` as all that a law says, for names a, b that are parameters of the law without a condition and differ, and with something else on the other side.
build.sh runs this in its folder, on the files that it has compiled."""
import pathlib, re, subprocess, sys
VOXC = pathlib.Path(__file__).resolve().parents[1] / 'areas/voxc'
GROUPS = [[]]
for a in sys.argv[1:]: GROUPS.append([]) if a == '--' else GROUPS[-1].append(a)
OWN, SHARED, WORDS, DEFINED = GROUPS + [[]] * (4 - len(GROUPS))
FILES = {pathlib.Path(a).stem.capitalize() for a in OWN + SHARED} | {'Run', 'Vox_sequence', 'Vox_int_sequence', 'Vox_iarray', 'Vox_string_view', 'Borrow_iarray', 'Stdlib', 'Bigint', 'Iarray', 'List', 'String', 'Array', 'Char', 'Buffer', 'Sys', 'In_channel', 'Printexc', 'Option', 'Int'}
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
        r = subprocess.run([VOXC, '-stop-after', 'parsing', '-dparsetree', file], capture_output=True, text=True); self.lines = [l.strip() for l in (r.stdout + r.stderr).split('\n')]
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

def names(text):
    return set(re.findall(r'\b(?:val|external) (\( \S+ \)|\S+) :', text)) | {'type ' + n for n in re.findall(r"^\s*(?:type|and) (?:\(.*?\) |'\w+ )?(\w+)", text, re.M)}
def of_library(n):
    """The names of a module of the compiler, as the compiler prints them."""
    f = pathlib.Path('names_of_a_module.ml'); f.write_text(f'module M = struct include {n} end\n'); r = subprocess.run([VOXC, '-i', f], capture_output=True, text=True); f.unlink()
    if r.returncode: wrong(n, 'has no names')
    return names(r.stdout)
NAMES = {'Bigint': of_library('Bigint')}
def given_in(tree):
    """The names of the values at the top."""
    return [re.match(r'Ppat_var "(.*)"', p.kind)[1] for i in tree.items if tree.runs(i) and i.kind.startswith('Pstr_value') for p in tree.parts[i] if p.sort == 'pattern' and p.kind.startswith('Ppat_var') and not any(q.sort == 'expression' and q.holds(p) for q in tree.parts[i])]
def hidden(m, text, tree):
    given = given_in(tree)
    for n in sorted({n for n in given if given.count(n) > 1 or n.endswith('_def')}): yield f'gives a name twice: {n}'
    seen = {}; source = pathlib.Path(m + '.ml').read_text()
    for o in re.findall(r'^open (\w+)$', source, re.M) + [m.capitalize()]:
        if o not in NAMES: yield f'opens {o}, whose names are not known'
        for n in sorted(NAMES.get(o, set())):
            if n in seen: yield f'{n} of {o} hides that of {seen[n]}'
            seen[n] = o

TREES = {}
for file in OWN + SHARED:
    m = pathlib.Path(file).stem; r = subprocess.run([VOXC, '-i', file], capture_output=True, text=True)
    if r.returncode: wrong(m, 'has no types:', r.stderr[:300]); continue
    NAMES[m.capitalize()] = names(r.stdout)
    parts = re.split(r'\bval (\S+) :', r.stdout)[1:]; values = [(n, re.split(r'^ *(?:type|module|exception)\b|\bend\b', t, flags=re.M)[0]) for n, t in zip(parts[::2], parts[1::2])]
    seen += len(values)
    for name, type_ in values:
        if not re.search(r'@@\s*total\s*$', type_): wrong(m, name)
    t = TREES[m] = Tree(file)
    if not t.good: wrong(m, 'has no syntax tree that can be read'); continue
    for n in t.modules():
        if n in FILES: wrong(m, 'has a module with the name of another file:', n)
    if file not in OWN: continue
    for l in hidden(m, r.stdout, t): wrong(m, l)
    for l in t.steps(): wrong(m, 'does something at the start,', l[:120])
def plain(text):
    """The text without its comments, which can stand in each other."""
    while (t := re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)', ' ', text, flags=re.S)) != text: text = t
    return text
LAW = re.compile(r"^let \(\w+ @ total\)((?: \(\w+ : [^()]*(?:\([^()]*\)[^()]*)*\))*) :\s*\{\w+ : unit \| (\w+\.\S+)((?: \w+)*) ===\s*(.*?)\} =", re.M | re.S)
held = set()
for file in WORDS:
    for given, name, args, what in LAW.findall(plain(pathlib.Path(file).read_text())):
        args = args.split()
        if '{' not in given and len(set(args)) == len(args) and set(args) <= set(re.findall(r'\((\w+) :', given)) and ' '.join([name, *args]) != what.strip(' ()'): held.add(name)
counted = 0
for file in DEFINED:
    m = pathlib.Path(file).stem; l = given_in(TREES[m]) if m in TREES and TREES[m].good else []; counted += len(l)
    if not l: wrong(m, 'has no words')
    for n in l:
        if f'{m.capitalize()}.{n}' not in held: wrong(f'no equation for {n} of {m}')
if DEFINED: print(f'{counted} words of {len(DEFINED)} files, each with its equation' if not bad else 'see above')
print(f'{seen} values of {len(set(OWN + SHARED))} files, {bad} not total'); sys.exit(bad > 0)
