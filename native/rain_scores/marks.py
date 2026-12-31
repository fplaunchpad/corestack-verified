#!/usr/bin/env python3
"""Ends with 1 unless every function of the given files is total and none of them does anything when the program starts:
marks.py FILE.ml ... [-- SHARED.ml ... [-- WORDS.ml ... -- DEFINED.ml ... -- MIXED.ml ... [-- FILE.NAME ...]]]

A function that is not total can raise or run for ever, and then its statement says nothing. Vox refuses such a one inside a proof, but not a last
theorem that nothing uses. The compiler says which functions are total when it prints the types of a file. It says it of every constant too, also
of one that raises while it is made, and it says nothing of a step without a name. So the syntax tree of the compiler is searched as well: in the
first files, at the top and in modules at any depth, a `let` may only give a name to a function, and there is nothing else that runs.
The shared files after -- have constants, and only their functions are looked at.
No file, shared or not, may hold a module with the name of a file or of a module of OCaml that is used here: where the file is opened it would
stand for the other. In the first files no name of a function is given twice at the top, none is one that Vox makes for a definition, and no name of a
function or a type hides one of a file that is opened, or one of Bigint.
No type of the first files has a condition, or a part or another name of a type with one, in whatever file that is: a law about all values of such a type would be
about some only. The one exception is a law of Lean, see of_lean.
Another name for such a law, or a type with one as a part, is none.
No first file gives a meaning to a sign, such as ( && ), at the top or inside: the compiler can print a law with it as it prints one with the sign of the library.
No type of the first files has the name of one of the compiler or of its library, STANDARD, and no file that build.sh writes gives a module, also not as another name
of one. What a type means where a statement names it is not looked at here: said.py compares the types that the statements reach with a text that is kept.
Each name of a value at the top of the files DEFINED, as the syntax tree has it and however it is written, has to have an equation in the files WORDS:
`M.name a b === (...)` as all that a law says, with the parameters and types of the definition, and in the bracket the text of the definition. A name with a
module in front has to be the one that the definition means there, so a word is not explained by itself or by one of the same name in another file. In the
files MIXED, where laws stand too, this holds for each name with [@def]. The files DEFINED are among the first. An equation for any other word is an error, as its
definition is not compared, and so is one that says that a word is itself. The files WORDS have nothing but equations, and an equation names no word that has
none, but for the last ones, FILE.NAME, which build.sh holds by other laws.
build.sh runs this in its folder, on the files that it has compiled."""
import pathlib, re, subprocess, sys
VOXC = pathlib.Path(__file__).resolve().parents[1] / 'areas/voxc'
GROUPS = [[]]
for a in sys.argv[1:]: GROUPS.append([]) if a == '--' else GROUPS[-1].append(a)
OWN, SHARED, WORDS, DEFINED, MIXED, HELD = GROUPS + [[]] * (6 - len(GROUPS))
LIBRARY = ('Bigint', 'Iarray', 'Vox_iarray', 'Maps_spec')  # where an equation may end up: these are no words of this folder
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
    return set(re.findall(r'\b(?:val|external) (\( \S+ \)|\S+) :', text)) | {'type ' + n for n in re.findall(r"^\s*(?:type|and) (?:\(.*?\) |'\w+ )?([\w']+)", text, re.M)}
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

# A law of Lean that stands as an argument: a record of one total function that gives nothing but the condition, and this is a word of proved_spec.ml with all its arguments. Lean says that
# each of these words is always true (Asked.vox_right), so such a type has a value.
def of_lean(text):
    m = re.fullmatch(r'type \w+ = \{ \w+ : ((?:\(\w+ : (?:t|t list)\) -> )+)\{u : unit \| Proved_spec\.\w+((?: \w+)+)\} @@ total \}', text.strip()); return m is not None and set(re.findall(r'\((\w+) :', m[1])) == set(m[2].split())
CONDITION = re.compile(r"\{\s*[\w']+\s*:[^;{}]*\|")  # {v : t | ...}, and no record
STANDARD = set('list option unit bool int string array char iarray t bytes float ref result exn seq either lazy_t int32 int64 nativeint format format4 format6 in_channel out_channel'.split())
BUILT = {'contract', 'words', 'letters', 'premises'}  # what build.sh writes: the statements that are read
LIMITED = set()  # the laws of Lean among the types with a condition
def plain(text):
    """The text without its comments, which can stand in each other."""
    while (t := re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)', ' ', text, flags=re.S)) != text: text = t
    return text
TREES, TYPES = {}, {}
for file in OWN + SHARED:
    m = pathlib.Path(file).stem; r = subprocess.run([VOXC, '-i', file], capture_output=True, text=True)
    if r.returncode: wrong(m, 'has no types:', r.stderr[:300]); continue
    NAMES[m.capitalize()] = names(r.stdout)
    TYPES |= {(m, h[1]): x for x in re.split(r'^ *(?=(?:val|type|and|external|module|exception|end)\b)', r.stdout, flags=re.M) if (h := re.match(r"(?:type|and) (?:\([^()]*\) |[+-]?'\w+ )?([\w']+)", x))}
    parts = re.split(r'\bval (\S+) :', r.stdout)[1:]; values = [(n, re.split(r'^ *(?:type|module|exception)\b|\bend\b', t, flags=re.M)[0]) for n, t in zip(parts[::2], parts[1::2])]
    seen += len(values)
    for name, type_ in values:
        if not re.search(r'@@\s*total\s*$', type_): wrong(m, name)
    t = TREES[m] = Tree(file)
    if not t.good: wrong(m, 'has no syntax tree that can be read'); continue
    for n in t.modules():
        if n in FILES: wrong(m, 'has a module with the name of another file:', n)
    if file not in OWN: continue
    source = pathlib.Path(file).read_bytes()
    for i in t.items:
        if i.kind.startswith('Pstr_type') and of_lean(text := source[i.start:i.end].decode()): LIMITED.add((m, text.split()[1]))
    for n in sorted({x[5:] for x in NAMES[m.capitalize()] if x.startswith('type ')} & STANDARD): wrong(m, 'gives another meaning to the type', n)
    if m in BUILT and (l := t.modules()): wrong(m, 'gives a module:', l[0])
    for n in sorted({h[1] for l in t.lines if (h := re.match(r'Ppat_(?:var|alias) "(.*)"', l)) and not re.fullmatch(r"[\w']+", h[1])}): wrong(m, 'gives a meaning to the sign', n)
    for l in hidden(m, r.stdout, t): wrong(m, l)
    for l in t.steps(): wrong(m, 'does something at the start,', l[:120])
# The types with a condition, as the compiler prints them, each name with its file: first those that have one in their text, and then, as long as there are more, those that name one of these.
with_one = {k for k, x in TYPES.items() if CONDITION.search(x)}
def names_one(m, text): return any(o == m and re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])(?! *:)", text.partition('=')[2]) or re.search(rf"(?<![\w.']){o.capitalize()}\.{re.escape(n)}(?![\w'])", text) for o, n in with_one)
while (more := {k for k, x in TYPES.items() if k not in with_one and names_one(k[0], x)}): with_one |= more
for m, n in sorted(with_one - LIMITED):
    if m + '.ml' in OWN: wrong(m, 'has a type with a condition:', n)
for file in DEFINED:
    if file not in OWN: wrong(file, 'has words of the second statement and is not looked at like the files of this folder')
LAW = re.compile(r"^let \(\w+ @ total\)((?: \(\w+ : [^()]*(?:\([^()]*\)[^()]*)*\))*) :\s*\{\w+ : unit \| (\w+\.\S+)((?: \w+| \(\))*) ===\s*(.*?)\} =", re.M | re.S)
GIVEN = re.compile(r'\((\w+) : ((?:[^()]|\([^()]*\))*)\)')
def signs(text):
    """The names, numbers and signs of a text, each name with the module in front of it, if there is one."""
    return [w for w in re.findall(r"(?:[A-Z]\w*\.)*[A-Za-z_][\w']*|\d\w*|[^\s\w]", text)]
def meant(m, w):
    """The file whose value [w] is in the text of the file [m]: its own, or the one that is opened last. None when no file has a value of this name."""
    if '.' in w: return w.rsplit('.', 1)[0]
    source = plain(pathlib.Path(m + '.ml').read_text()); own = m.capitalize()
    return next((o for o in [own, *reversed(re.findall(r'^open (\w+)$', source, re.M))] if w in NAMES.get(o, set())), None)
def same(m, written, defined):
    """The same signs, and each name with a module in front is that of the definition. A name without one is a parameter, a local name or one of Bigint, as
    nothing else is opened in the files WORDS."""
    return len(written) == len(defined) and all(a.split('.')[-1] == b.split('.')[-1] and ('.' not in a or not re.match(r'[a-z_]', a.split('.')[-1]) or meant(m, b) in (None, a.rsplit('.', 1)[0])) for a, b in zip(written, defined))
def one_bracket(l):
    """These signs are one bracket, so nothing stands beside it, such as `|| true`."""
    depth = 0
    for i, c in enumerate(l):
        depth += (c == '(') - (c == ')')
        if not depth: return c == ')' and i == len(l) - 1
    return False
def bare(l):
    """Without the brackets around all of it, and without the word for what only the proofs see."""
    while (k := l[:1] == ['ghost_']) or one_bracket(l): l = l[1:] if k else l[1:-1]
    return l
def definitions(text):
    """For each `let[@def] name (a : ...) ... : ... = ...`: its parameters with their types, and the signs behind the = that ends the head."""
    found = {}
    for item in re.split(r'\n(?=(?:let|and|type|open|exception|external)\b)', plain(text)):
        if m := re.match(r"\s*let\[@def[^\]]*\](?: rec)? ([\w']+)", item):
            depth = 0; ends = []
            for i, c in enumerate(item):
                depth += (c in '([{') - (c in ')]}')
                if depth == 0 and c in ':=' and i > m.end(): ends.append(i)
                if depth == 0 and c == '=': break
            if ends: found[m[1]] = ([(n, signs(t)) for n, t in GIVEN.findall(item[m.end():ends[0]])], bare(signs(item[i + 1:].split('[@@')[0])))
    return found
# An equation says what the definition says, sign by sign, for the same parameters with the same types. So it holds no more than that, and no less.
held, names_in = {}, {}
for file in WORDS:
    text = plain(pathlib.Path(file).read_text()); m = pathlib.Path(file).stem; laws = LAW.findall(text); t = TREES.get(m); top = [i.kind.split()[0] for i in t.items if t.runs(i)] if t and t.good else []
    if top.count('Pstr_value') != len(laws) or set(top) - {'Pstr_value', 'Pstr_open'} or set(re.findall(r'^\s*open\b\s*(.*)', text, re.M)) - {'Bigint'}: wrong(m, 'has something that is no equation')
    for given, name, args, what in laws:
        what_ = signs(what); types = [(n, signs(y)) for n, y in GIVEN.findall(given)]
        if '{' not in given and [n if y != ['unit'] else '()' for n, y in types] == args.split() and one_bracket(what_): held[name] = (types, bare(what_)); names_in[name] = set(re.findall(r"(?<![\w.])([A-Z]\w*\.[a-z_][\w']*)", what))
def explains(m, written, defined):
    """The equation has the parameters, the types and the text of the definition."""
    return defined is not None and [n for n, _ in written[0]] == [n for n, _ in defined[0]] and all(same(m, a, b) for (_, a), (_, b) in zip(written[0], defined[0])) and same(m, written[1], defined[1])
counted = 0; WHERE = {}; compared = set()
for file in DEFINED + MIXED:
    m = pathlib.Path(file).stem; M = m.capitalize(); said = definitions(pathlib.Path(file).read_text()); all_ = given_in(TREES[m]) if m in TREES and TREES[m].good else []
    l = all_ if file in DEFINED else [n for n in all_ if n in said]; counted += len(l); WHERE[M] = set(all_); compared |= {f'{M}.{n}' for n in l}
    if not l: wrong(m, 'has no words')
    for n in l:
        if f'{M}.{n}' not in held: wrong(f'no equation for {n} of {m}')
        elif not explains(m, held[f'{M}.{n}'], said.get(n)): wrong(f'no equation for {n} of {m}: what is written says something else than its definition')
for name, (types, what) in sorted(held.items()):
    if name not in compared: wrong(f'an equation for {name}, whose definition is not compared')
    if what[:1] == [name] and [w for w in what[1:] if w not in '()'] == [n for n, y in types if y != ['unit']]: wrong(f'the equation for {name} says that it is itself')
# What an equation names is a word with an equation too, or a word of the library.
for name, used in sorted(names_in.items()):
    for w in sorted(used):
        m, n = w.split('.')
        if m not in LIBRARY and w not in held and w not in HELD and (m not in WHERE or n in WHERE[m]): wrong(f'{name} is explained by {w}, which has no equation')
if DEFINED: print(f'{counted} words of {len(DEFINED + MIXED)} files, each with its equation' if not bad else 'see above')
print(f'{seen} values of {len(set(OWN + SHARED))} files, {bad} not total'); sys.exit(bad > 0)
