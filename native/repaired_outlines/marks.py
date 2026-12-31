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
No type of the first files has a condition, or a part or another name of a type with one, in whatever file that is: a law about all values of such a type would be about some only. Four
are allowed by their names. A location is a point of the plane, whose number below the line is above 0, and corner_ of premises.ml has one. The two of CARRIED are records in which the
proofs of one_laws.ml and neat_laws.ml carry the conditions of a list of edges. No file that build.sh writes may name one of these two, in its text or in a type that the compiler finds for
it. So each statement that is read has its conditions written out.
No first file gives a meaning to a sign, such as ( && ), at the top or inside: the compiler can print a law with it as it prints one with the sign of the library.
No type of the first files has the name of one of the compiler or of its library, STANDARD, and no file that build.sh writes gives a module, also not as another name of one. only_one.ml
opens Bigint alone. The five conditions of a list of edges stand there once for each of seven lists, and are the same each time but for the name of the list.
What a type means where a statement names it is not looked at here: said.py compares the types that the statements reach, as the compiler prints them, with a text that is kept.
The files DEFINED are of this folder, so of the first. Each name of a value at their top, as the syntax tree has it and however it is written, has to have an equation in the files WORDS:
`M.name a b === (...)` as all that a law says, with the parameters and types of the definition, and in the bracket the text of the definition. A name with a
module in front has to be the one that the definition means there, so a word is not explained by itself or by one of the same name in another file. In the
files MIXED, of which only some words are used, this holds for each name with [@def] that an equation, contract.ml, readers.ml or only_one.ml names. A type has no equation.
An equation for any other word is an error, as its definition is not compared, and so is one that says that a word is itself. The files WORDS
have nothing but equations, and an equation names no word that has none, but for the last ones, FILE.NAME, or FILE.* for each name of a file, which build.sh holds by other laws.
A file in_x__Name.ml is one of a group that is compiled with a prefix: in_x.ml says that Name is In_x__Name, and the files of the group read Name so. The file is
compiled with these settings here too, and a module that a definition names is looked up like this. So is a short name that a file gives with `module R = Vox_real`.
build.sh runs this in its folder, on the files that it has compiled."""
import functools, pathlib, re, subprocess, sys
VOXC = pathlib.Path(__file__).resolve().parents[1] / 'areas/voxc'
GROUPS = [[]]
for a in sys.argv[1:]: GROUPS.append([]) if a == '--' else GROUPS[-1].append(a)
OWN, SHARED, WORDS, DEFINED, MIXED, HELD = GROUPS + [[]] * (6 - len(GROUPS))
LIBRARY = ('Bigint', 'Iarray', 'Vox_iarray', 'Vox_real', 'Maps_spec')  # where an equation may end up: these are no words of this folder
def module(stem): return stem[:1].upper() + stem[1:]
def group(m):
    """The group of the file [m], or None."""
    return module(m.split('__')[0]) if '__' in m else None
def settings(m): return ['-w', '-49', '-no-alias-deps', '-open', group(m)] if group(m) else []
GROUPED = {g: dict(re.findall(r'^module (\w+) = (\w+)$', pathlib.Path(g[0].lower() + g[1:] + '.ml').read_text(), re.M)) for g in {group(pathlib.Path(a).stem) for a in OWN + SHARED} - {None}}
@functools.cache
def opened(m):
    """The names of the modules that the file [m] opens, the last one first."""
    return [*reversed(([group(m)] if group(m) else []) + re.findall(r'^open (\w+)$', plain(pathlib.Path(m + '.ml').read_text()), re.M))]
@functools.cache
def short_name(m, w):
    """The module whose short name [w] is given in the file [m], as by `module R = Vox_real`, or in one that it opens."""
    f = pathlib.Path(m[:1].lower() + m[1:] + '.ml')
    if m in GROUPED or w == m or not f.exists(): return None
    given = dict(re.findall(r'^module (\w+) = (\w+)$', plain(f.read_text()), re.M))
    return given.get(w) or next((x for o in opened(f.stem) if o != w and (x := short_name(next((GROUPED[g][o] for g in opened(f.stem) if g in GROUPED and o in GROUPED[g]), o), w))), None)
def real(m, w):
    """The file that the module name [w] means in the file [m]."""
    if (short := short_name(m, w)): return short
    if w.split('.')[0] in GROUPED and '.' in w: g, w = w.split('.', 1); return GROUPED[g].get(w, w)
    return next((GROUPED[g][w] for g in opened(m) if g in GROUPED and w in GROUPED[g]), w)
FILES = {module(pathlib.Path(a).stem) for a in OWN + SHARED} | {'Run', 'Vox_sequence', 'Vox_int_sequence', 'Vox_iarray', 'Vox_string_view', 'Borrow_iarray', 'Stdlib', 'Bigint', 'Iarray', 'List', 'String', 'Array', 'Char', 'Buffer', 'Sys', 'In_channel', 'Printexc', 'Option', 'Int'}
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
        r = subprocess.run([VOXC, *settings(pathlib.Path(file).stem), '-stop-after', 'parsing', '-dparsetree', file], capture_output=True, text=True); self.lines = [l.strip() for l in (r.stdout + r.stderr).split('\n')]
        self.nodes = [Node(n, m, self.lines[n + 1]) for n, l in enumerate(self.lines) if (m := re.match('(structure_item|expression|pattern|module_expr|core_type) ' + PLACE, l))]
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
        """The parts of these sorts that no other of them holds, and that no type holds."""
        l = sorted((p for p in self.parts[i] if p.sort in sorts or p.sort == 'core_type'), key=lambda p: (p.start, -p.end, p.n)); out = []; end = types = -1
        # What holds a part comes before it in this order, and ends where it does or later.
        for p in l:
            if p.sort == 'core_type': types = max(types, p.end)
            if p.sort in sorts and p.end > types: end < p.end and out.append(p); end = max(end, p.end)
        return sorted(out, key=lambda p: p.n)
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
    seen = {}
    for o in [real(m, o) for o in reversed(opened(m))] + [module(m)]:
        if o not in NAMES: NAMES[o] = of_library(o)      # a file that has its marks elsewhere
        for n in sorted(NAMES.get(o, set())):
            if n in seen and (m, n) not in ALLOWED: yield f'{n} of {o} hides that of {seen[n]}'
            seen[n] = o

# quick_area.ml of native/shape_chains opens area_spec.ml, whose zero is a fraction. The type of each function there says which value it has.
ALLOWED = {('quick_area', 'zero'), ('quick_area', 'zero_def')}
CARRIED = {('one_laws', 'meets'), ('neat_laws', 'neat')};
CARRIED_FULL = re.compile('|'.join(rf'\b{module(m)}\.{n}\b|\bopen {module(m)}\b' for m, n in sorted(CARRIED)))  # in a file that build.sh writes, which may not open the two
LIMITED = CARRIED | {('edge_plain', 'location'), ('premises', 'corner_')}  # the types with a condition that the first files may have
STANDARD = set('list option unit bool int string array char iarray t bytes float ref result exn seq either lazy_t int32 int64 nativeint format format4 format6 in_channel out_channel'.split())
BUILT = {'contract', 'readers', 'whole', 'only_one', 'words', 'letters', 'premises'}  # what build.sh writes: the statements that are read
PARTIAL = set()  # values of shared files that are not total, and that no statement of this folder names
CONDITION = re.compile(r"\{\s*[\w']+\s*:[^;{}]*\|")  # {v : t | ...}, and no record
def plain(text):
    """The text without its comments, which can stand in each other."""
    while (t := re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)', ' ', text, flags=re.S)) != text: text = t
    return text
TREES, TYPES = {}, {}
for file in OWN + SHARED:
    m = pathlib.Path(file).stem; r = subprocess.run([VOXC, *settings(m), '-i', file], capture_output=True, text=True)
    if r.returncode: wrong(m, 'has no types:', r.stderr[:300]); continue
    NAMES[module(m)] = names(r.stdout)
    TYPES |= {(m, h[1]): t for t in re.split(r'^ *(?=(?:val|type|and|external|module|exception|end)\b)', r.stdout, flags=re.M) if (h := re.match(r"(?:type|and) (?:\([^()]*\) |'\w+ )?([\w']+)", t))}
    parts = re.split(r'\bval (\S+) :', r.stdout)[1:]; values = [(n, re.split(r'^ *(?:type|module|exception)\b|\bend\b', t, flags=re.M)[0]) for n, t in zip(parts[::2], parts[1::2])]
    seen += len(values)
    for name, type_ in values:
        if not re.search(r'@@\s*total\s*$', type_) and (m, name) not in PARTIAL: wrong(m, name)
    t = TREES[m] = Tree(file)
    if not t.good: wrong(m, 'has no syntax tree that can be read'); continue
    for n in t.modules():
        if n in FILES: wrong(m, 'has a module with the name of another file:', n)
    if file not in OWN: continue
    source = pathlib.Path(file).read_bytes()
    for n in sorted({x[5:] for x in NAMES[module(m)] if x.startswith('type ')} & STANDARD): wrong(m, 'gives another meaning to the type', n)
    if m in BUILT and (l := t.modules()): wrong(m, 'gives a module:', l[0])
    if m in BUILT and (n := CARRIED_FULL.search(plain(source.decode())) or CARRIED_FULL.search(r.stdout)): wrong(m, 'names a type with a condition:', n[0])
    for n in sorted({h[1] for l in t.lines if (h := re.match(r'Ppat_(?:var|alias) "(.*)"', l)) and not re.fullmatch(r"[\w']+", h[1])}): wrong(m, 'gives a meaning to the sign', n)
    for l in hidden(m, r.stdout, t): wrong(m, l)
    for l in t.steps(): wrong(m, 'does something at the start,', l[:120])
# The types with a condition, as the compiler prints them, each name with its file: first those that have one in their text, and then, as long as there are more, those that name one of these.
with_one = {k for k, t in TYPES.items() if CONDITION.search(t)}
def names_one(m, text): return any(o == m and re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])(?! *:)", text.partition('=')[2]) or re.search(rf"(?<![\w.']){re.escape(module(o).replace('__', '.'))}\.{re.escape(n)}(?![\w'])", text) for o, n in with_one)
while (more := {k for k, t in TYPES.items() if k not in with_one and names_one(k[0], t)}): with_one |= more
for m, n in sorted(with_one - LIMITED):
    if m + '.ml' in OWN: wrong(m, 'has a type with a condition:', n)
for file in DEFINED:
    if file not in OWN: wrong(file, 'has words of this folder and is a file of another one')
if 'only_one.ml' in OWN:
    text = plain(pathlib.Path('only_one.ml').read_text()); copies = {}
    if opened('only_one') != ['Bigint']: wrong('only_one', 'opens something else than Bigint')
    for k, l, t in re.findall(r'^    \((turns|even|apart|long|bent)_(\w) : (\(.*?\) @ total)\)$', text, re.M | re.S): copies.setdefault(k, []).append(' '.join(re.sub(rf'\b{l}\b', 'LIST', t).split()))
    for k in ('turns', 'even', 'apart', 'long', 'bent'):
        if len(copies.get(k, [])) != 7 or len(set(copies[k])) != 1: wrong('only_one', f'has not the condition {k} seven times with the same text')
LAW = re.compile(r"^let \(\w+ @ total\)((?: \(\w+ : [^()]*(?:\([^()]*\)[^()]*)*\))*) :\s*\{\w+ : unit \| (\w+\.\S+)((?: \w+| \(\))*) ===\s*(.*?)\} =", re.M | re.S)
GIVEN = re.compile(r'\((\w+) : ((?:[^()]|\([^()]*\))*)\)')
def signs(text):
    """The names, numbers and signs of a text, each name with the module in front of it, if there is one."""
    return [w for w in re.findall(r"(?:[A-Z]\w*\.)*[A-Za-z_][\w']*|\d\w*|[^\s\w]", text)]
def meant(m, w):
    """The file whose value [w] is in the text of the file [m]: its own, or the one that is opened last. None when no file has a value of this name."""
    if '.' in w: return real(m, w.rsplit('.', 1)[0])
    return next((o for o in [module(m), *(real(m, o) for o in opened(m))] if w in NAMES.get(o, set())), None)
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
def said_only(l):
    """Without the steps `ghost_ (...);`, which only show the proof that a function ends."""
    out = []; i = 0
    while i < len(l):
        if l[i] == 'ghost_' and l[i + 1:i + 2] == ['(']:
            depth = 0; j = i + 1
            while True:
                depth += (l[j] == '(') - (l[j] == ')'); j += 1
                if not depth: break
            if l[j:j + 1] == [';']: i = j + 1; continue
        out.append(l[i]); i += 1
    return out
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
            if ends: found[m[1]] = ([(n, signs(t)) for n, t in GIVEN.findall(item[m.end():ends[0]])], bare(said_only(signs(item[i + 1:].split('[@@')[0]))))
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
counted = 0; WHERE = {}; compared = set(); CONTRACT = ' '.join(plain(pathlib.Path(f).read_text()) for f in ('contract.ml', 'readers.ml', 'only_one.ml') if pathlib.Path(f).exists()) if DEFINED else ''
for file in DEFINED + MIXED:
    m = pathlib.Path(file).stem; M = module(m); said = definitions(pathlib.Path(file).read_text()); all_ = given_in(TREES[m]) if m in TREES and TREES[m].good else []
    asked = set(re.findall(rf'\b{M}\.([a-z_][\w\']*)', CONTRACT)) | {n for n in all_ if f'{M}.{n}' in held}
    l = all_ if file in DEFINED else [n for n in all_ if n in said and n in asked]; counted += len(l); WHERE[M] = set(all_); compared |= {f'{M}.{n}' for n in l}
    if not l: wrong(m, 'has no words')
    for n in l:
        if f'{M}.{n}' in HELD: continue
        if f'{M}.{n}' not in held: wrong(f'no equation for {n} of {m}')
        elif not explains(m, held[f'{M}.{n}'], said.get(n)): wrong(f'no equation for {n} of {m}: what is written says something else than its definition')
for name, (types, what) in sorted(held.items()):
    if name not in compared: wrong(f'an equation for {name}, whose definition is not compared')
    if what[:1] == [name] and [w for w in what[1:] if w not in '()'] == [n for n, y in types if y != ['unit']]: wrong(f'the equation for {name} says that it is itself')
# What an equation names is a word with an equation too, or a word of the library. A name that is no value of its file is one of a type or of a part of a record.
for name, used in sorted(names_in.items()):
    for w in sorted(used):
        m, n = w.split('.')
        if m not in LIBRARY and w not in held and w not in HELD and w.split('.')[0] + '.*' not in HELD and (m not in WHERE or n in WHERE[m]) and n in NAMES.get(m, {n}): wrong(f'{name} is explained by {w}, which has no equation')
if DEFINED: print(f'{counted} words of {len(DEFINED + MIXED)} files, each with its equation' if not bad else 'see above')
print(f'{seen} values of {len(set(OWN + SHARED))} files, {bad} not total'); sys.exit(bad > 0)
