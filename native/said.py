#!/usr/bin/env python3
"""Compares what the compiler reads in the statements with a text that was read and kept:
said.py KEPT FILE.ml ... -- STATED.ml ... -- HELD.ml ... -- FILE.NAME ... -- LIBRARY ... -- IN_FULL.ml ... -- STRICT.ml ...
It runs in the folder where build.sh compiles, on the files that are there. The files STATED have the statements, HELD have the equations of the words, and FILE.NAME ... are words that
stand in statements without an equation, as other laws say what they are. LIBRARY ... are the modules from which else a name may come. The files IN_FULL stand in the text with all their
laws, or with the definitions of their words. In a statement of the files STRICT each word needs an equation.
A file STATED holds laws, types and words, and may give another file a short name, `module View = Vox_string_view`, which is in the text.
The compiler prints the type of each law of a file, and that is all that the law says: each name with the file that it comes from, whatever is opened there or has a second name. In the
same way it prints each type, and for each word with [@def] the law `name_def`, which has the text of its definition. From the statements this goes on to each type and each word that
they name, to those that these name, and so on, until only names of the compiler and of its libraries are left.
The text has: each type that is reached, in full; each word, and in full too when it has no equation; the files IN_FULL; the names of the libraries; a checksum of the types of each file
STATED and of each file HELD, and one of the definitions of all words. So another meaning of a name changes the text, whatever the name looks like in the file. It has to be KEPT, sign by sign. After a
wanted change the new one is said.txt in the folder of the build, to be read before it is kept, and said_whole.txt there has all of which there are checksums only.
Each word that a file STRICT reaches and that is named with its file has to have an equation in a file HELD, and one that says only that a word is itself is none. A word that has no
definition is known by its type alone, and has a - in the text. When that type has no condition on what the word gives back, nothing says what it is, and this is an error. A type has none: it is in the text. A name without a file, in a definition, can
stand for a value there and also be a word of the same file. Then the word is in the text, though nothing may name it."""
import functools, hashlib, pathlib, re, subprocess, sys
VOXC = pathlib.Path(__file__).resolve().parent / 'areas/voxc'
GROUPS = [[]]
for a in sys.argv[2:]: GROUPS.append([]) if a == '--' else GROUPS[-1].append(a)
KEPT = pathlib.Path(sys.argv[1]); FILES, STATED, HELD, LEFT, LIBRARY, IN_FULL, STRICT = GROUPS + [[]] * (7 - len(GROUPS))
bad = []
def module(file): s = pathlib.Path(file).stem; return s[:1].upper() + s[1:]
FILE = {module(f): f for f in FILES + STATED + HELD}
@functools.cache
def items(m):
    """What the compiler prints of a file, item by item: (kind, name) -> text."""
    group = ['-w', '-49', '-no-alias-deps', '-open', m.split('__')[0]] if '__' in m else []
    r = subprocess.run([VOXC, *group, '-i', FILE[m]], capture_output=True, text=True); found = {}
    if r.returncode: sys.exit(f'said: {m} has no types: {r.stderr[:300]}')
    before = ''
    for t in re.split(r'^(?=(?:val|type|external|module|exception|and|class|open|include)\b)', r.stdout, flags=re.M):
        if not t.strip(): continue
        h = re.match(r"(val|type|external|and) (?:\([^()]*\) |[+-]?'\w+ )?([\w'/]+|\( ?\S+ ?\))", t)
        if h and h[1] == 'and' and before != 'type': h = None
        before = 'type' if h and h[1] in ('type', 'and') else ''
        short = re.fullmatch(r'module (\w+) = (\w+)\s*', t)
        key = ('type' if before else 'val', h[2].replace(' ', '')) if h else ('short', short[1]) if short else ('other', t.split('\n')[0])
        if key in found or not h and not short and FILE[m] in STATED: bad.append(f'{m} has a name twice, or something that is no type and no value: {key[1]}')
        found[key] = t.rstrip() + '\n'
    if '...' in r.stdout: bad.append(f'the compiler does not print all of {m}')
    return found
NAME = re.compile(r"(?<![\w.'])((?:[A-Z][\w']*\.)*)([a-z_][\w']*(?:/\d+)?|\( ?[^\w\s()]+ ?\))")
MODES = re.compile(r'@@?\s+(?:(?:total|partial|immutable|stateless|unique|ghost)\b\s*)+')
def without_modes(text):
    """Without the modes, such as the `@@ total` behind a law: `total` and the others can be names of words too. Outside of all braces there is no more than types and modes. Inside of them an @ can
    stand between two lists, so that is left as it is. A brace in a character or in a string is none."""
    parts = re.split(r"""([{}]|'(?:[^'\\\n]|\\[^'\n]+|\\')'|"(?:[^"\\]|\\.)*")""", text); depth = 0
    for i, p in enumerate(parts):
        if i % 2: depth += (p == '{') - (p == '}')
        elif not depth: parts[i] = MODES.sub(' ', p)
    return ''.join(parts)
types, words, far, library = {}, {}, {}, set()  # `far` has the words that are named with their file, and where
def full(o, n): return f'{o}.{n}'
def names(m, text):
    """The types and words that the text of the file [m] names. A name without a file is one of [m] when it has such a one, and else a name inside the text or one of the compiler. The
    parts of a record come with its type. The file of a group is written as In_x.Name. A short name that [m] gives to a file stands for that file."""
    for path, n in NAME.findall(without_modes(re.sub(r'^(?:val|type|external|and) [^\n]*?(?=[:=]|\n)', '', text, flags=re.M))):
        if short := items(m).get(('short', path.split('.')[0])): path = '.'.join([short.split()[-1], *path.split('.')[1:]])
        o = '__'.join(path.rstrip('.').split('.')) if path else m
        if o not in FILE:
            if path.rstrip('.') not in LIBRARY: bad.append(f'{m} names {path}{n}, which is in no file and in no library that is known here')
            library.add(path + n); continue
        if path and ('val', n) in items(o): far.setdefault(full(o, n), m)
        for kind in ('type', 'val'):
            if (kind, n) in items(o): yield kind, o, n
        if path and ('type', n) not in items(o) and ('val', n) not in items(o):
            l = [t for (k, t), x in items(o).items() if k == 'type' and re.search(rf"(?<![\w']){re.escape(n)} :", x)]
            if not l: bad.append(f'{path}{n} is not found')
            for t in l: yield 'type', o, t
def reach(files):
    """Adds what these files name to [types] and [words]."""
    todo = [(module(f), t) for f in files for t in items(module(f)).values()]; own = {module(f) for f in STATED}
    while todo:
        m, text = todo.pop()
        for kind, o, n in names(m, text):
            if o in own or (o, n) in (types if kind == 'type' else words): continue
            t = items(o)[kind, n]
            if kind == 'type': types[o, n] = t
            else:
                if full(o, n) not in LEFT: t += items(o).get(('val', n + '_def'), '')
                words[o, n] = t
            todo.append((o, t))
EQUATIONS = set()
for f in HELD:
    for t in items(module(f)).values():
        m = re.search(r"\{\w+ : unit \| \(*((?:[A-Z][\w']*\.)+)([a-z_][\w']*)([^=]*?)\)* === (.*)\}", ' '.join(t.split()))
        if m and not re.match(re.escape(m[1] + m[2] + m[3]) + r'\)*(?: : .*)?$', m[4].lstrip('( ')): EQUATIONS.add('__'.join(m[1].rstrip('.').split('.')) + '.' + m[2])
reach(STRICT)
for w in sorted({full(*k) for k in words} & set(far)):
    if w not in EQUATIONS and w not in LEFT: bad.append(f'{w} stands in a statement of {" ".join(STRICT)}, or in a word of one, and has no equation')
reach(STATED)
def sum_of(t): return hashlib.sha256(t.encode()).hexdigest()
def lines(l): return '\n'.join(l) + '\n'
def listed(l): return ''.join(f'In {o}: {t}' for (o, _), t in l)
whole = {f'the types of {f}': ''.join(items(module(f)).values()) for f in STATED + HELD} | {'the definitions of the words': listed(sorted(words.items()))}
untold = {k for k, t in words.items() if full(*k) not in LEFT and ('val', k[1] + '_def') not in items(k[0]) and not re.search(r'= "', t)}
for k in sorted(untold):
    if full(*k) in far and not re.search(r'\}(?: @ \w+)*(?: @@ [\w ]+)?$', ' '.join(words[k].split())): bad.append(f'{full(*k)} stands in a statement or in a word of one, and nothing says what it is')
shown = {f'All laws of {f}': ''.join(items(module(f)).values()) if f in STATED else listed((k, t) for k, t in sorted(words.items()) if k[0] == module(f)) for f in IN_FULL}
bare = [(k, t) for k, t in sorted(words.items()) if full(*k) not in EQUATIONS and full(*k) not in LEFT]
said = f'The types that the statements reach, {len(types)}.\n\n{listed(sorted(types.items()))}\nThe words that they reach, {len(words)}. A * has a word without an equation, of which other laws speak, and a - one without a definition, of which its type says all.\n\n'
said += lines(full(*k) + ' *' * (full(*k) in LEFT) + ' -' * (k in untold) for k in sorted(words)) + f'\nThose of them that have no equation and no star, {len(bare)}, with their definitions.\n\n{listed(bare)}'
said += ''.join(f'\n{n if n[12:] in STATED else "The definitions of the words of " + n[12:]}.\n\n{t}' for n, t in shown.items())
said += f'\nWhat they take from the libraries, {len(library)}.\n\n{lines(sorted(library))}\nChecksums.\n\n' + lines(f'{n}: {sum_of(t)}' for n, t in whole.items())
said = re.sub(r' +$', '', said, flags=re.M)  # the compiler leaves blanks at the ends of some lines
pathlib.Path('said.txt').write_text(said); pathlib.Path('said_whole.txt').write_text(''.join(f'{n}\n\n{t}\n' for n, t in whole.items()))
old = KEPT.read_text() if KEPT.exists() else ''
if old != said:
    a, b = old.splitlines(), said.splitlines(); new = [l for l in b if l not in a]; gone = [l for l in a if l not in b]
    bad.append('the compiler reads something else in the statements than the text that is kept: ' + (f'there is {new[0][:150]}' if new else f'gone is {gone[0][:150]}' if gone else 'another order'))
for l in bad: print('said:', l)
if not bad: print(f'the statements are those that were read: {len(types)} types, {len(words)} words')
sys.exit(bool(bad))
