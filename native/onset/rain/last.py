#!/usr/bin/env python3
"""The last theorems, each word for word: last.py FILE_TO_COMPILE LAW_FILE ... | last.py write

last_theorems.txt has the statement of each one, and for each file of laws a checksum of its definitions, types and opened files, as the statements are made of
these. Comments are taken away before anything is read, so a theorem in a comment is none. A name has to be defined once in its file, as `let (name @ total)`.
The first form compares the sources with that text, asks that each file with a theorem is among the LAW_FILEs, and writes a file that names every theorem, so
that the compiler has to know them. With `write` the text is made anew from the names in it."""
import hashlib, pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent; kept = here / 'last_theorems.txt'
HEAD = 'The last theorems. last.py compares this text with the sources, and build.sh runs it.\n'


def bare(text):
    """The text without comments, and with one blank for all white space. Line starts are kept as they are."""
    out, depth, i = [], 0, 0
    while i < len(text):
        string = re.compile(r'"(?:[^"\\]|\\.)*"|\'"\'', re.S).match(text, i)
        if string: out += [] if depth else [string[0]]; i = string.end()
        elif text.startswith('(*', i): depth += 1; i += 2
        elif depth and text.startswith('*)', i): depth -= 1; i += 2
        else: out += [] if depth else [text[i]]; i += 1
    if depth: raise SystemExit('a comment has no end')
    return ''.join(out)


def statement(text, file, name):
    found = [m for m in re.finditer(rf'^[ \t]*(?:let|and)\b[^\n=:]*?\b{name}\b', text, re.M) if re.search(rf'(?:let|rec|and|\()\s*\(?{name}\b', m[0])]
    start = re.search(rf'^let (?:rec )?\({name} @ total\)', text, re.M)
    if len(found) != 1 or not start: raise SystemExit(f'{file}.ml has no theorem {name}' if not found or not start else f'{file}.ml has {name} more than once')
    depth = 0
    for k in range(start.end(), len(text)):
        c = text[k]; depth += (c in '({[') - (c in ')}]')
        if c == '=' and depth == 0: return ' '.join(text[start.end():k].split())
    raise SystemExit(f'{file}.ml: {name} has no end')


def words(text):
    """The definitions, types, modules and opened files, in their order."""
    items = re.split(r'^(?=[ ]{0,2}(?:let|and|type|module|open|include|end|external)\b)', text, flags=re.M)
    return hashlib.sha256('\n'.join(' '.join(i.split()) for i in items if re.match(r' {0,2}(?:let\[@def\]|and|type|module|open|include|end|external)', i)).encode()).hexdigest()


def text_of(names):
    out = HEAD
    for file in dict.fromkeys(f for f, _ in names):
        text = bare((here / f'{file}.ml').read_text()); out += f'\n{file}: definitions {words(text)}\n'
        for f, name in names:
            if f == file: out += f'{file}.{name}\n    {statement(text, file, name)}\n'
    return out


old = kept.read_text(); names = [tuple(n.split('.')) for n in re.findall(r'^(\w+\.\w+)$', old, re.M)]
if not names: sys.exit('last_theorems.txt has no theorem')
if sys.argv[1:] == ['write']: kept.write_text(text_of(names)); sys.exit()
for file, _ in names:
    if file not in sys.argv[2:]: sys.exit(f'{file} is not compiled')
new = text_of(names)
if new != old:
    parts = lambda t: dict(re.findall(r'^(\w+(?:\.\w+)?):?\s+(.+)$', t[len(HEAD):], re.M)); a, b = parts(old), parts(new)
    sys.exit(next((k for k in a if a[k] != b.get(k)), 'the text') + ' is not what last_theorems.txt says')
pathlib.Path(sys.argv[1]).write_text(''.join(f'let _{i} = {f.capitalize()}.{n}\n' for i, (f, n) in enumerate(names)))
print(f'{len(names)} last theorems, word for word')
