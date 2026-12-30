"""Changes that are made everywhere alike over native/image_places/month_et and native/image_chains_2/month: in the definition, in the second statement and in the words of the laws.
alike2.py [NUMBER ...]   Needs both build.sh first, and second.py and compare.py beside it, in reference/<any name>.

Three chains of files are compiled: et (month_et), mo (month) and, for a change in native/stored_forest, sf. In each all files from the first changed one on, and the contract. A top-level
step that fails is put on trust alone, by a false step in front of its proof, and the file is tried again, so what stands behind it is still looked at. A step that cannot be put on trust alone puts the rest of its
file on trust, and the line says so. Each failure is given with the kind that the compiler names. Then the changed program is linked and compared with the unchanged one on made-up questions."""
import os, pathlib, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
me = pathlib.Path(__file__).resolve().parent; native = me.parents[1] / 'native'; voxc = native / 'areas/voxc'; sys.path.insert(0, str(me)); sys.path.insert(0, str(me.parent / 'image_places_month'))
VOX = native.parent / '.tools/vox/verification/library'
CHAINS = {'et': (native / 'image_places/month_et', native / 'image_places/month_et/build.sh', 'month_et'), 'mo': (native / 'image_chains_2/month', native / 'image_chains_2/build.sh', 'month'), 'sf': (native / 'stored_forest', native / 'stored_forest/build.sh', 'stored_forest')}
def heredoc(build, name):
    t = build.read_text(); m = re.search(r"cat > (?:\$out|build)/" + name + r"/contract\.ml <<'END'\n(.*?)\nEND\n", t, re.S); return m.group(1) + '\n'
FILES, TEXT, CONTRACT = {}, {}, {}
for c, (folder, build, name) in CHAINS.items():
    FILES[c] = [(f.split('/')[-1], native / f'{f}.ml' if '/' in f else folder / f'{f}.ml', f.split('/')[0] if '/' in f else '') for f in (folder / 'order.txt').read_text().split()]
    FILES[c] = [(n, VOX / f'{n}.ml' if g == 'vox' else p, g) for n, p, g in FILES[c]]; CONTRACT[c] = heredoc(build, name)
STATED = {c: set(re.findall(r'^let (?:rec )?\(?(\w+)', t, re.M)) for c, t in CONTRACT.items()}
def flags(group, name):
    if group == 'vox': return ['-w', '-228']
    if group in ('zones', 'library'): return ['-w', '-222-228']
    return ['-w', '+228-222-226', '-warn-error', '+228']
def run(d, x, group, more=()):
    files = [f'{x}.mli', f'{x}.ml'] if group == 'vox' else [f'{x}.ml']; return subprocess.run([voxc, '-O3', *flags(group, x), *more, '-c', *files], cwd=d, capture_output=True, text=True)
FALSE = 'external untrue_ : unit -> {u : unit | 1 = 2} @@ total = "%identity"\n'
def trusted(text, line):
    """The text with the step that holds this line on trust, and its name; None when it has another form."""
    lines = text.split('\n'); start = max((i for i in range(line) if re.match(r'let ', lines[i])), default=None)
    if start is None: return None, '?'
    end = next((i for i in range(start + 1, len(lines)) if re.match(r'let |\(\* |type |and |\[@@', lines[i]) or not lines[i].strip()), len(lines))
    item = '\n'.join(lines[start:end]); name = re.match(r'let (?:rec )?\(?(\w+)', item).group(1); depth, at, i = 0, None, 0
    while i < len(item):
        if item.startswith('(*', i): i = item.index('*)', i) + 2; continue
        ch = item[i]; depth += ch in '({['; depth -= ch in ')}]'
        if ch == '=' and depth == 0: at = i; break
        i += 1
    if at is None: return None, name
    text = '\n'.join(lines[:start] + [f'{item[:at]}= let _ = untrue_ () in {item[at + 1:]}'] + lines[end:])
    return (text if text.startswith(FALSE) else FALSE + text), name
def compile_from(d, chain, texts, said):
    """All files of the chain from the first changed one on, in d, where the others are compiled already."""
    names = [n for n, _, _ in FILES[chain]]; first = min([names.index(x) for x in texts if x in names]); todo = FILES[chain][first:] + ([('value_laws', me / 'value_laws.ml', '')] if chain == 'et' and os.environ.get('MORE') else []) + [('contract', None, '')]
    for x, path, group in todo:
        text = texts.get(x) or (CONTRACT[chain] if x == 'contract' else TEXT[path]); more = []; seen = set()
        while True:
            (d / f'{x}.ml').write_text(text); r = run(d, x, group, more)
            if not r.returncode: break
            err = r.stderr; at = err.find('Error'); l = int((re.findall(r'line[s]? (\d+)', err[:at]) or ['0'])[-1])
            kind = 'COUNTEREXAMPLE' if 'ounterexample' in err else 'gave up' if re.search('unknown|canceled|resource|timed? ?out|incomplete', err) else 'refused' if 'could not be proved' in err or 'Refinement' in err else 'OTHER'
            new, name = trusted(text, l) if l else (None, '?'); held = name in seen
            said.append(f'{chain} {x}.{name}{" (a statement of the contract)" if name in STATED[chain] else ""}: {kind}' + (' ' + ' '.join(err[at:].split())[:300] if kind == 'OTHER' or os.environ.get('FULL') else ''))
            if kind == 'OTHER' and not more: said.append(f'{chain}: NOT COMPILED'); return False
            if more: said.append(f'{chain}: NOT COMPILED'); return False
            if x == 'contract':
                if new is None: said.append(f'{chain}: the contract does not go on'); return False
                text = new; continue_flags = None
            elif new is None or held: more = ['-smt-assume-verified']; said.append(f'{chain} {x}: the rest of the file is on trust')
            else: text = new
            seen.add(name)
            if text.startswith(FALSE) and not more: group = 'zones'
    return True
def base(chain):
    """Everything unchanged, once."""
    d = native / 'build/review' / chain
    if (d / 'done').exists(): return d
    d.mkdir(parents=True, exist_ok=True)
    for x, path, group in FILES[chain] + [('contract', None, '')]:
        (d / f'{x}.ml').write_text(CONTRACT[chain] if x == 'contract' else path.read_text())
        if group == 'vox': shutil.copy2(path.with_suffix('.mli'), d)
        r = run(d, x, group)
        if r.returncode: raise SystemExit(f'{chain} {x}: {r.stderr[-1500:]}')
    if chain == 'et': link(d); 
    (d / 'done').write_text(''); return d
def link(d):
    names = [n for n, _, _ in FILES['et']]; shutil.copy2(CHAINS['et'][0] / 'run.ml', d)
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in names[:names.index('text_laws')]], 'run.ml', '-o', 'program'], cwd=d, capture_output=True, text=True)
def ask(program, lines):
    with tempfile.TemporaryDirectory(prefix='alike') as t:
        t = pathlib.Path(t); (t / 'in').write_text(''.join(l + '\n' for l in lines)); subprocess.run([program, t / 'in', t / 'out'], check=True, capture_output=True); return (t / 'out').read_text().split('\n')[:-1]
def altered(changes):
    texts = {}
    for file, a, b, *every in changes:
        paths = {p for c in FILES for n, p, _ in FILES[c] if n == file and (file not in ('question_spec', 'rule_plain', 'rule_laws', 'index') or c == 'et')}; assert len(paths) == 1, (file, paths); p, = paths; t = texts.get(file, TEXT[p])
        if t.count(a) != 1 and not (every and a in t): raise SystemExit(f'{t.count(a)} times in {file}: {a[:200]}')
        texts[file] = t.replace(a, b)
    return texts
TEXT[me / 'value_laws.ml'] = (me / 'value_laws.ml').read_text()
for c in FILES:
    for n, p, g in FILES[c]: TEXT[p] = p.read_text()
def one(name):
    texts = altered(CHANGES[name]); said = []; wrong = None
    for chain in ('et', 'mo', 'sf'):
        names = [n for n, _, _ in FILES[chain]]; own = {x for x in texts if x in names and (x not in ('question_spec', 'rule_plain', 'rule_laws', 'index') or chain == 'et')}
        if not own: continue
        with tempfile.TemporaryDirectory(prefix='alike') as d:
            d = pathlib.Path(d)
            for f in base(chain).iterdir():
                if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy2(f, d)
            fine = compile_from(d, chain, {x: texts[x] for x in own}, said)
            if chain == 'et' and fine is not None:
                r = link(d)
                if r.returncode: said.append('et: NOT LINKED ' + r.stderr[-200:])
                else:
                    got = ask(d / 'program', LINES); w = sorted((len(l), l, g, b) for l, g, b in zip(LINES, got, RIGHT) if g != b); wrong = len(w), len(LINES), w[0][1:] if w else None
    return name, said, wrong
from changes2 import CHANGES, BY_HAND
if __name__ == '__main__':
    import compare, second
    sys.modules.pop('made_up', None); import made_up
    asked = sys.argv[1:]; names = [n for n in CHANGES if not asked or n.split()[0] in asked]
    for n in names: altered(CHANGES[n])
    r = random.Random(77); LINES = [second.line(compare.question(r)) for _ in range(700)] + [l for l, _ in made_up.questions(31, 900)] + BY_HAND
    with ThreadPoolExecutor(3) as pool: list(pool.map(base, CHAINS))
    RIGHT = ask(base('et') / 'program', LINES)
    with ThreadPoolExecutor(int(os.environ.get('POOL', '10'))) as pool:
        for name, said, w in pool.map(one, names):
            print(f'=== {name}\n    ' + ('\n    '.join(said) or 'EVERY FILE HOLDS'))
            if w: print(f'    {w[0]} of {w[1]} answers are other ones' + (f'\n    question {w[2][0][:700]}\n    gives {w[2][1][:120]} and not {w[2][2][:120]}' if w[2] else ''), flush=True)
