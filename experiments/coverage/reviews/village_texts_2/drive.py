"""drive.py BASE NUMBER...: applies changes of my_changes.py to a copy of BASE (a folder with native/, built once by build.sh with ONLY=proof) and says what stops them.
WORDS=1 also changes the equations in words.ml in the same way. Everything is written under ./work. A log for each change is in ./logs."""
import importlib, json, os, pathlib, re, shutil, subprocess, sys, time
HERE = pathlib.Path(__file__).resolve().parent; BASE = pathlib.Path(sys.argv[1]).resolve(); VT = BASE / 'native/village_texts'; BUILT = BASE / 'native/build/village_texts'
TOOLS = os.environ['REPO']+'/.tools'; VOX = TOOLS + '/vox/_install/bin/ocamlopt'
ORDER = (VT / 'order.txt').read_text().split(); OWN = [m for m in ORDER if '/' not in m]; LAST = ['contract', 'words', 'letters', 'premises']
CODE = [m.split('/')[-1] for m in ORDER[:ORDER.index('text_laws')]]
DEFS = ['cell_spec', 'words_spec', 'rule_spec', 'question_spec', 'text_spec', 'plain', 'plain_texts', 'plain_answers']
GLOBAL = {}
for m in DEFS:
    for n in re.findall(r'^(?:let(?:\[@def[^]]*\])?(?: rec)?|and) \(?(\w+)', (VT / f'{m}.ml').read_text(), re.M): GLOBAL.setdefault(n, []).append(m)
ID = r"(?<![\w.'])[a-z_][\w']*"
KEEP = set('let in if then else match with not true false when rec fun function'.split())
def in_words(text, module, old, new):
    """The same replacement in words.ml, where each name of a file stands with the file in front of it."""
    parts = re.split(f'({ID})', old); pat = ''.join(re.escape(p) if i % 2 == 0 else r'((?:[A-Z]\w*\.)?)' + re.escape(p) for i, p in enumerate(parts)); pat = re.sub(r'(\\\s|\\\n)+', r'\\s+', pat)
    pat = re.sub(r'(?<![\w.\\])(Front|Not|Date|No_date|Full|Blank|Lines|Absent|With_gaps|Always|From)\b', r'(?:[A-Z]\\w*\\.)?\1', pat)
    ms = list(re.finditer(pat, text)); 
    ms = [m for m in ms if f'{module.capitalize()}.' in text[max(0, text.rfind('\nlet ', 0, m.start())):m.start()].split('===')[0]]
    if len(ms) != 1: return None
    m = ms[0]; how = {}
    for g, name in zip(m.groups(), parts[1::2]): how[name] = g
    def q(x):
        n = x[0]
        if n in KEEP: return n
        if n in how: return how[n] + n
        if n in GLOBAL: g = GLOBAL[n]; return (module if module in g else g[0]).capitalize() + '.' + n
        return n
    neu = re.sub(ID, q, new); cons = {'Front': 'Words_spec', 'With_gaps': 'Question_spec', 'Always': 'Question_spec', 'From': 'Question_spec'}
    neu = re.sub(r'(?<![\w.])(Front|With_gaps|Always|From)\b', lambda x: cons[x[1]] + '.' + x[1], neu)
    return text[:m.start()] + neu + text[m.end():]
def sh(cmd, cwd, t=900, env={}):
    a = time.time()
    try: r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=t, env=os.environ | {'VOX': VOX, 'PYTHONDONTWRITEBYTECODE': '1'} | env, errors='replace'); return r.returncode, r.stdout + r.stderr, time.time() - a
    except subprocess.TimeoutExpired: return -99, 'time', time.time() - a
def compile_(d, m, flags): return sh([str(BASE / 'native/areas/voxc'), *flags, '-c', f'{m}.ml'], d)
STRICT = ['-O3', '-w', '+228-222', '-warn-error', '+228']
def drive(edits, name, words=False, extra=None, tests=True, go_on=False):
    """The first file that does not compile, and what the tests say of the program, when it links."""
    d = HERE / 'work' / name; shutil.rmtree(d, ignore_errors=True); subprocess.run(['cp', '-cR', BUILT, d], check=True); out = {'laws': [], 'last': [], 'words_not_patched': []}
    touched = set(); wtext = (d / 'words.ml').read_text()
    for f, old, new in edits:
        p = d / f'{f}.ml' if f != 'run' else d / 'run.ml'; t = p.read_text(); assert old in t, (f, old[:60]); p.write_text(t.replace(old, new)); touched.add(f)
        if words and f in DEFS:
            w = in_words(wtext, f, old, new)
            if w is None: out['words_not_patched'].append(old[:60])
            else: wtext = w
    for f, old, new in extra or []: p = d / f'{f}.ml'; t = wtext if f == 'words' else p.read_text(); assert old in t, (f, old[:60]); t = t.replace(old, new); (globals(), p.write_text(t))[1]; wtext = t if f == 'words' else wtext
    if words: (d / 'words.ml').write_text(wtext)
    log = open(HERE / 'logs' / f'{name}.log', 'w'); ok = True; started = False
    for m in OWN:
        started |= m in touched
        if not started: continue
        c, s, _ = compile_(d, m, STRICT)
        if c: out['laws'].append(m); log.write(f'== {m}\n{s[:3000]}\n'); ok = False; break
    if ok:
        if touched - {'run'}:
            for m in LAST:
                c, s, _ = compile_(d, m, STRICT)
                if c: out['last'].append(m); log.write(f'== {m}\n{s[:3000]}\n')
            own = [f'{m}.ml' for m in OWN + LAST]; c, s, _ = sh(['/opt/homebrew/bin/python3', '-I', '-B', str(VT / 'marks.py'), *own, '--', 'real_spec.ml', 'walk_spec.ml', 'maps_spec.ml', '--', 'words.ml', 'letters.ml', '--', *[f'{m}.ml' for m in DEFS]], d) if not out['last'] else (0, '', 0)
            if c: out['last'].append('marks'); log.write(s[:3000])
    code_ok = not out['laws'] or out['laws'][0] not in CODE
    if code_ok:
        c, s, _ = sh([str(BASE / 'native/areas/voxc'), *STRICT, *[f'{m}.cmx' for m in CODE], 'run.ml', '-o', 'changed'], d)
        out['links'] = c == 0; c and log.write(s[:2000])
        if c == 0 and tests:
            for t in ('examples', 'effects', 'runner_test'):
                c, s, took = sh(['/opt/homebrew/bin/python3', '-I', '-B', str(VT / f'{t}.py'), str(d / 'changed')], d, 1500, {'FIRST': '1'}); out[t] = c; log.write(f'== {t} {took:.0f} s\n{s[-1500:]}\n')
                if c and not go_on: break
    log.close(); return out
if __name__ == '__main__':
    sys.path.insert(0, str(HERE)); MC = importlib.import_module('my_changes'); C = {c[0]: c for c in MC.CH}
    for n in map(int, sys.argv[2:]):
        _, kind, what, edits = C[n]; a = time.time(); r = drive(edits, f'c{n}', words=bool(os.environ.get('WORDS')), extra=MC.LAWS.get(n), tests=not os.environ.get('NOTESTS')); print(json.dumps([n, kind, what[:70], r, round(time.time() - a)]), flush=True)
