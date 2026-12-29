"""Runs changes of native/image_areas on copies of its compiled files. harness.py base | run ID ... ; ROOT is the copy of the tag."""
import os, pathlib, re, shutil, subprocess, sys, time, json
O = pathlib.Path(__file__).resolve().parent; B = O / 'base/native'; A = B / 'image_areas'
VOX = __import__('os').environ['REPO']+'/.tools/vox'; ENV = dict(os.environ, VOX=VOX + '/_install/bin/ocamlopt', PYTHONDONTWRITEBYTECODE='1', TMPDIR=str(O / 'tmp'))
ORDER = (A / 'order.txt').read_text().split(); STRICT = '-O3 -w +228-222-226 -warn-error +228'.split()
def heredoc(sh, name): return re.search(r"cat > build/image_areas/" + name + r" <<'END'\n(.*?)\nEND\n", sh, re.S)[1] + '\n'
def texts():
    t = {}
    for m in ORDER:
        b = m.split('/')[-1]
        if m.startswith('vox/'): continue
        t[b + '.ml'] = (B / (m + '.ml') if '/' in m else A / (m + '.ml')).read_text()
    for x in ('run.ml', 'model.py', 'examples.py', 'effects.py', 'runner_test.py'): t[x] = (A / x).read_text()
    sh = (A / 'build.sh').read_text(); t['contract.ml'] = heredoc(sh, 'contract.ml'); t['words.ml'] = heredoc(sh, 'words.ml'); return t
def comp(d, m):
    b = m.split('/')[-1]; v = str(B / 'areas/voxc')
    if m.startswith('vox/'): c = [v, '-O3', '-w', '-228', '-c', b + '.mli', b + '.ml']
    elif '/' in m and not m.startswith('sites/'): c = [v, '-O3', '-w', '-222-228', '-c', b + '.ml']
    else: c = [v, *STRICT, '-c', b + '.ml']
    r = subprocess.run(c, cwd=d, env=ENV, capture_output=True, text=True, stdin=subprocess.DEVNULL); return r.returncode, r.stdout + r.stderr
def marks(d):
    sh = (A / 'build.sh').read_text(); own = [m.split('/')[-1] + '.ml' for m in ORDER if m.startswith('sites/') or '/' not in m]; shared = [m.split('/')[-1] + '.ml' for m in ORDER if m.split('/')[0] in ('library', 'zones')]
    d1 = [x + '.ml' for x in 'number_spec pixel_spec text_plain file_spec group_spec ring_spec asked_spec made_spec answer_spec plain plain_groups plain_rings plain_made plain_answer'.split()]
    d2 = [x + '.ml' for x in 'list_laws tally_laws layout_laws circle_laws heart_laws series_laws both_laws together_laws'.split()]
    r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', str(A / 'marks.py'), *own, 'contract.ml', 'words.ml', '--', *shared, '--', 'words.ml', '--', *d1, '--', *d2], cwd=d, env=ENV, capture_output=True, text=True); return r.returncode, r.stdout + r.stderr
def link(d):
    c = []
    for m in ORDER:
        c.append(m.split('/')[-1] + '.cmx')
        if m == 'program': break
    r = subprocess.run([str(B / 'areas/voxc'), *STRICT, *c, 'run.ml', '-o', 'image_areas'], cwd=d, env=ENV, capture_output=True, text=True); return r.returncode, r.stdout + r.stderr
def said(s): 
    l = [x for x in s.split('\n') if x.strip()]; return ' | '.join(l[:6])[:600]
def build(d, first, stop=True, log=print):
    """Compiles from place [first] on. Gives the list of files that do not pass."""
    bad = []
    for m in ORDER[first:] + ['contract', 'words']:
        t = time.time(); r, s = comp(d, m)
        if first == 0: log(f'{m} {time.time() - t:.1f}')
        if r: bad.append((m.split('/')[-1], said(s))); break
    return bad
if __name__ == '__main__' and sys.argv[1] == 'base':
    d = O / 'good'; d.mkdir(exist_ok=True)
    for m in ORDER:
        if m.startswith('vox/'):
            for e in ('.ml', '.mli'): shutil.copy(f'{VOX}/verification/library/{m[4:]}{e}', d)
    for n, x in texts().items(): (d / n).write_text(x)
    print(build(d, 0)); print(marks(d)); print(link(d))
    r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', 'examples.py', './image_areas'], cwd=d, capture_output=True, text=True, env=ENV); print(r.returncode, r.stdout[-300:], r.stderr[-300:])
TOKEN = re.compile(r"(?:[A-Z]\w*\.)+(?=[A-Za-z_])")
def words_patch(text, old, new, n):
    """In words.ml: OLD without modules. Bigint, Iarray and Vox_iarray keep theirs."""
    keep = ('Bigint.', 'Iarray.', 'Vox_iarray.'); plain, at, i = [], [], 0
    while i < len(text):
        m = TOKEN.match(text, i) if (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in '_.')) else None
        if m and m[0] not in keep: i = m.end(); continue
        plain.append(text[i]); at.append(i); i += 1
    flat = ''.join(plain); names = {}
    for m in re.finditer(r"((?:[A-Z]\w*\.)+)(\w+)", text):
        if m[1] not in keep: names.setdefault(m[2], m[1])
    spots = [m.start() for m in re.finditer(re.escape(old), flat)]; assert len(spots) == n, (old, len(spots))
    for s in reversed(spots):
        a, e = at[s], at[s + len(old) - 1] + 1
        m = re.search(r"(?:[A-Z]\w*\.)+$", text[:a]); a = m.start() if m and m[0] not in keep else a
        own = dict(names); own.update({m[2]: m[1] for m in re.finditer(r"((?:[A-Z]\w*\.)+)(\w+)", text[a:e]) if m[1] not in keep}); seen = set(re.findall(r"(?<![\w.])([a-z_]\w*)", text[a:e]))
        fresh = re.sub(r"(?<![\w.'])([a-zA-Z_]\w*)", lambda m: own[m[1]] + m[1] if m[1] in own and m[1] not in seen and not m[1] in ('let', 'in', 'if', 'then', 'else', 'not', 'v', 's', 'c', 'n', 'b', 't', 'q', 'k') else m[1], new)
        text = text[:a] + fresh + text[e:]
    return text
def changed(patches):
    t = texts(); t0 = dict(t)
    for f, old, new, n in patches:
        if f == 'words.ml': t[f] = words_patch(t[f], old, new, n); continue
        assert t[f].count(old) == n, (f, old, t[f].count(old)); t[f] = t[f].replace(old, new)
    return {f: x for f, x in t.items() if x != t0[f]}
def one(k, keep=False):
    from changes import C
    number, group, what, patches = C[k - 1]; files = changed(patches); d = O / f'work{k}'; shutil.rmtree(d, ignore_errors=True); subprocess.run(['cp', '-cR', str(O / 'good'), str(d)], check=True)
    for f, x in files.items(): (d / f).write_text(x)
    place = {m.split('/')[-1] + '.ml': i for i, m in enumerate(ORDER)}; first = min([place[f] for f in files if f in place] or [len(ORDER)])
    bad = build(d, first); res = dict(k=k, group=group, what=what, proof=bad)
    if not bad: r, s = marks(d); res['marks'] = None if r == 0 else said(s)
    if not bad:
        r, s = link(d); assert r == 0, s
        r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', 'examples.py', './image_areas'], cwd=d, capture_output=True, text=True, env=ENV); res['examples'] = [r.returncode, r.stdout[-700:], r.stderr[-300:]]
    else: shutil.rmtree(d)
    (O / 'results').mkdir(exist_ok=True); (O / f'results/{k}.json').write_text(json.dumps(res, indent=1)); print(json.dumps(res)[:900], flush=True)
if __name__ == '__main__' and sys.argv[1] == 'run':
    for k in map(int, sys.argv[2:]):
        try: one(k)
        except Exception as e: print(k, 'NOT RUN', repr(e)[:500], flush=True)
if __name__ == '__main__' and sys.argv[1] == 'check':
    from changes import C
    for c in C:
        try: changed(c[3])
        except AssertionError as e: print(c[0], c[2], e)
    print(len(C))
