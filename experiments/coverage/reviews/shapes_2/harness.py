"""harness.py NUMBER...: plants a change of changes.py in a copy of the build and says what stops it. Files that a change cannot reach are links to the unchanged build.
a, b in the definition: the quick code is passed over (as if it had the same change), the laws, the contract and words.ml have to hold.
b: also run, all proofs passed over and the definition itself in the place of the quick code, by examples.py, model.py's questions and the reference.
c: every proof. r: the program is linked and runner_test.py is run on it."""
import os, pathlib, re, shutil, subprocess, sys, importlib.util, time, json
sys.dont_write_bytecode = True
O = pathlib.Path(__file__).resolve().parent; B = O / 'base/native/build/shapes'; H = O / 'base/native/shapes'; VOXC = O / 'base/native/areas/voxc'
sys.path.insert(0, str(O)); import changes
FILES = [f.split('/')[-1] for f in (H / 'order.txt').read_text().split()]; ALL = FILES + ['contract', 'words']; CODE = ['scan', 'quick_area', 'quick_meet', 'quick_near', 'quick_pixels', 'quick_groups', 'quick', 'program']
TEXT = {m: (B / f'{m}.ml').read_text() for m in ALL}
NEEDS = {m: {n for n in ALL if n != m and re.search(r'\b' + n.capitalize() + r'\b', TEXT[m])} for m in ALL}
PASS = ['-smt-assume-verified', '-w', '-a']; STRICT = ['-w', '+228-222', '-warn-error', '+228']
def folder(n):
    d = O / 'work' / n; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); return d
def again(files):
    found = set(files)
    while more := {m for m in ALL if NEEDS[m] & found} - found: found |= more
    return [m for m in ALL if m in found]
def fill(d, n, extra=()):
    """The texts, and links to compiled files that stay right."""
    edits = [(f[:-3], a, b) for f, a, b in changes.E[n][1]] if n else []; texts = {}
    for m, a, b in [*edits, *extra]:
        t = texts.get(m, TEXT.get(m) or (H / f'{m}.ml').read_text()); assert t.count(a) == 1, (n, m, t.count(a), a[:60]); texts[m] = t.replace(a, b)
    l = again(texts)
    for m in ALL + ['run']:
        for e in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = B / f'{m}.{e}'
            if f.exists() and (m not in l or e in ('ml', 'mli')) and not (m in texts and e == 'ml'): (d / f.name).symlink_to(f)
    if 'run' not in texts and not (d / 'run.ml').exists(): shutil.copy(H / 'run.ml', d)
    for m, t in texts.items(): (d / f'{m}.ml').write_text(t)
    return l
def comp(d, l, past=()):
    """The first file that does not pass, and the others after it that do not either when it is passed over."""
    bad = []
    for m in l:
        r = subprocess.run([VOXC, '-O3', *(PASS if m in past else STRICT), '-c', f'{m}.ml'], cwd=d, capture_output=True, text=True)
        if r.returncode:
            e = r.stderr; i = e.find('Error'); line = (re.findall(r'line[s]? (\d+)', e[:i]) or ['?'])[-1]
            name = '?'
            if line != '?': name = ([x[1] for q in (d / f'{m}.ml').read_text().split('\n')[:int(line)] if (x := re.match(r'(?:let|and)(?:\[@def[^\]]*\])? (?:rec )?\(?(\w+)', q))] or ['?'])[-1]
            bad.append((m, name, e[i:].split('\n')[0][:110]))
            r = subprocess.run([VOXC, '-O3', *PASS, '-c', f'{m}.ml'], cwd=d, capture_output=True, text=True)
            if r.returncode: bad.append((m, 'does not compile at all', r.stderr[-150:])); break
            if len(bad) > 12: break
    return bad
def link(d):
    r = subprocess.run([VOXC, '-O3', *PASS, *[f'{m}.cmx' for m in FILES[:FILES.index('program') + 1]], 'run.ml', '-o', 'shapes'], cwd=d, capture_output=True, text=True); assert r.returncode == 0, r.stderr[-400:]
    return d / 'shapes'
def slow():
    t = (H / 'breaks.py').read_text(); i = t.index('SLOW = ['); j = t.index('ALIKE = {'); g = {}; exec(t[i:j], g); return [e[:3] for e in g['SLOW']]
def alike(n, extra=()):
    d = folder(n + '_run'); l = fill(d, n, [*slow(), *extra]); need = FILES[:FILES.index('program') + 1]; bad = comp(d, [m for m in l if m in need], ALL); assert not bad, bad; return link(d)
def tests(p):
    env = os.environ | {'PYTHONDONTWRITEBYTECODE': '1', 'TMPDIR': str(O / 'tmp')}
    r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', H / 'examples.py', p], capture_output=True, text=True, env=env); out = {'examples': (r.returncode, r.stdout.strip().split('\n')[0][:160])}
    r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', O / 'compare.py', p], capture_output=True, text=True, env=env); out['model and reference'] = (r.returncode, (r.stdout.strip() + r.stderr[-200:])[:300]); return out
if __name__ == '__main__':
    log = O / 'results.jsonl'
    for n in sys.argv[1:]:
        while os.getloadavg()[0] > 11: time.sleep(20)
        res = {'n': n, 'what': changes.E[n][0]}; t = time.time()
        if n[0] in 'abc':
            d = folder(n); l = fill(d, n); past = CODE if n[0] in 'ab' and any(f not in ('plain.ml', 'plain_maps.ml', 'plain_lists.ml') for f, *_ in changes.E[n][1]) else (); res['proofs'] = comp(d, l, past); shutil.rmtree(d)
        if n[0] == 'b' or n[0] == 'a' : 
            if any(f not in ('plain.ml', 'plain_maps.ml', 'plain_lists.ml') for f, *_ in changes.E[n][1]):
                p = alike(n)
                if n[0] == 'b': res['tests'] = tests(p)
                keep = O / 'bins'; keep.mkdir(exist_ok=True); shutil.move(p, keep / n); shutil.rmtree(p.parent)
        if n[0] == 'c':
            d = folder(n); l = fill(d, n); need = FILES[:FILES.index('program') + 1]; comp(d, [m for m in l if m in need], ALL); p = link(d); (O / 'bins').mkdir(exist_ok=True); shutil.move(p, O / 'bins' / n); shutil.rmtree(d)
        if n[0] == 'r':
            d = folder(n); fill(d, n); p = link(d); (O / 'bins').mkdir(exist_ok=True); shutil.move(p, O / 'bins' / n); shutil.rmtree(d)
        res['s'] = round(time.time() - t); log.open('a').write(json.dumps(res) + '\n'); print(json.dumps(res)[:900], flush=True)
