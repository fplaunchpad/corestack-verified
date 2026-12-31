"""Runs on the test machine, in the folder of the repository.
lx.py record PROOF            the calls of the compiler in build.sh, and a clean copy of the built files
lx.py select PROOF JOBS       takes the places of the list, by the rule of protocol.md
lx.py ask PROOF               the questions
lx.py run PROOF JOBS [NAME]   a, b and d for each change"""
import collections, concurrent.futures as cf, fcntl, hashlib, json, os, pathlib, re, shutil, signal, subprocess, sys, tempfile, time
ROOT = pathlib.Path(__file__).resolve().parents[2]; NATIVE = ROOT / 'native'; HERE = NATIVE / 'code_only'; TMP = pathlib.Path('/tmp'); PY = sys.executable
REAL = str(ROOT / '.tools/vox/_install/bin/ocamlopt'); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
WRITTEN = {'contract.ml', 'words.ml', 'letters.ml', 'premises.ml', 'completions_contract.ml'}
KINDS = 'strict more less swap turn unguard always drop andor sign skip start refuse field loop raise'.split()
STOP = "external stop_here : exn -> 'a @@ total = \"%raise\"\n"
clean = lambda p: TMP / 'clean' / p
def record(p):
    d = TMP / 'rec' / p; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); log = d / 'log'
    w = d / 'ocamlopt'; w.write_text(f'#!/bin/bash\n{{ printf "%s\\0" "$PWD" "$@"; printf "\\n"; }} >> {log}\nexec {REAL} "$@"\n'); w.chmod(0o755)
    env = os.environ | {'VOX': str(w), 'OTHER_VOX': '1', 'ONLY': 'proof'}
    c = subprocess.run(['/bin/bash', str(NATIVE / p / 'build.sh')], capture_output=True, text=True, env=env, cwd=NATIVE)
    if c.returncode: sys.exit(p + ' does not build: ' + (c.stdout + c.stderr)[-1500:])
    calls = []
    for l in log.read_bytes().decode().split('\0\n'):
        if l: cwd, *a = l.split('\0'); calls.append([cwd, a])
    out = str(NATIVE / 'build' / p); proof = []; link = []
    for cwd, a in calls:
        ml = [x for x in a if x.endswith('.ml')]
        if not cwd.startswith(out) or cwd.endswith('/alone') or not ('-c' in a or '-pack' in a or '-o' in a): continue
        if '-o' in a and '-pack' not in a: link.append([cwd, a]); continue
        proof.append([cwd, a])
    last = max(n for n, (c, a) in enumerate(proof) if any(x in WRITTEN for x in a)); proof = proof[:last + 1]
    if p != 'completions':
        files = (NATIVE / p / 'order.txt').read_text().split()
        if p in ('spei', 'pattern_engine'): files = files[:files.index('watershed_texts/text_laws')]
        ext = proof[0][1][:4]; strict = ['-O3', '-w', '+228-222-226' if p == 'places' else '+228-222', '-warn-error', '+228']
        link = [[out, [*ext, *strict, *[f.split('/')[-1] + '.cmx' for f in files], 'run.ml', '-o', p]]]
    shutil.copytree(NATIVE / 'build' / p, clean(p), dirs_exist_ok=True)
    if p != 'completions': shutil.copy2(NATIVE / p / 'run.ml', clean(p))
    json.dump({'proof': proof, 'link': link}, open(d / 'calls.json', 'w'), indent=0)
    print(p, len(proof), 'calls,', len(link), 'to link')
def calls(p): c = json.load(open(TMP / 'rec' / p / 'calls.json')); return c['proof'], c['link']
def where(p, file):
    "The folder below the build in which this file of the repository is compiled."
    text = (NATIVE / f'{file}.ml').read_text(); base = file.split('/')[-1] + '.ml'
    hits = [f for f in clean(p).rglob(base) if f.read_text() == text]; assert len(hits) == 1, (file, hits); return hits[0].relative_to(clean(p))
def call(p, d, c, unproved=False, more=()):
    cwd, a = c; cwd = cwd.replace(str(NATIVE / 'build' / p), str(d)); a = list(a)
    if unproved:
        b = []; k = 0
        while k < len(a):
            if a[k] in ('-w', '-warn-error'): k += 2; continue
            b.append(a[k]); k += 1
        a = [*b[:4], '-smt-assume-verified', '-w', '-a', *b[4:]]
    a = [*a[:4], *more, *a[4:]]
    r = subprocess.run([REAL, *a], cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, text=True); return r.returncode, r.stdout + r.stderr
def first(cs, rel, p):
    d = str(NATIVE / 'build' / p / rel.parent) if str(rel.parent) != '.' else str(NATIVE / 'build' / p)
    return next(n for n, (cwd, a) in enumerate(cs) if cwd == d and rel.name in a)
TOTAL = re.compile(r'expected to be total|cannot be total|is partial\b')
GAVE = re.compile(r'timed out|resource limit|unknown|canceled|cancelled|budget', re.I)
def changed(p, x, new, stop=False):
    s = (NATIVE / f'{x["file"]}.ml').read_text(); assert s[x['start']:x['end']] == x['old']
    return (STOP if stop else '') + s[:x['start']] + new + s[x['end']:]
def text_of(x, stop):
    if x['kind'] == 'raise': return '(stop_here Stdlib.Exit)' if stop else '(Stdlib.raise Stdlib.Exit)'
    if x['kind'] == 'loop' and stop: return '(stop_here Stdlib.Exit)'
    return x['text']
def copy_clean(p, tag): d = TMP / 'w' / f'{p}_{tag}'; shutil.rmtree(d, ignore_errors=True); shutil.copytree(clean(p), d); return d
def types(p, d, rel, x, text):
    "None, or the fault; and whether the file is refused as not total."
    proof, link = calls(p); cs = proof if x['part'] == 'code' else link; k = first(cs, rel, p); f = d / rel; keep = f.read_text()
    def one(stop): f.write_text(changed(p, {**x, 'text': text}, text_of({**x, 'text': text}, stop), stop)); return call(p, d, cs[k], True)
    try:
        c, said = one(False)
        if c == 0: return None, False
        if TOTAL.search(said):
            if x['kind'] in ('raise', 'loop'): c2, said2 = one(True); return (None if c2 == 0 else said2), True
            return None, True
        return said, False
    finally: f.write_text(keep)
def select(p, jobs):
    P = json.load(open(HERE / 'places' / f'{p}.json')); aside = []; tried = {}
    def at(part, kind):
        l = [x | {'part': part} for x in P[part] if x['kind'] == kind]; n = len(l); taken = {}; faults = []
        if not n: return [], []
        d = copy_clean(p, f'sel_{part}_{kind}')
        def look(i):
            if i in tried_here: return tried_here[i]
            x = l[i]; rel = where(p, x['file']); why = ''
            for t in x['new']:
                why, total = types(p, d, rel, x, t)
                if why is None: tried_here[i] = {**x, 'text': t, 'total': total}; return tried_here[i]
            tried_here[i] = None; faults.append({**x, 'why': re.sub(r'\s+', ' ', why[why.find('Error'):])[:160]}); return None
        tried_here = {}
        for position, order in ((('first', range(n)), ('middle', range(n // 2, n)), ('last', range(n - 1, -1, -1))) if part == 'code' else (('middle', range(n // 2, n)),)):
            bad = 0
            for i in order:
                if i in taken: continue
                if look(i): taken[i] = position; break
                bad += 1
                if bad == 12: break
        shutil.rmtree(d); return [{**tried_here[i], 'position': q, 'place': i, 'of': n} for i, q in taken.items()], faults
    work = [(a, k) for a in ('code', 'outside') for k in KINDS]
    with cf.ThreadPoolExecutor(jobs) as pool: got = list(pool.map(lambda w: at(*w), work))
    out = []; faults = [f for _, l in got for f in l]
    for (part, kind), (l, _) in zip(work, got):
        for x in l: out.append({**x, 'proof': p, 'name': f'{p}.{"" if part == "code" else "out."}{kind}.{x["position"]}'})
    (HERE / 'picked').mkdir(exist_ok=True); json.dump({'picked': out, 'aside': faults}, open(TMP / f'picked_{p}.json', 'w'), indent=0, ensure_ascii=False)
    print(p, sum(x['part'] == 'code' for x in out), 'in the code,', sum(x['part'] != 'code' for x in out), 'outside,', len(faults), 'put aside')
if __name__ == '__main__':
    todo, p, *rest = sys.argv[1:]
    if todo == 'record': record(p)
    elif todo == 'select': select(p, int(rest[0]))
    else:
        import lx2; getattr(lx2, todo)(p, *rest)
