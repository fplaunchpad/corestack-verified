"""The questions, and the four things that are recorded for each change. See lx.py and protocol.md."""
import hashlib, json, os, pathlib, re, shutil, signal, subprocess, sys, threading, time, concurrent.futures as cf
from lx import *
SEEDS = range(8101, 8109); COUNT = {'farm_water': 2000, 'places': 200, 'spei': 1000, 'pattern_engine': 1250, 'completions': 300}
TESTS = {'farm_water': ['examples', 'effects', 'runner_test'], 'places': ['examples', 'effects', 'runner_test'], 'spei': ['examples', 'effects', 'runner_test', 'long_lines'], 'pattern_engine': ['examples', 'effects', 'runner_test', 'against_reference'], 'completions': ['edges']}
LINES = 4000; big = threading.Semaphore(3)
def go(cmd, limit, cwd=None, inp=None, env=None):
    "Exit code (None: no end in the time allowed), what it prints, and errors. The whole group is ended."
    cmd = ['/bin/bash', '-c', 'ulimit -v 8000000; exec "$@"', 'limited', *cmd]   # 8 GB of memory for a program and all that it starts
    p = subprocess.Popen([str(c) for c in cmd], stdin=subprocess.PIPE if inp is not None else subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd, start_new_session=True, env=env)
    try: o, e = p.communicate(inp, timeout=limit); return p.returncode, o, e
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL); p.communicate(); return None, b'', b''
def ask(p):
    base = TMP / 'ask' / p; shutil.rmtree(base, ignore_errors=True); real = (clean(p) / ('run' if p == 'completions' else p))
    if p != 'completions':
        c, l = calls(p); r = call(p, clean(p), l[0], True); assert r[0] == 0, r
    def catch(kind, n, tests):
        root = base / f'{kind}{n}'; got = root / 'got'; got.mkdir(parents=True); (root / 'native/build' / p).mkdir(parents=True)
        shutil.copytree(NATIVE / p, root / 'native' / p); shutil.copytree(ROOT / 'reference', root / 'reference'); prog = root / 'native/build' / p / ('run' if p == 'completions' else p)
        prog.write_text(f'#!/bin/bash\nf=$(mktemp {got}/XXXXXXXXXX)\n' + (f'tee $f.in | {real} "$@"\n' if p == 'completions' else f'cp -- "${{@: -2:1}}" $f.in 2>/dev/null; [ $# = 3 ] && mv $f.in $f.maps; exec {real} "$@"\n')); prog.chmod(0o755)
        for t in tests:
            t0 = time.time(); c, o, e = go([PY, '-I', root / 'native' / p / f'{t[0]}.py', *t[1:]] if t[0] != 'against_reference' or p != 'x' else [], 3600)
            if t[0] == 'against_reference' and c != 0 or c is None: print(p, t, c, o.decode()[-300:], e.decode()[-500:], flush=True)
            else: print(p, t[0], t[1:], 'ended', c, round(time.time() - t0), 's', flush=True)
        return kind, got
    jobs = [('fresh', s, [('against_reference', str(s), str(COUNT[p]))]) for s in SEEDS]
    if p != 'completions': jobs.append(('build', 0, [(t, str(base / 'build0/native/build' / p / p)) for t in ('examples', 'effects')]))
    with cf.ThreadPoolExecutor(9) as pool: got = list(pool.map(lambda j: catch(*j), jobs))
    for kind in ('fresh', 'build'):
        to = base / kind; to.mkdir(); seen = set(); lines = []; n = 0
        for k, g in got:
            if k != kind: continue
            for f in sorted(g.iterdir()):
                if f.suffix not in ('.in', '.maps'): continue
                b = f.read_bytes(); h = hashlib.sha256(f.suffix.encode() + b).digest()
                if h in seen or len(b) > 3_000_000 and p == 'places': continue
                seen.add(h)
                if p != 'places' and f.suffix == '.in' and b.endswith(b'\n'):
                    for l in b.split(b'\n')[:-1]:
                        if l not in seen: seen.add(l); lines.append(l)
                else: shutil.copy2(f, to / f'q{n}{f.suffix}'); n += 1
        for k in range(0, len(lines), LINES): (to / f'l{k // LINES}.lines').write_bytes(b''.join(l + b'\n' for l in lines[k:k + LINES]))
        print(p, kind, len(lines), 'lines,', n, 'files', flush=True)
    for d in base.iterdir():
        if d.name not in ('fresh', 'build'): shutil.rmtree(d)
    settle(p)
SIZE = {'spei': 40, 'pattern_engine': 1000, 'completions': 500}; MOST = {'spei': 6000}
def settle(p):
    "The questions in files of a fixed number of lines, and the answers of the unchanged program with the time that each file took."
    base = TMP / 'ask' / p; real = clean(p) / ('run' if p == 'completions' else p); n = SIZE.get(p, LINES)
    for kind in ('fresh', 'build'):
        fs = sorted((base / kind).glob('l*.lines'), key=lambda f: int(f.stem[1:])); lines = [l for f in fs for l in f.read_bytes().split(b'\n')[:-1]]
        for f in fs: f.unlink()
        if kind == 'fresh' and p in MOST: lines = lines[::max(1, len(lines) // MOST[p])][:MOST[p]]
        for k in range(0, len(lines), n): (base / kind / f'l{k // n}.lines').write_bytes(b''.join(l + b'\n' for l in lines[k:k + n]))
        print(p, kind, len(lines), 'lines asked', flush=True)
    right = {}; t0 = time.time(); os.makedirs(TMP / 'w' / f'right_{p}', exist_ok=True)
    def one(f): t = time.time(); a = answer(p, real, f, 900, TMP / 'w' / f'right_{p}' / f.name); return a, time.time() - t
    with cf.ThreadPoolExecutor(12) as pool:
        fs = sorted(f for f in base.rglob('*') if f.is_file())
        for f, (a, t) in zip(fs, pool.map(one, fs)): right[str(f)] = (a, t); assert a[0] == 0 or f.suffix == '.maps' or f.parent.name == 'build', (f, a[0], a[1])
    import pickle; pickle.dump(right, open(TMP / 'ask' / f'{p}.pickle', 'wb')); print(p, 'answered in', round(time.time() - t0), 's, all files one after the other', round(sum(t for _, t in right.values())), 's', flush=True)
def answer(p, prog, f, limit, out):
    "Exit code, what is printed, and the bytes given out."
    if p == 'completions': c, o, _ = go([prog], limit, inp=f.read_bytes()); return c, b'', o
    out.unlink(missing_ok=True); c, o, _ = go([prog, *(['maps'] if f.suffix == '.maps' else []), f, out], limit)
    b = out.read_bytes() if out.exists() else None; out.unlink(missing_ok=True); return c, o, b
def differs(p, prog, d):
    """A question on which the program answers otherwise: (where from, the question, the right answer, the changed one), or None and how many were asked."""
    import pickle
    right = pickle.load(open(TMP / 'ask' / f'{p}.pickle', 'rb')); real = clean(p) / ('run' if p == 'completions' else p); asked = 0; tmp = d / 'try'; tmp.mkdir(exist_ok=True)
    def both(b, suffix):
        f = tmp / f'one{suffix}'; f.write_bytes(b); t = time.time(); r = answer(p, real, f, 600, tmp / 'r'); return r, answer(p, prog, f, 10 + 8 * (time.time() - t), tmp / 'c')
    for kind in ('fresh', 'build'):
        found = []
        for f in sorted((TMP / 'ask' / p / kind).iterdir(), key=lambda f: (f.suffix != '.lines', f.stat().st_size if f.suffix != '.lines' else int(f.stem[1:]))):
            want, t = right[str(f)]; got = answer(p, prog, f, 10 + 8 * t, tmp / 'o')
            b = f.read_bytes(); L = b.split(b'\n')[:-1] if f.suffix == '.lines' else []; asked += len(L) or 1
            if got == want: continue
            if f.suffix != '.lines': found.append((b, f.suffix, want, got))
            else:
                w = (want[2] or b'').split(b'\n'); g = (got[2] or b'').split(b'\n')
                if got[:2] == want[:2] and len(w) == len(g):
                    for l in sorted((l for l, x, y in zip(L, w, g) if x != y), key=len)[:3]:
                        r, c = both(l + b'\n', '.in')
                        if r != c: found.append((l + b'\n', '.in', r, c)); break
                if not found:   # it ended, or never ended, somewhere in these lines
                    while len(L) > 1:
                        h = L[:len(L) // 2]; r, c = both(b''.join(l + b'\n' for l in h), '.in')
                        if r != c: L = h; continue
                        h = L[len(L) // 2:]; r, c = both(b''.join(l + b'\n' for l in h), '.in')
                        if r != c: L = h; continue
                        break
                    b = b''.join(l + b'\n' for l in L); r, c = both(b, '.in'); found.append((b, '.in', r, c) if r != c else (f.read_bytes(), '.in', want, got))
            if len(found) >= 3 or f.suffix == '.lines' or found and found[-1][3][0] is None: break
        if found: return kind, min(found, key=lambda x: len(x[0])), asked
    return None, None, asked
def test(p, d, prog):
    "The first test program of the build that ends with an error, and what it says."
    if p == 'completions':
        c, o, e = go([d / 'edges'], 300); return ('edges', c, (o + e).decode(errors='replace')) if c != 0 else (None, 0, '')
    for t in TESTS[p]:
        a = [prog]; s = (HERE / 'places_slow' if (p, t) == ('places', 'runner_test') else NATIVE / p) / f'{t}.py'
        if t == 'against_reference':
            root = d / 'root'; shutil.copytree(NATIVE / p, root / 'native' / p); shutil.copytree(ROOT / 'reference' / p, root / 'reference' / p); (root / 'native/build' / p).mkdir(parents=True); shutil.copy2(prog, root / 'native/build' / p / p); a = ['4', '200']; s = root / 'native' / p / f'{t}.py'
        if t in ('runner_test', 'long_lines'):
            with big: c, o, e = go([PY, '-I', s, *a], 2400, env=os.environ | {'FIRST': '1'} | ({'TMPDIR': '/dev/shm'} if p == 'spei' else {}))   # spei makes a file of 2^50 bytes, which the disk of the test machine cannot hold; the file system in memory can
        else: c, o, e = go([PY, '-I', s, *a], 900)
        if c != 0: return t, c, (o + e).decode(errors='replace')
    return None, 0, ''
def prove(p, d, x, text, more=()):
    proof, link = calls(p); rel = where(p, x['file']); (d / rel).write_text(changed(p, x, text)); cs = (proof if x['part'] == 'code' else link); k = first(cs, rel, p)
    for n, c in enumerate(cs[k:]):
        r, said = call(p, d, c, more=more)
        if r:
            name = next((a for a in reversed(c[1]) if a.endswith('.ml')), '?'); at = said.find('Error'); m = re.search(r'File "([^"]+)", line (\d+)', said); line = said[said.rfind('File', 0, at):at] if at > 0 else ''
            return 'total' if TOTAL.search(said) else 'gave up' if GAVE.search(said[at:at + 200]) and 'counterexample' not in said[at:at + 200] else 'refused', name, re.sub(r'\s+', ' ', line.split('\n')[0])[:90], re.sub(r'\s+', ' ', said[at:])[:300]
    return 'accepted', '', '', ''
def build(p, d, x):
    proof, link = calls(p); rel = where(p, x['file']); linked = {a for _, c in link for a in c}
    for stop in (False, True):
        (d / rel).write_text(changed(p, x, text_of(x, stop), stop)); good = True
        for c in (proof[first(proof, rel, p):] if x['part'] == 'code' else []) + link:
            names = [a for a in c[1] if a.endswith('.ml')]
            if '-o' not in c[1] and str(rel.parent) == '.' and names and c[0] == str(NATIVE / 'build' / p) and names[-1][:-3] + '.cmx' not in linked: continue
            if names and names[-1] in WRITTEN: continue
            r, said = call(p, d, c, True)
            if r: good = False; break
        if good: return stop, ''
        if x['kind'] not in ('raise', 'loop'): break
    return None, re.sub(r'\s+', ' ', said[said.find('Error'):])[:300]
def one(p, x):
    to = TMP / 'out' / p / f'{x["name"]}.json'
    if to.exists(): return json.load(open(to))
    y = {**x}; t0 = time.time(); d = copy_clean(p, x['name'] + '_a'); y['proof_says'], y['stopped_in'], y['at'], y['said'] = prove(p, d, x, text_of(x, False)); y['proof_s'] = round(time.time() - t0); shutil.rmtree(d)
    d = copy_clean(p, x['name'] + '_b'); prog = d / ('run' if p == 'completions' else p); stop, why = build(p, d, x); y['built'] = 'no: ' + why if stop is None else 'with a stop' if stop else 'as it is'
    if stop is not None:
        t0 = time.time(); kind, q, n = differs(p, prog, d); y['asked'] = n; y['differs'] = kind or 'no'; y['ask_s'] = round(time.time() - t0)
        if kind:
            b, suffix, want, got = q; (TMP / 'out' / p / 'questions').mkdir(exist_ok=True); (TMP / 'out' / p / 'questions' / (x['name'] + suffix)).write_bytes(b)
            show = lambda a: ('no end' if a[0] is None else f'ends with {a[0]}' if a[0] else '') + (' prints ' + a[1].decode(errors='replace').strip()[:60] if a[1] not in (b'done\n', b'') else '') + (' gives ' + (a[2].hex() if suffix == '.maps' else a[2].decode(errors='replace')) if a[2] is not None else '')
            i, j = show(want), show(got); y['right'] = i[:4000]; y['wrong'] = j[:4000]; y['question_bytes'] = len(b)
        t0 = time.time(); y['test'], y['test_code'], s = test(p, d, prog); y['test_says'] = s[:300] if s else ''; y['test_s'] = round(time.time() - t0)
        if y['differs'] == 'no' and y['test']: y['test_says'] = s[:3000]
    shutil.rmtree(d); json.dump(y, open(to, 'w'), indent=0, ensure_ascii=False); return y
def run(p, jobs, name=''):
    (TMP / 'out' / p).mkdir(parents=True, exist_ok=True); work = [x for x in json.load(open(HERE / 'picked' / f'{p}.json'))['picked'] if name in x['name']]
    def safe(x):
        try: return one(p, x)
        except Exception as e: import traceback; return {**x, 'proof_says': 'FAULT ' + traceback.format_exc()[-600:]}
    with cf.ThreadPoolExecutor(int(jobs)) as pool:
        for y in pool.map(safe, work): print(y['name'], '|', y['proof_says'], y.get('stopped_in'), y.get('proof_s'), 's |', y.get('built'), '|', y.get('differs'), y.get('ask_s'), 's | test', y.get('test'), y.get('test_s'), 's', flush=True)
def again(p, name=''):
    "Alone, with ten times the time and no limit of resources, where the solver gave up."
    for f in sorted((TMP / 'out' / p).glob('*.json')):
        y = json.load(open(f))
        if y['proof_says'] == 'gave up' and name in y['name']:
            d = copy_clean(p, y['name'] + '_g'); t0 = time.time(); y['first_said'] = y['said']; y['proof_says'], y['stopped_in'], y['at'], y['said'] = prove(p, d, y, text_of(y, False), ('-smt-timeout', '600000', '-smt-resource-limit', '0', '-smt-budget', '0'))
            y['again'] = f'{round(time.time() - t0)} s'; shutil.rmtree(d); json.dump(y, open(f, 'w'), indent=0, ensure_ascii=False); print(y['name'], y['proof_says'], y['stopped_in'], y['said'][:150], flush=True)
def control(p):
    d = copy_clean(p, 'control'); prog = d / ('run' if p == 'completions' else p); proof, link = calls(p); t0 = time.time(); bad = 0
    for c in proof: r, s = call(p, d, c); bad += r != 0; r and print(s[:400])
    for c in link: r, s = call(p, d, c); bad += r != 0; r and print(s[:400])
    print(p, 'control: calls that fail', bad, round(time.time() - t0), 's', flush=True); t0 = time.time(); print(p, 'control: difference', differs(p, prog, d)[0], differs(p, prog, d)[2], 'asked', round(time.time() - t0) // 2, 's', flush=True)
    t0 = time.time(); print(p, 'control: tests', test(p, d, prog)[:2], round(time.time() - t0), 's', flush=True); shutil.rmtree(d)
def tests_again(p, jobs, only='runner_test'):
    "The tests once more for the changes whose tests ended in this program."
    fs = [f for f in sorted((TMP / 'out' / p).glob('*.json')) if json.load(open(f)).get('test') == only and 'File too large' in json.load(open(f))['test_says']]
    def one(f):
        x = json.load(open(f)); d = copy_clean(p, x['name'] + '_t'); build(p, d, x); t0 = time.time(); x['test'], x['test_code'], s = test(p, d, d / p); x['test_says'] = s[:3000]; x['test_s'] = round(time.time() - t0); shutil.rmtree(d); json.dump(x, open(f, 'w'), indent=0, ensure_ascii=False); return x
    with cf.ThreadPoolExecutor(int(jobs)) as pool:
        for x in pool.map(one, fs): print(x['name'], 'tests again', x['test'], x['test_code'], x['test_says'][:200], x['test_s'], 's', flush=True)
