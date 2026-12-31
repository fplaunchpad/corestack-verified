"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py month|slopes|crop [PART OF A NAME OR KIND]
The mistakes are in mistakes.py of the program.
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail. Where a faster way stands beside the definition, as in quick.ml of crop, a change
of the definition is held against the laws with that way put aside (PLAINLY), and a change of the faster way has to fail in its own file.
SAME: another way to write the same. All proofs hold.
MODEL: in model.py alone, which then stands for a mistake that is made in all texts. An answer of examples.py that was worked out by hand has to be another one.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format, which both share. All laws of one answer hold, or a law of the files HEART fails.
words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it. A change that is made in
words.ml and model.py too passes words.ml, and examples.py alone has to find it.
READER: as ALIKE, in words.ml and model.py too. All files hold but those with the laws on the whole answer, which are
READS and contract.ml. One of these laws has to refuse it with a counterexample. The line says
whether examples.py finds it as well.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
LEAN: in cosine_spec.ml or in the proofs of slopes/lean. lean/check.py has to refuse it. Mathlib has to be there: run slopes/lean/check.py keep first.
SAID: in the statements of slopes/lean, with proofs that fit. lean/check.py has to say that Lean reads something else than Said.txt.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as POOL says. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; PROGRAM = sys.argv[1] if sys.argv[1:2] in (['month'], ['slopes'], ['crop']) else sys.exit(__doc__.split('\n')[0]); built = native / 'build/image_chains_2' / PROGRAM; tests = here if PROGRAM == 'month' else here / PROGRAM; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
def compiled_as(f):
    """In_fits:image_fits/asked_spec is compiled as in_fits__Asked_spec, with the short names that in_fits.ml gives."""
    group, _, f = f.rpartition(':'); n = pathlib.Path(f).name; return f'{group[0].lower()}{group[1:]}__{n[0].upper()}{n[1:]}' if group else n
FILES = (here / PROGRAM / 'order.txt').read_text().split(); GROUPS = sorted({f'{g[0].lower()}{g[1:]}' for f in FILES if ':' in f for g in [f.split(':')[0]]}); ALL = [compiled_as(f) for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {compiled_as(f): (native / f"{f.rpartition(':')[2]}.ml" if '/' in f else here / PROGRAM / f'{f}.ml') for f in CHECKED} | {'run': here / PROGRAM / 'run.ml', 'model': tests / 'model.py'}; WRITTEN = ('contract', 'words', 'letters', 'premises')  # these four are in build.sh
SOURCE |= {m: built / f'{m}.ml' for m in WRITTEN}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
# A law that has a number or a choice of the definition in its text is changed along with it: every place where the text stands.
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
RUN = {'the last line is left out': of('run')('List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in', 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 9_000_000 then go later in'), 'a failure ends with 0': of('run')('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': of('run')('exit 1)', 'exit 3)'), 'OUT is opened first': of('run')("      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in"), 'OUT is not made shorter': of('run')('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': of('run')('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')}
D = 'native/image_chains_2/'; TESTS = {'month': [f'{x}.py' for x in ('examples', 'effects', 'runner_test', 'long_lines', 'against_reference', 'model', 'marks', 'breaks', 'month/mistakes')], 'slopes': [f'slopes/{x}.py' for x in ('examples', 'effects', 'model', 'mistakes', 'lean/check')], 'crop': [f'crop/{x}.py' for x in ('examples', 'effects', 'model', 'mistakes')]}[PROGRAM]
table = dict(here=here, of=of, law=law, D=D, LIBRARY=LIBRARY, LEAN={}); exec(compile((here / PROGRAM / 'mistakes.py').read_text(), 'mistakes.py', 'exec'), table)
HEART, BOTH, SAME, LOOSE, ALIKE, LEAN = (table[x] for x in ('HEART', 'BOTH', 'SAME', 'LOOSE', 'ALIKE', 'LEAN')); PLAINLY = table.get('PLAINLY', {}); MODEL = table.get('MODEL', {}); READER = table.get('READER', {}); READS = table.get('READS', ()); SAID = table.get('READ_BY_LEAN', {}); BUILD = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in TESTS} | table['BUILD']

def altered(name, changes):
    texts = {}
    for file, a, b, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, b)
    return texts
def folder(kind, name): d = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); return d
def copied(dir, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = ALL[first:]
    for g in GROUPS:
        for end in ('ml', 'cmi', 'cmx', 'o'): shutil.copy2(built / f'{g}.{end}', dir)
    for x in ALL:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            p = built / f'{x}.{end}'
            if p.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(p, dir)
    for x, t in texts.items():
        if x != 'model': (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files, *more):
    for x in files:
        group = x.partition('__')[0] if x.partition('__')[0] in GROUPS else None; put = ['-w', '-49', '-no-alias-deps', '-open', f'{group[0].upper()}{group[1:]}', '-o', f'{x}.cmx'] if group else []
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *put, *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
def compiled_on(dir, files, texts):
    """Where a file of PLAINLY is a faster way to the definition, a change of the definition alone fails there. Then the file is put aside: its plain form runs the definition
    itself, and what is behind it has to refuse the change. A change of the faster way itself has to fail in its own file."""
    r = compiled(dir, files)
    while r and r[0] in PLAINLY and r[0] not in texts and not gave_up(r[2]) and (dir / f'{r[0]}.ml').read_text() != PLAINLY[r[0]]: (dir / f'{r[0]}.ml').write_text(PLAINLY[r[0]]); r = compiled(dir, files[files.index(r[0]):])
    return r
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled_on(dir, again, texts); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(p in why for p in PROOF) and (x.endswith('_laws') or (x in PLAINLY and x in texts)), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{g}.cmx' for g in GROUPS], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')] if (dir / f'{x}.cmx').exists()], 'run.ml', '-o', f'image_chains_2_{PROGRAM}'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more, at=tests): return subprocess.run([sys.executable, '-I', '-B', at / f'{name}.py', dir, *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'}, timeout=3600)
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); everywhere = 'model' in texts; again = copied(dir, texts); r = compiled_on(dir, again, texts)
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and r[0] not in HEART: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', texts.get('words', TEXT['words'])); gone = [f'{x[0].upper()}{x[1:]}.' for x in ALL[ALL.index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words'])
    if everywhere and not r and not s:
        for x in WRITTEN: (dir / f'{x}.ml').write_text(texts.get(x, TEXT[x]))
        s = compiled(dir, WRITTEN)
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); (dir / 'examples.py').write_text((tests / 'examples.py').read_text().replace('here.parent', f'pathlib.Path({str(here)!r})')); (dir / 'model.py').write_text(texts.get('model', TEXT['model']).replace('pathlib.Path(__file__).resolve().parents[1]', f'pathlib.Path({str(native)!r})')); t = test(dir, 'examples', '0', at=dir) if not l.returncode else l
    if PROGRAM == 'slopes' and not l.returncode and not t.returncode and (to := widened(dir)): t = test(to, 'examples', '--wide', '0', at=dir)  # the way behind bounds that do not decide
    shutil.rmtree(dir)
    good = (s is None if everywhere else s is not None and any(p in s[2] for p in PROOF)) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else r[0] + ".ml fails"}, {'no equation' if s is None else f'{s[0]}.ml line {s[1]}'} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
def reader(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled_on(dir, [x for x in again if x not in READS], texts)
    for x in WRITTEN: (dir / f'{x}.ml').write_text(texts.get(x, TEXT[x]))
    whole = texts.get('words', TEXT['words']); (dir / 'words.ml').write_text('\n'.join(x for x in re.split(r'\n(?=let )', whole) if not any(f'{y[0].upper()}{y[1:]}.' in x for y in READS)) + '\n')  # without the words of READS, which are compiled behind it
    if r := r or compiled(dir, [x for x in WRITTEN if x != 'contract']): shutil.rmtree(dir); return False, f'{"GAVE UP" if gave_up(r[2]) else "refused before the laws for a reader"}: {r}'
    r = compiled(dir, [*READS, 'contract']); shutil.copy2(built / 'run.ml', dir); l = link(dir); (dir / 'examples.py').write_text((tests / 'examples.py').read_text().replace('here.parent', f'pathlib.Path({str(here)!r})')); (dir / 'model.py').write_text(texts['model'].replace('pathlib.Path(__file__).resolve().parents[1]', f'pathlib.Path({str(native)!r})'))
    t = test(dir, 'examples', '0', at=dir) if not l.returncode else l; seen = {0: 'examples.py does not see it', 1: 'examples.py sees it'}.get(t.returncode) if 'Traceback' not in t.stderr else None
    law = r and ([m[1] for x in (dir / f'{r[0]}.ml').read_text().split('\n')[:int(r[1] or 0)] if (m := re.match(r'let (?:rec )?\((\w+)', x))] or ['?'])[-1]; shutil.rmtree(dir)
    if l.returncode or not seen: return False, 'NOT BUILT OR NOT RUN ' + (l.stderr + t.stderr)[-300:]
    return bool(r) and 'counterexample' in r[2], f'{r[0]}.ml, {law}: {r[2][:70]}; {seen}' if r else f'NOT REFUSED; {seen}'
def modelled(kind, name, changes):
    dir = folder(kind, name); (dir / 'model.py').write_text(altered(name, changes)['model'].replace('pathlib.Path(__file__).resolve().parents[1]', f'pathlib.Path({str(native)!r})'))
    r = subprocess.run([sys.executable, '-I', '-B', '-c', f'''import sys
sys.path[:0] = [{str(tests)!r}]; import examples; by_hand = [x[-3:] for x in examples.by_hand()]
del sys.modules['model']; sys.path[:0] = [{str(dir)!r}]; import model
found = [n for n, q, a in by_hand if model.{PROGRAM}(list(q)) != list(a)]; print(len(found), 'of', len(by_hand), 'answers by hand are others:', found[:2]); sys.exit(not found)'''], capture_output=True, text=True, timeout=3600)
    shutil.rmtree(dir); return r.returncode == 0, f'model.py: {(r.stdout or r.stderr[-200:]).strip()[:110]}'
def widened(dir):
    """The program slopes with the wide bounds of build.sh, from the files of [dir]."""
    to = dir / 'wide'; to.mkdir(); [shutil.copy2(p, to) for p in dir.iterdir() if p.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o')]; p = to / 'cosine_spec.ml'; t = p.read_text(); a = 'margin (u : unit) : t = 100_000_000_000_000_000_000Z'
    if t.count(a) != 1: sys.exit('the margin is not once in cosine_spec.ml')
    p.write_text(t.replace(a, 'margin (u : unit) : t = 1' + '0' * 59 + 'Z')); r = compiled(to, ALL[ALL.index('cosine_spec'):ALL.index('text_laws')])
    return to if not r and not link(to).returncode else None
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test', PROGRAM, at=here)
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
LEANS = threading.Lock()
def lean(kind, name, change):
    file, a, c, want = change; dir = folder(kind, name); old = (here / 'slopes' / ('' if file.endswith('.ml') else 'lean') / file).read_text()
    if a is not None and old.count(a) != 1: sys.exit(f'{name}: {old.count(a)} times in {file}: {a[:80]}')
    (dir / file).write_text(old + c if a is None else old.replace(a, c))
    with LEANS: r = subprocess.run([sys.executable, '-I', '-B', here / 'slopes/lean/check.py', 'keep', f'{file}={dir / file}', f'out={dir / "out"}'], capture_output=True, text=True, timeout=7200)
    shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); return r.returncode == 1 and said is not None and 'Traceback' not in r.stderr, f'lean/check.py: {said.replace(str(dir), "")[:150]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def said(kind, name, changes):
    """The check of lean/ with the changed statements and proofs in the place of ours."""
    dir = folder(kind, name); texts = {}
    for file, a, b in changes:
        old = texts.get(file) or (here / 'slopes/lean' / file).read_text()
        if old.count(a) != 1: sys.exit(f'{name}: {old.count(a)} times in {file}: {a[:80]}')
        texts[file] = old.replace(a, b)
    for f, t in texts.items(): (dir / f).write_text(t)
    with LEANS: r = subprocess.run([sys.executable, '-I', '-B', here / 'slopes/lean' / 'check.py', 'keep', f'out={dir / "out"}', *(f'{f}={dir / f}' for f in texts)], capture_output=True, text=True)
    shutil.rmtree(dir); line = next((l for l in r.stdout.split('\n') if 'something else than Said.txt' in l), None)
    return r.returncode == 1 and line is not None, f'lean/check.py: {line[:150]}' if line else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('reference/image_chains_2', 'native/image_chains_2', 'native/lean', 'native/image_chains', 'native/image_labels', 'native/image_fits', 'native/image_values', 'native/stored_forest', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                b = dir / D / 'build.sh'; t = b.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                b.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;')); want = 'not the known compiler'
            else: env[text] = str(x)
        x.chmod(0o755)
    else:
        p = dir / file; old = p.read_text() if p.exists() else ''
        if isinstance(text, tuple) and old.count(text[0]) != 1: sys.exit(f'{name}: {old.count(text[0])} times in {file}: {text[0][:80]}')
        p.write_text('' if text is None else old.replace(*text) if isinstance(text, tuple) else old + text)
    r = subprocess.run([dir / D / 'build.sh'], capture_output=True, text=True, env=os.environ | env, timeout=7200); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).replace(str(dir), '').split('\n') if want in l), None)  # the folder has the name of the mistake
    if gave_up(r.stdout + r.stderr): return False, 'GAVE UP: ' + (r.stdout + r.stderr)[-250:]
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    for x in SOURCE:
        if x == 'model': continue
        if x in WRITTEN:
            if TEXT[x] not in (here / 'build.sh').read_text(): sys.exit(f'{x}.ml is not the one in build.sh: run build.sh first')
            continue
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[2] if len(sys.argv) > 2 else ''; kinds = (('MODEL', MODEL, modelled), ('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('READER', READER, reader), ('RUN', RUN, tested), ('LEAN', LEAN, lean), ('SAID', SAID, said), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    if not work: sys.exit(f'no mistake is named {part}')
    made = [re.sub(r'\W+', '_', f'{k} {n}') for k, d, _ in kinds for n in d]
    if twice := {x for x in made if made.count(x) > 1}: sys.exit(f'two mistakes would share a folder: {twice}')
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (lean, said): continue
        if f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)
