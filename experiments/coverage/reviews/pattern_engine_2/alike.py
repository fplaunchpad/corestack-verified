#!/usr/bin/env python3
"""alike.py CHANGES.py [PART OF A NAME ...]   each change is made in every statement alike, in a copy of the compiled files, and all files behind the first changed one are compiled again.
A change is (name, mode, [(file, old, new[, 'every'])], question, right answer). mode 'all': every file has to be proved, and only a file of the laws for a reader or contract.ml may refuse it.
mode 'trust': the files in front of these are compiled without looking at their proofs, and each file of the readers is asked, also behind one that fails."""
import concurrent.futures, os, pathlib, re, runpy, shutil, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[3]; built = root / 'native/build/pattern_engine'; voxc = root / 'native/areas/voxc'; here = pathlib.Path(__file__).resolve().parent
FIXED = here / 'fixed' if os.environ.get('FIXED') else None   # with the added laws in the place of the files of that name
ALL = [x.split('/')[-1] for x in (root / 'native/pattern_engine/order.txt').read_text().split()] + ['contract']
READERS = ['figure_plain', 'asked_plain', 'reason_plain', 'figure_laws', 'value_laws', 'fit_laws', 'close_laws', 'trend_laws', 'asked_laws', 'taken_laws', 'written_laws', 'reason_laws', 'contract']
WHERE = pathlib.Path(os.environ.get('WHERE', built.parent / 'pe2')); LIMIT = 1500
def run(a, d):
    try: return subprocess.run([str(x) for x in a], cwd=d, capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        class Late: returncode, stdout, stderr = -9, '', 'Error: canceled, too long'
        return Late
def said(r):
    ends = [m.start() for m in re.finditer(r'^Error', r.stderr, re.M)] or [0]; line = lambda at: r.stderr[at:].split('\n')[0]; at = next((a for a in ends if 'counterexample' in line(a)), ends[0])
    kind = 'COUNTEREXAMPLE' if 'counterexample' in line(at) else 'GAVE UP' if re.search('unknown|cancel|resource|timed out', line(at)) else 'OTHER'
    return f"{kind} line {''.join(re.findall(r'lines? ([0-9]+)', r.stderr[:at])[-1:])}: {line(at)[:150]}"
def one(change):
    name, mode, edits, question, right = change; d = WHERE / re.sub(r'\W+', '_', name); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); texts = {}
    for file, a, b, *every in edits:
        t = texts.get(file) or (FIXED / f'{file}.ml' if FIXED and (FIXED / f'{file}.ml').exists() else built / f'{file}.ml').read_text()
        if t.count(a) != 1 and not (every and a in t): return name, f'PATCH: {t.count(a)} times in {file}: {a[:90]}', ''
        texts[file] = t.replace(a, b)
    first = min(ALL.index(f) for f in [*texts, *(['reason_plain'] if FIXED else [])])
    for i, x in enumerate(ALL):
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            p = built / f'{x}.{end}'
            if p.exists() and (i < first or end in ('ml', 'mli')): shutil.copy2(p, d)
    if FIXED: [shutil.copy2(p, d) for p in FIXED.glob('*.ml')]
    for x, t in texts.items(): (d / f'{x}.ml').write_text(t)
    out = []; bad = []; strict = ['-O3', '-w', '+228-222', '-warn-error', '+228']
    for x in ALL[first:]:
        reader = x in READERS; r = run([voxc, *strict, *([] if mode == 'all' or reader else ['-smt-assume-verified']), '-c', f'{x}.ml'], d)
        if r.returncode:
            out.append(f'{x}: {said(r)}')
            if not reader: (d / 'error.txt').write_text(r.stderr); return name, f'NOT ALIKE YET, {out[-1]}', ''
            bad.append(x); (d / f'error_{x}.txt').write_text(r.stderr)
            r = run([voxc, '-O3', '-w', '-a', '-smt-assume-verified', '-c', f'{x}.ml'], d)
            if r.returncode: out.append(f'{x} does not compile: {said(r)}'); break
    prog = ''; asked = bool(question); question = question or '5 315 0 0 0 0 0 0 0 0 0 0'
    if 1:
        shutil.copy2(built / 'run.ml', d); l = run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'engine'], d)
        if l.returncode: prog = 'NOT LINKED ' + l.stderr[:200]
        else:
            (d / 'in').write_text(question + '\n'); run([d / 'engine', 'in', 'out'], d); run([built / 'pattern_engine', 'in', 'was'], d); now, was = ((d / f).read_text().strip() for f in ('out', 'was'))
            prog = f'gives {now[:90]!r}, before {was[:90]!r}' + ('' if was == right or right is None else f' BUT EXPECTED {right!r}') + ('' if now != was or not asked else '  SAME ANSWER')
    if question and not l.returncode and os.environ.get('EXAMPLES'):
        t = subprocess.run([sys.executable, '-I', '-B', str(root / 'native/pattern_engine/examples.py'), str(d / 'engine'), 'written'], capture_output=True, text=True, env=os.environ | {'TMPDIR': str(d)}); prog += '; examples.py: ' + ((t.stdout + t.stderr).strip().split('\n')[0][:140] if t.returncode else 'finds nothing')
    if not os.environ.get('KEEP'): [p.unlink() for p in d.iterdir() if p.suffix in ('.cmi', '.cmx', '.o', '.mli') or p.name == 'engine']
    return name, 'ACCEPTED' if not bad else 'refused; ' + '; '.join(out), prog
if __name__ == '__main__':
    changes = [c for c in runpy.run_path(str(here / sys.argv[1]))['CHANGES'] if len(sys.argv) < 3 or any(w in c[0] for w in sys.argv[2:])]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('POOL', 8))) as pool:
        for f in concurrent.futures.as_completed([pool.submit(one, c) for c in changes]):
            try: n, v, p = f.result()
            except Exception as e: n, v, p = '?', repr(e), ''
            print(f'{n}\n    {v}\n    {p}', flush=True)
