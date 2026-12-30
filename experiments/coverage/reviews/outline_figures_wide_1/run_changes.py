"""run_changes.py BASE SEED COUNT WORKERS [NUMBER ...]: makes each change of changes.py in a copy of the compiled folder BASE, with the proofs on trust, and asks the changed program
COUNT made-up questions. Prints a question with a wrong answer by overlay.py, and each law for a reader that is false on a question, worked out by laws_as_tests.py.
Number 0 is the program as it is. No proof is looked at here: a statement that is false for given numbers has none."""
import collections, json, multiprocessing, os, pathlib, random, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; native = here.parent; folder = native / 'outline_figures'; sys.path[:0] = [str(here)]
import changes, compare_overlay, overlay; sys.path.insert(1, str(folder)); import examples
base = pathlib.Path(sys.argv[1]); seed, count, workers = map(int, sys.argv[2:5]); numbers = [int(a) for a in sys.argv[5:]] or [0, *changes.CHANGES]
order = (folder / 'order.txt').read_text().split(); order = order[:order.index('watershed_texts/place_laws')]; D = compare_overlay.DEG
own = lambda m: '/' not in m
def compiled(m):
    group, _, path = m.rpartition(':'); b = path.split('/')[-1]; return (f'i{group[1:]}__{b[0].upper()}{b[1:]}' if group else b), group
def questions():
    with multiprocessing.Pool(workers) as p: rows = p.map(compare_overlay.one, [seed * 10 ** 7 + i for i in range(count)], 20)
    def q(**more): return dict(margin=0, round=16, order='area', least=1, top=5, unit=1, outline=[], polygons=[], lines=[], places=[]) | more
    k = 10 ** 12; box = [[(0, 0), (9 * k, 0), (9 * k, 9 * k), (0, 9 * k)]]; small = [[[(0, 0), (k, 0), (k, k), (0, k)]]]
    extra = [q(outline=[box], polygons=[small] * 1500, top=1200), q(outline=[box], polygons=[[]] * 1100 + [small] * 3, top=3), q(lines=[[]] * 10 ** 6), q(lines=[[]] * (10 ** 6 + 1)), q(polygons=[[]] * (10 ** 6 + 1)), q(places=[None] * (10 ** 6 + 1)),
        q(outline=[box], polygons=[small], places=[None], top=0), q(margin=6 * k, outline=[box], places=[(14 * k, k)], lines=[[[(14 * k, k), (14 * k, 2 * k)]]]), q(round=65), q(least=0, outline=[box], polygons=[[]])]
    # Areas that are equal in whole cm2 and not exactly so.
    w = 83490123192; high = 13 * D + D // 2; tall = lambda w: [[[(0, high), (w, high), (w, high + 10 ** 13), (0, high + 10 ** 13)]]]
    for a, b in ((w, w + 1), (w + 1, w)):
        for top in (1, 2): extra.append(q(outline=tall(10 ** 15), polygons=[tall(a), tall(b)], top=top, least=10 ** 7))
    return rows + [(compare_overlay.line_of(x), compare_overlay.text_of(overlay.answer(x)), []) for x in extra]
def make(number):
    out = base.parent / f'changed_{number}'; shutil.rmtree(out, ignore_errors=True); shutil.copytree(base, out); new = changes.changed(number, lambda f: (folder / f).read_text()) if number else {}
    for f, t in new.items(): (out / f).write_text(t)
    dirty = {pathlib.Path(f).stem for f in new}; words = {compiled(m)[0]: set(re.findall(r'\b[A-Z]\w*', (out / f'{compiled(m)[0]}.ml').read_text())) for m in order}; link = []
    def run(*a):
        r = subprocess.run([str(native / 'areas/voxc'), '-O3', '-w', '-a', '-smt-assume-verified', *a], cwd=out, capture_output=True, text=True)
        if r.returncode: raise RuntimeError(' '.join(a[-3:]) + ': ' + (r.stdout + r.stderr)[-1500:])
    try:
        for m in order:
            b, group = compiled(m)
            if own(m) and b.endswith('_laws'): continue
            link.append(b + '.cmx')
            if b in dirty or any(d[0].upper() + d[1:] in words[b] or '__' in d and d.split('__')[1] in words[b] for d in dirty):
                dirty.add(b); run(*(['-no-alias-deps', '-open', group, '-o', b + '.cmx'] if group else []), '-c', b + '.ml')
        groups = sorted({compiled(m)[1] for m in order} - {''}); link = [f'i{g[1:]}.cmx' for g in groups] + link
        run(*link, 'run.ml', '-o', 'outline_figures')
        r = subprocess.run([sys.executable, '-I', here / 'laws_as_tests.py', folder / 'build.sh'], capture_output=True, text=True, check=True); (out / 'laws_try.ml').write_text(r.stdout); run(*link, 'laws_try.ml', '-o', 'laws_try')
    except RuntimeError as why: return number, None, str(why), None
    file = out / 'hand'; hand = json.loads((base.parent / 'hand.json').read_text()); file.write_text(''.join(q + '\n' for _, q, _ in hand)); found = 'the program ends'
    try:
        if subprocess.run([out / 'outline_figures', file, out / 'answers'], capture_output=True, timeout=900).returncode == 0:
            bad = [n for (n, _, w), g in zip(hand, (out / 'answers').read_text().splitlines()) if w != g]; found = f'{len(bad)} answers by hand differ, the first is "{bad[0]}"' if bad else 'NO answer by hand finds it'
    except subprocess.TimeoutExpired: found = 'too slow for the answers by hand'
    laws = {}
    file = base.parent / 'asked.txt'
    try:
        r = subprocess.run([out / 'outline_figures', file, out / 'answers'], capture_output=True, text=True, timeout=900)
        if r.returncode: return number, None, f'the program ends with {r.returncode}: {r.stderr[-300:]}', None
        want = (base.parent / 'wanted.txt').read_text().splitlines(); got = (out / 'answers').read_text().splitlines(); asked = file.read_text().splitlines()
        wrong = sorted((len(a), a, w, g, i + 1) for i, (a, w, g) in enumerate(zip(asked, want, got, strict=True)) if w != g)
        light = json.loads((base.parent / 'light.json').read_text()); r = subprocess.run([out / 'laws_try', base.parent / 'light.txt'], capture_output=True, text=True, timeout=int(os.environ.get('LONG', 1800))); bad = collections.Counter(l.split()[0] for l in r.stdout.splitlines()); first = {}
        for l in r.stdout.splitlines(): first.setdefault(l.split()[0], l.split()[1])
        return number, wrong, found + (f'; the laws end with {r.returncode}: {r.stderr[-300:]}' if r.returncode else ''), {k: (n, light[int(first[k]) - 1]) for k, n in bad.items()}
    except subprocess.TimeoutExpired as why: return number, None, found + f'; too slow: {why.cmd[0]} {why.stderr}', None
    finally:
        if number: shutil.rmtree(out, ignore_errors=True)
if __name__ == '__main__':
    rows = questions(); rows = [r for r in rows if not os.environ.get('SMALL') or int(r[0].split()[1]) <= 64]; (base.parent / 'asked.txt').write_text(''.join(a + '\n' for a, _, _ in rows)); (base.parent / 'wanted.txt').write_text(''.join(w + '\n' for _, w, _ in rows))
    (base.parent / 'hand.json').write_text(json.dumps([(f'{g}, {name}', examples.text(q), examples.text(w)) for g, name, q, w in examples.by_hand() if not os.environ.get('SMALL') or len(q) > 1 and q[0] == 4 and type(q[1]) is int and q[1] <= 64])); light = [(i, a) for i, (a, _, _) in enumerate(rows, 1) if i > count or len(a) < 600 and (a.split()[1:2] == ['0'] or len(a.split()) > 2 and int(a.split()[2]) < 4)]
    small = lambda x: not os.environ.get('SMALL') or len(x.split()) > 1 and x.split()[0] == '4' and x.split()[1].isdigit() and int(x.split()[1]) <= 64
    n = len(rows); by_hand = [examples.text(x) for _, _, x, _ in examples.by_hand()]; light += [(n + i, x) for i, x in enumerate(by_hand, 1) if x.startswith('4 ') and len(x) < 900 and len(x.split()) > 2 and (x.split()[1] == '0' or int(x.split()[2]) < 17)]
    light = [(i, x) for i, x in light if small(x)]; (base.parent / 'light.txt').write_text(''.join(a + '\n' for _, a in light)); (base.parent / 'light.json').write_text(json.dumps([i for i, _ in light])); print(len(rows), 'questions,', len(light), 'for the laws', flush=True)
    with multiprocessing.Pool(workers) as p:
        for number, wrong, why, laws in p.imap(make, numbers):
            kind, what = changes.CHANGES[number][:2] if number else ('', 'nothing is changed')
            print(f'\n{number} {kind}: {what}'); print('  ', why) if why else None
            if wrong is not None:
                print(f'   {len(wrong)} wrong answers')
                if wrong: _, a, w, g, i = wrong[0]; print(f'   question {i}: {a[:500]}\n   right {w[:200]}\n   given {g[:200]}')
            if laws is not None: print('   laws that are false:', ', '.join(f'{k} ({n}, first {i})' for k, (n, i) in sorted(laws.items())) or 'none')
            sys.stdout.flush()
