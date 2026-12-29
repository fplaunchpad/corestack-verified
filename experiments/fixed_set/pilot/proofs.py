"""How each drawn proof is built, tested and compared: the files of each layer in their order, the program, the tests, the second program, the made-up questions.
Layers: code (the definition, the code and what it needs), laws (the second statement and the laws), words (the equations of the words)."""
import hashlib, json, multiprocessing, os, pathlib, pickle, random, re, shutil, subprocess, sys, tempfile
def call(command, seconds=1800, cwd=None, **more): return subprocess.run([str(c) for c in command], capture_output=True, text=True, timeout=seconds, cwd=cwd, **more)
def test(name, p, wrong=r'^WRONG|differs|^FAIL'):
    t = p.stdout + p.stderr; bad = [l for l in t.splitlines() if re.search(wrong, l)]
    return dict(name=name, code=p.returncode, wrong=len(bad), first=bad[:5], last=t.splitlines()[-3:])

class Villages:
    NUMBER, SEED = 100_000, 20261229
    LIBRARY = 'values rounding shares best fill by_key'.split()
    CODE = 'keyed tables figures results columns bounds people carry works water whole format reading writing answer'.split()
    LAWS = 'totals people_laws works_laws again people_meaning works_meaning water_meaning status_meaning witness format_meaning one_outcome shares_range'.split()
    def __init__(self, root): self.root = root; self.vox = pathlib.Path(os.environ['FIXED_VOX']).resolve().parents[2] / 'verification/library'
    def gather(self, to):
        for m in 'vox_sequence vox_int_sequence vox_iarray borrow_iarray'.split():
            for e in ('.ml', '.mli'): shutil.copy(self.vox / (m + e), to)
        for m in self.LIBRARY: shutil.copy(self.root / 'native/library' / (m + '.ml'), to)
        for m in self.CODE + self.LAWS + ['run', 'edges']: shutil.copy(self.root / 'native/villages' / (m + '.ml'), to)
    def files(self):
        yield 'code', 'vox_sequence.mli vox_int_sequence.mli vox_sequence.ml vox_int_sequence.ml vox_iarray.mli vox_iarray.ml borrow_iarray.mli borrow_iarray.ml', ['-w', '-228']
        for m in self.LIBRARY + self.CODE: yield 'code', m + '.ml', []
        for m in self.LAWS: yield 'laws', m + '.ml', []
    def link(self, where, vox):
        cmx = [m + '.cmx' for m in ['vox_sequence', 'vox_int_sequence', 'vox_iarray', 'borrow_iarray'] + self.LIBRARY + self.CODE + self.LAWS]
        for a, b in (('run.ml', 'villages'), ('edges.ml', 'edges')):
            p = call([*vox, *cmx, b + '.ml', '-o', b], cwd=where); assert p.returncode == 0, p.stderr
            yield b
    def tests(self, where):
        yield_ = [test('edges', call([where / 'edges'], cwd=where)), test('examples', call([sys.executable, '-B', self.root / 'native/villages/examples.py', where / 'villages'], cwd=where))]
        return yield_
    def compare(self, here, where, kind):
        t = where / 'tmp'; t.mkdir(exist_ok=True)
        p = call([sys.executable, '-B', self.root / 'reference/villages/against_proof.py', 3000, 7, where / 'villages'], cwd=where, seconds=7200, env={**os.environ, 'TMPDIR': str(t)}); return dict(test('second program', p), lines=p.stdout.splitlines()[-12:])
    # the made-up questions
    def ask(self, program, text): p = subprocess.run([program], input=text, capture_output=True, text=True, timeout=60); return f'{p.returncode} {p.stdout}'
    def questions(self):
        sys.path.insert(0, str(self.root / 'reference/villages')); sys.path.insert(0, str(self.root / 'native/villages')); import cases, second
        g = random.Random(self.SEED); f = tempfile.NamedTemporaryFile('r+', delete=False); out = []
        for _ in range(self.NUMBER): second.write(cases.some_input(g), f.name); out.append(pathlib.Path(f.name).read_text())
        os.unlink(f.name); return out
    def examples(self):
        import importlib.util; s = importlib.util.spec_from_file_location('examples_v', self.root / 'native/villages/examples.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
        got = []
        def run(x): got.append(x); return 0, ''
        m.run = run; m.print = lambda *a: None
        try: m.main()
        except (SystemExit, IndexError, KeyError): pass
        return [x for x in got if len(x) < 100_000]
    def prepare(self, here):
        f = here / 'questions.pickle'
        if f.exists(): return
        q = self.examples() + self.questions(); f.write_bytes(pickle.dumps((q, [hashlib.sha256(self.ask(here / 'base/villages', x).encode()).digest()[:8] for x in q])))
    def effects(self, here, where, kind):
        q, right = pickle.loads((here / 'questions.pickle').read_bytes()); n = 0; best = None
        for x, r in zip(q, right):
            if hashlib.sha256(self.ask(where / 'villages', x).encode()).digest()[:8] != r:
                n += 1
                if best is None or len(x) < len(best): best = x
        return dict(asked=len(q), other=n, smallest=best, right=self.ask(here / 'base/villages', best) if best else None, wrong=self.ask(where / 'villages', best) if best else None)
class VillageTexts:
    """The definition is linked with the code. build.sh holds four more files: the contract, the equations of the words, those for characters, and questions of each section that are accepted.
    runner_test.py is left out: it tests how files are opened, and it makes a file of 2^50 bytes, which the file system of the x86_64 Linux machine refuses."""
    NUMBER, SEED = 100_000, 20261229
    LAWS_FROM, STRICT = 'text_laws', ['-w', '+228-222', '-warn-error', '+228']
    def __init__(self, root):
        self.root = root; self.own = root / 'native/village_texts'; self.vox = pathlib.Path(os.environ['FIXED_VOX']).resolve().parents[2] / 'verification/library'; self.order = (self.own / 'order.txt').read_text().split()
    def gather(self, to):
        for m in self.order:
            if m.startswith('vox/'):
                for e in ('.ml', '.mli'): shutil.copy(self.vox / (m[4:] + e), to)
            else: shutil.copy((self.own if '/' not in m else self.root / 'native') / (m + '.ml'), to)
        shutil.copy(self.own / 'run.ml', to); t = (self.own / 'build.sh').read_text()
        for m in ('contract', 'words', 'letters', 'premises'): (to / (m + '.ml')).write_text(re.search(r"cat > build/village_texts/" + m + r"\.ml <<'END'\n(.*?\n)END\n", t, re.S).group(1))
    def files(self):
        layer = 'code'
        for m in self.order:
            b = m.split('/')[-1]; layer = 'laws' if b == self.LAWS_FROM else layer
            yield layer, f'{b}.mli {b}.ml' if m.startswith('vox/') else b + '.ml', ['-w', '-228'] if m.startswith('vox/') else ['-w', '-222-228'] if '/' in m else self.STRICT
        yield 'contract', 'contract.ml', self.STRICT
        yield 'words', 'words.ml', self.STRICT
        yield 'words', 'letters.ml', self.STRICT
        yield 'contract', 'premises.ml', self.STRICT
    def link(self, where, vox):
        code = [m.split('/')[-1] + '.cmx' for m in self.order[:self.order.index(self.LAWS_FROM)]]; p = call([*vox, *code, 'run.ml', '-o', 'village_texts'], cwd=where); assert p.returncode == 0, p.stderr
        yield 'village_texts'
    def tests(self, where):
        t = where / 'tmp'; t.mkdir(exist_ok=True)
        return [test(n, call([sys.executable, '-I', '-B', self.own / (n + '.py'), where / 'village_texts'], cwd=where, env={**os.environ, 'TMPDIR': str(t)}), r'^WRONG|^FAIL|: got|instead') for n in ('examples', 'effects')]
    def reader(self):
        "against_reference.py as a text, so that its functions can be used and its program can be another one."
        return (self.own / 'against_reference.py').read_text()
    def compare(self, here, where, kind):
        root = where / 'root'; shutil.rmtree(root, ignore_errors=True); (root / 'native/village_texts').mkdir(parents=True); (root / 'native/build/village_texts').mkdir(parents=True)
        (root / 'native/village_texts/against_reference.py').write_text(self.reader()); shutil.copy(where / 'village_texts', root / 'native/build/village_texts'); t = where / 'tmp'; t.mkdir(exist_ok=True)
        p = call([sys.executable, '-B', root / 'native/village_texts/against_reference.py', 7, 3000, self.root / 'reference/report_texts'], cwd=where, seconds=7200, env={**os.environ, 'TMPDIR': str(t)})
        m = re.search(r'(\d+) of (\d+) differ', p.stdout); return dict(name='second program', code=p.returncode, wrong=int(m[1]) if m else -1, asked=int(m[2]) if m else 0, first=p.stdout.splitlines()[:4], last=(p.stdout + p.stderr).splitlines()[-3:])
    def ask(self, program, lines):
        with tempfile.TemporaryDirectory() as d:
            (pathlib.Path(d) / 'in').write_text(''.join(x + '\n' for x in lines)); p = call([program, 'in', 'out'], cwd=d); assert p.returncode == 0, p.stderr[-300:]
            got = (pathlib.Path(d) / 'out').read_text().split('\n')[:-1]; assert len(got) == len(lines); return got
    def prepare(self, here):
        f = here / 'questions.pickle'
        if f.exists(): return
        sys.path.insert(0, str(self.root / 'reference/report_texts')); import importlib.util, made_up_2
        s = importlib.util.spec_from_file_location('examples_t', self.own / 'examples.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
        names = dict(M=-10 ** 12, made_up_2=made_up_2); exec(self.reader().split('def option')[1].join(['def option', '']).split('done, asked')[0], names)
        q = [x for _, x, _ in m.E if len(x) < 1_000_000] + [names['line'](int(kind.split(' ')[0]), {k: v for k, v in c.items() if not k.startswith('most_')}) for kind, c, _ in made_up_2.cases(self.SEED, self.NUMBER // 13 + 1)]
        f.write_bytes(pickle.dumps((q, self.ask(here / 'base/village_texts', q))))
    def effects(self, here, where, kind):
        q, right = pickle.loads((here / 'questions.pickle').read_bytes()); got = self.ask(where / self.own.name, q); other = [i for i in range(len(q)) if got[i] != right[i]]; b = min(other, key=lambda i: len(q[i])) if other else None
        return dict(asked=len(q), other=len(other), smallest=None if b is None else q[b], right=None if b is None else right[b], wrong=None if b is None else got[b])
class Gamma:
    """Two programs: `run` gives the bounds for a window, and the program of native/indices the verdicts of a record, which come through handover.ml.
    The comparison and the proofs in Lean need Python with scipy, and Mathlib as native/gamma/lean/check.py unpacks it (LEAN_KEPT is the folder native/build/gamma of a copy where it did so with `keep`)."""
    NUMBER, SEED = 100_000, 20261229
    HANDOVER = {3, 6, 11}
    def __init__(self, root): self.root = root; self.own = root / 'native/gamma'; self.order = (root / 'native/indices/order.txt').read_text().split()
    def gather(self, to):
        for m in self.order: shutil.copy(self.root / 'native' / (m + '.ml'), to)
        shutil.copy(self.own / 'run.ml', to / 'gamma_run.ml'); shutil.copy(self.root / 'native/indices/run.ml', to / 'indices_run.ml'); shutil.copy(self.root / 'native/indices/edges.ml', to / 'indices_edges.ml')
        (to / 'lean').mkdir()
        for m in ('Answer', 'Same', 'Results'): shutil.copy(self.own / 'lean' / (m + '.lean'), to / 'lean')
    def files(self):
        for m in self.order: yield 'laws' if m.endswith('indices_laws') else 'code', m.split('/')[-1] + '.ml', []
    def link(self, where, vox):
        cmx = [m.split('/')[-1] + '.cmx' for m in self.order]
        for a, few, b in (('gamma_run.ml', ['values.cmx', 'gamma_spec.cmx', 'gamma.cmx'], 'gamma_run'), ('indices_run.ml', cmx, 'indices_run'), ('indices_edges.ml', cmx, 'indices_edges')):
            p = call([*vox, *few, a, '-o', b], cwd=where); assert p.returncode == 0, p.stderr
            yield b
    def tests(self, where): return [test('known answers of the indices', call([where / 'indices_edges'], cwd=where), r'WRONG|differs|FAIL')]
    def compare(self, here, where, kind):
        a = test('bounds against scipy', call([sys.executable, '-B', self.own / 'edges.py', where / 'gamma_run'], cwd=self.own, seconds=3000)); (self.root / 'native/build/indices').mkdir(parents=True, exist_ok=True)
        b = test('indices against second.py', call([sys.executable, '-B', self.root / 'native/indices/test.py', 250, where / 'indices_run'], cwd=self.root / 'native/indices', seconds=3000)); return dict(name='second program', code=int(a['code'] != 0 or b['code'] != 0), both=[a, b])
    def lean(self, where):
        "Same.lean and Results.lean about the translated definition; Answer.lean too when it is another one. Behind a refused Answer.lean its definitions alone are taken, to see that they are those of the program."
        kept = pathlib.Path(os.environ['LEAN_KEPT']); root = kept.parents[2]; sys.path.insert(0, str(self.own / 'lean')); import check
        made = where / 'made'; shutil.rmtree(made, ignore_errors=True); made.mkdir(); check.to = kept / 'mathlib'; path = [made, kept / 'mathlib/.lake/build/lib/lean', *(kept / 'mathlib').glob('.lake/packages/*/.lake/build/lib/lean')]
        for m in ('Spi', 'Gamma', 'Answer'): shutil.copy(kept / 'lean' / (m + '.olean'), made)
        def one(file):
            t = __import__('time').time(); p = call([check.tools / 'lean', '-j2', '-o', made / (file.stem + '.olean'), file.name], cwd=file.parent, env=os.environ | {'LEAN_PATH': ':'.join(map(str, path))}); text = p.stdout + p.stderr
            return dict(layer='laws', file='lean/' + file.name, seconds=round(__import__('time').time() - t, 1), result='passed' if p.returncode == 0 and 'sorry' not in text else 'gave up' if 'heartbeat' in text and text.count('error') == text.count('heartbeat') else 'refused', message=text[:3000] if p.returncode else '')
        out = []; answer = where / 'lean/Answer.lean'; whole = True
        if answer.read_text() != (self.own / 'lean/Answer.lean').read_text():
            out.append(one(answer)); whole = out[-1]['result'] == 'passed'
            if not whole: (made / 'Answer.lean').write_text(answer.read_text().split('noncomputable def F ')[0].rstrip().rsplit('/-!', 1)[0] + '\nend Answer\n'); r = one(made / 'Answer.lean'); assert r['result'] == 'passed', r['message']
        p = call([sys.executable, self.own / 'lean/translate.py', os.environ['FIXED_VOX'], where / 'gamma_spec.ml']); (made / 'Spec.lean').write_text(p.stdout)
        if p.returncode: return out + [dict(layer='laws', file='lean/translate.py', seconds=0, result='types', message=p.stderr[-1500:])]
        r = one(made / 'Spec.lean'); assert r['result'] == 'passed', r['message']
        same = where / 'lean/Same.lean'
        if not whole: (made / 'Same.lean').write_text(same.read_text().split('/-- For any list of past years. -/')[0] + '\nend Same\n'); out.append(dict(one(made / 'Same.lean'), file='lean/Same.lean, the definitions')); return out
        out.append(one(same)); 
        if out[-1]['result'] == 'passed': out.append(one(where / 'lean/Results.lean'))
        return out
    # the made-up questions: windows for the bounds, and records of images for the hand-over
    def windows(self):
        g = random.Random(self.SEED); out = [([1, 2, 3], x) for x in (1, 2, 10**6, 0, -7)] + [([5, 5, 5], 5), ([0, 0, 0], 5), ([], 5), ([0, 4, 4], 4), ([7], 7), ([5, 0, 0, 9, 0, 7], 6), ([5, -4, 9, 7], 6), ([5000, 5010, 4990, 5020], 4900), ([3, 0, 9, 4], 5), ([1, 2], 1)]
        while len(out) < self.NUMBER:
            a = 10 ** g.uniform(-.7, 1.7); scale = 10 ** g.uniform(.5, 9) / a; p = [0 if g.random() < .03 else int(g.gammavariate(a, scale)) for _ in range(g.randint(2, 44))]; m = sum(p) / len(p); out.append((p, max(0, int(m * 10 ** g.uniform(-1.5, .7)))))
        return [' '.join(map(str, [x, len(p), *p])) for p, x in out]
    def ask(self, where, lines): p = call([where / 'gamma_run', 'bounds'], input='\n'.join(lines) + '\n', seconds=36000); assert p.returncode == 0, p.stderr[-300:]; return p.stdout.splitlines()
    def answers(self, where, q):
        "The answers to all windows, in groups of 500. Those of the unchanged program are kept for the next mistake."
        kept = where / 'windows.txt'
        if not kept.exists():
            with multiprocessing.get_context('fork').Pool(int(os.environ.get('SPLIT', 2))) as pool: parts = pool.starmap(self.ask, [(where, q[i:i + 500]) for i in range(0, len(q), 500)], chunksize=1)
            kept.write_text('\n'.join(x for p in parts for x in p))
        out = kept.read_text().splitlines(); assert len(out) == len(q); return out
    def records(self):
        t = (self.root / 'native/indices/test.py').read_text().split('cases = []')[0].replace('import second as S\n', ''); names = {'__name__': 'records'}; sys.argv = ['test.py']; sys.path.insert(0, str(self.root / 'native/indices')); exec(t, names); return names
    def prepare(self, here): pass
    def effects(self, here, where, kind):
        base = here / 'base'
        if kind not in self.HANDOVER:
            q = self.windows(); right, got = self.answers(base, q), self.answers(where, q); other = [i for i in range(len(q)) if right[i] != got[i]]; b = min(other, key=lambda i: (len(q[i]), q[i])) if other else None
            return dict(asked=len(q), other=len(other), smallest=None if b is None else q[b], right=None if b is None else right[b], wrong=None if b is None else got[b])
        return self.of_records(base, where)
    def of_records(self, base, where):
        "Records in groups of 500, each group with its own seed. The first 10,000 are asked; if none has another answer the search goes on to 100,000. The smallest is the one with the fewest characters."
        with multiprocessing.get_context('fork').Pool(int(os.environ.get('SPLIT', 2))) as pool:
            parts = []
            for first, stop in ((0, 20), (20, self.NUMBER // 500)):
                if not any(p[1] for p in parts): parts += pool.starmap(self.group, [(base, where, k) for k in range(first, stop)], chunksize=1)
        best = min((b for _, _, b in parts if b), key=lambda b: b[0], default=None)
        return dict(asked=sum(p[0] for p in parts), other=sum(p[1] for p in parts), smallest=best and best[1], right=best and best[2], wrong=best and best[3])
    def group(self, base, where, k):
        n = self.records(); n['rnd'].seed(self.SEED + k); other = 0; best = None; sent = []
        with tempfile.TemporaryDirectory() as d:
            f = pathlib.Path(d) / 'cases'
            with open(f, 'wb') as h:
                for _ in range(500):
                    r, year = n['record'](); t = n['task'](r, year)
                    if n['rnd'].random() < .15: n['spoil'](r, t)
                    n['write_record'](h, r); n['write_task'](h, t); sent.append((r, t))
            kept = base / f'records_{k}.txt'         # the answers of the unchanged program are the same for each mistake
            if not kept.exists(): new = kept.with_suffix(f'.{os.getpid()}'); new.write_text(call([base / 'indices_run', f]).stdout); new.replace(kept)
            a, b = kept.read_text().splitlines(), call([where / 'indices_run', f]).stdout.splitlines(); assert len(a) == len(b) == len(sent)
        for (r, t), x, y in zip(sent, a, b):
            if x == y: continue
            other += 1; s = len(json.dumps([r, t], default=int))
            if best is None or s < best[0]:
                i = next(i for i, (p, q) in enumerate(zip(x.split() + [''] * 300, y.split() + [''] * 300)) if p != q)
                best = (s, dict(year=t['year'], first_green=r['first_green'], first_water=r['first_water'], first_rain=r['first_rain'], green_pixels=r['green_pixels'], rain_cells=r['rain_cells'], crop=t['crop'], cells=t['cells'], cloudy_years=t['cloudy_years'], least=t['least'], first_other_place=i, characters=s), ' '.join(x.split()[i:i + 1]) or 'nothing', ' '.join(y.split()[i:i + 1]) or 'nothing')
        return len(sent), other, best

class Indices(Gamma):
    """The program of native/indices. The two functions of the bands are not called by it. A small program of this pilot, PAIRS, gives their answers for 100,000 pairs of bands and for each state word."""
    PAIRS = "let () = let i () = Scanf.scanf \" %d\" (fun x -> x) in for _ = 1 to i () do let n = i () in let b = i () in Printf.printf \"%d %d %d\\n\" n b (Indices_green.index_of n b) done;\n  for q = -1 to 65_536 do Printf.printf \"%d %d\\n\" q (if Indices_green.is_clear q then 1 else 0) done\n"
    def __init__(self, root): self.root = root; self.own = root / 'native/indices'; self.order = (self.own / 'order.txt').read_text().split()
    lean = property()
    def gather(self, to):
        for m in self.order: shutil.copy(self.root / 'native' / (m + '.ml'), to)
        for f in ('run', 'edges'): shutil.copy(self.own / (f + '.ml'), to / f'indices_{f}.ml')
        (to / 'indices_pairs.ml').write_text(self.PAIRS)
    def files(self):
        for m in self.order: yield 'laws' if m.endswith(('indices_laws', 'indices_handover')) else 'code', m.split('/')[-1] + '.ml', []
    def link(self, where, vox):
        cmx = [m.split('/')[-1] + '.cmx' for m in self.order]
        for b in ('indices_run', 'indices_edges', 'indices_pairs'): p = call([*vox, *cmx, b + '.ml', '-o', b], cwd=where); assert p.returncode == 0, p.stderr; yield b
    def bands(self, where):
        g = random.Random(self.SEED); near = [-1, 0, 1, 2, 15999, 16000, 16001]; one = lambda: g.choice(near) if g.random() < .2 else g.randint(-300, 17000) if g.random() < .7 else g.randint(0, 40); pairs = [(one(), one()) for _ in range(self.NUMBER)]
        return call([where / 'indices_pairs'], input=f'{len(pairs)}\n' + '\n'.join(f'{a} {b}' for a, b in pairs), cwd=where).stdout.splitlines()
    def compare(self, here, where, kind):
        (self.root / 'native/build/indices').mkdir(parents=True, exist_ok=True); b = test('second.py on records', call([sys.executable, '-B', self.own / 'test.py', 250, where / 'indices_run'], cwd=self.own, seconds=3000)); sys.path.insert(0, str(self.own)); import second
        wrong = 0
        for l in self.bands(where):
            v = list(map(int, l.split()))
            if len(v) == 2 and not 0 <= v[0] <= 65_535: continue      # no state word of 16 bits: the second program does not say what such a one is
            q = second.index(*v[:2]) if len(v) == 3 else second.clear_state(v[0]); wrong += (-10**6 if q is None else int(q)) != v[-1]
        return dict(name='second program', code=int(b['code'] != 0 or wrong > 0), both=[b, dict(name='second.py on bands', wrong=wrong)])
    def effects(self, here, where, kind):
        base = here / 'base'
        if kind > 2: return self.of_records(base, where)
        a, b = self.bands(base), self.bands(where); assert len(a) == len(b); other = [(x, y) for x, y in zip(a, b) if x != y]; x = min(other, key=lambda p: (len(p[0]), p[0])) if other else None
        return dict(asked=len(a), other=len(other), smallest=x and ' '.join(x[0].split()[:-1]), right=x and x[0].split()[-1], wrong=x and x[1].split()[-1])
class FarmCrops(VillageTexts):
    "The definition is linked with the code. build.sh holds one more file, the contract, which has the equations of the words in it. runner_test.py is left out as for the texts of villages."
    LAWS = 'point_laws parity_laws plain plain_answers meaning_laws text_laws fit_laws read_laws refusal_laws land_laws first_laws farm_laws year_laws crop_laws wider_laws unique_laws whole_laws same_laws'.split()
    KINDS = ('1.2 tehsil', '1.3 farms', '1.4 year', '1.5 crops', '1.6 windows')
    def __init__(self, root):
        self.root = root; self.own = root / 'native/farm_crops'; self.vox = pathlib.Path(os.environ['FIXED_VOX']).resolve().parents[2] / 'verification/library'; self.order = (self.own / 'order.txt').read_text().split()
    def gather(self, to):
        for m in self.order:
            if m.startswith('vox/'):
                for e in ('.ml', '.mli'): shutil.copy(self.vox / (m[4:] + e), to)
            else: shutil.copy((self.own if '/' not in m else self.root / 'native') / (m + '.ml'), to)
        shutil.copy(self.own / 'run.ml', to); (to / 'contract.ml').write_text(re.search(r"cat > \$out/contract\.ml <<'END'\n(.*?\n)END\n", (self.own / 'build.sh').read_text(), re.S).group(1))
    def files(self):
        for m in self.order:
            b = m.split('/')[-1]; yield 'laws' if b in self.LAWS else 'code', f'{b}.mli {b}.ml' if m.startswith('vox/') else b + '.ml', ['-w', '-228'] if m.startswith('vox/') else ['-w', '-222-228'] if '/' in m else self.STRICT
        yield 'words', 'contract.ml', self.STRICT
    def link(self, where, vox):
        p = call([*vox, *[m.split('/')[-1] + '.cmx' for m in self.order], 'run.ml', '-o', 'farm_crops'], cwd=where); assert p.returncode == 0, p.stderr
        yield 'farm_crops'
    def tests(self, where):
        t = where / 'tmp'; t.mkdir(exist_ok=True)
        return [test(n, call([sys.executable, '-I', '-B', self.own / (n + '.py'), where / 'farm_crops'], cwd=where, env={**os.environ, 'TMPDIR': str(t)}), r'^WRONG|^FAIL|: got|instead|not as listed') for n in ('examples', 'effects')]
    def compare(self, here, where, kind):
        root = where / 'root'; shutil.rmtree(root, ignore_errors=True); (root / 'native/farm_crops').mkdir(parents=True); (root / 'native/build/farm_crops').mkdir(parents=True)
        shutil.copy(self.own / 'against_reference.py', root / 'native/farm_crops'); shutil.copy(where / 'farm_crops', root / 'native/build/farm_crops'); t = where / 'tmp'; t.mkdir(exist_ok=True)
        p = call([sys.executable, '-B', root / 'native/farm_crops/against_reference.py', 7, 3000, self.root / 'reference/farms'], cwd=where, seconds=7200, env={**os.environ, 'TMPDIR': str(t)})
        m = re.search(r'(\d+) of (\d+) differ', p.stdout); return dict(name='second program', code=p.returncode, wrong=int(m[1]) if m else -1, asked=int(m[2]) if m else 0, first=p.stdout.splitlines()[:4], last=(p.stdout + p.stderr).splitlines()[-3:])
    def prepare(self, here):
        f = here / 'questions.pickle'
        if f.exists(): return
        sys.path.insert(0, str(self.root / 'reference/farms')); import importlib.util, made_up
        s = importlib.util.spec_from_file_location('examples_f', self.own / 'examples.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); made_up.KINDS[:] = [k for k in made_up.KINDS if k[0] in self.KINDS]
        names = {}; exec('def flat' + (self.own / 'against_reference.py').read_text().split('def flat')[1].split('def expected')[0], names)
        q = self.lines(m) + [' '.join(map(str, names['question'](kind, c))) for kind, c, _ in made_up.cases(self.SEED, self.NUMBER // 5)]
        f.write_bytes(pickle.dumps((q, self.ask(here / 'base/farm_crops', q))))
    def lines(self, m): return [x for _, x, _ in m.E if len(x) < 1_000_000]
PROOFS = dict(villages=Villages, village_texts=VillageTexts, gamma=Gamma, indices=Indices, farm_crops=FarmCrops)
