"""36 changes to native/spei: changes.py COPY [NAME ...]. COPY is an unpacked copy of the repository in which native/spei/build.sh has run, with Mathlib unpacked for
lean/check.py. Only the changed files and those behind them are compiled again. Writes changes.csv beside this file when all are run.
D: the definition, which is the code. S: the second statement. E: everywhere alike, so also the laws, the equations of words.ml and model.py."""
import csv, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; root = pathlib.Path(sys.argv[1]).resolve(); native = root / 'native'; built = native / 'build/spei'
sys.path.insert(0, str(here)); import own
voxc = native / 'areas/voxc'; order = [x.split('/')[-1] for x in (native / 'spei/order.txt').read_text().split()] + ['contract', 'words', 'letters', 'premises']
C, I, R, PM, PI_, PC, PR, W, MODEL = 'curve_of_spec', 'index_spec', 'range_spec', 'plain_month', 'plain_index', 'plain_curve', 'plain_range', 'words', 'model.py'
CS = 'curve_spec'
CHANGES = {
 'D1': ('SPEI-3 also for March of the last half year', [(I, 'if k = 3Z then i < n - 6Z', 'if k = 3Z then i < n - 3Z')]),
 'D2': ('December counts to the next year', [(C, 'q.first + i / 12Z in', 'q.first + (i + 1Z) / 12Z in')]),
 'D3': ('at the end of the edges the index is one lower', [(I, '[] -> Some (k - 1Z)', '[] -> Some (k - 2Z)')]),
 'D4': ('an index of exactly far is marked as cut', [(I, 'else if q.far < k then', 'else if q.far <= k then')]),
 'D5': ('reason 3 before 2', [(C, 'if m < least then 2Z else if apart = 0Z then 3Z', 'if apart = 0Z then 3Z else if m < least then 2Z')]),
 'D6': ('t = -1 is no reason', [(C, 'Curve_spec.size_of bent = Curve_spec.under m apart', 'bent = Curve_spec.under m apart')]),
 'D7': ('m is 0 for a missing sum', [(I, 'None -> without 1Z c.many_', 'None -> without 1Z 0Z')]),
 'D8': ('the table also for b above 1', [(I, 'if s.a = 100Z * s.b then', 'if s.a = 100Z then')]),
 'D9': ('a sum of fewer months at the begin', [(C, 'match l with [] -> None | v :: r -> (match v', 'match l with [] -> Some sum | v :: r -> (match v')]),
 'D10': ('m - 1 for m - 2 in L3', [(C, '6Z * (m - 2Z) * by_place', '6Z * (m - 1Z) * by_place')]),
 'D11': ('a reference of one year is refused', [(R, 'q.since <= q.until', 'q.since < q.until')]),
 'D12': ('Balance before Year', [(R, "else if not (in_ 1Z q.first 9_000Z && in_ 1Z q.since 9_999Z && in_ 1Z q.until 9_999Z && q.since <= q.until) then 12Z\n  else if not (values_in q.balance) then 13Z", "else if not (values_in q.balance) then 13Z\n  else if not (in_ 1Z q.first 9_000Z && in_ 1Z q.since 9_999Z && in_ 1Z q.until 9_999Z && q.since <= q.until) then 12Z")]),
 'S1': ('the mark is free when there is no index', [(PI_, 'else is_none a o && gives a (o + 2Z) 0Z', 'else is_none a o')]),
 'S2': ('only the last edge has to be reached', [(PM, 'z <= far && all_reached a b e (0Z - far) z', 'z <= far && all_reached a b e z z')]),
 'S3': ('the number of values is free', [(PI_, 'size a = 1Z + 68Z * y && all_entries', '1Z + 68Z * y <= size a && all_entries')]),
 'S4': ('beyond the curve reason 5 is asked too', [(PM, 'not (beyond l s) && some_open', 'some_open')]),
 'S5': ('the edge of far + 1 cannot be open', [(PM, ': bool = j <= far + 1Z && ((all', ': bool = j <= far && ((all')]),
 'S6': ('reason 4 when two differ', [(PC, 'some_stands l l (amount_of l - 1Z)', 'some_stands l l (amount_of l - 2Z)')]),
 'S7': ('the last year is no reference', [(PC, 'if q.until < y then [] else', 'if q.until <= y then [] else')]),
 'S8': ('far of exactly 8 a / b is refused', [(PR, '8Z * q.scale.a < q.far * q.scale.b', '8Z * q.scale.a <= q.far * q.scale.b')]),
 'S9': ('-far with the mark is always right', [(PM, 'cut = 1Z && z = 0Z - far && Curve_spec.is_missed (edge a b (0Z - far)) e', 'cut = 1Z && z = 0Z - far')]),
 'S10': ('the first month of a sum may be missing', [(PC, ': bool = k <= 0Z || (known_at', ': bool = k <= 1Z || (known_at')]),
 'S11': ('m of exactly least is too few', [(PI_, 'amount_of l < q.least then 2Z', 'amount_of l <= q.least then 2Z')]),
 'S12': ('m is free', [(PI_, 'gives a (o + 1Z) why && gives a (o + 3Z) (amount_of (reference q k (i mod 12Z)))\n  && ', 'gives a (o + 1Z) why\n  && ')]),
 'E1': ('beyond the curve the other end', [(I, 'if 0Z < c.bent then 0Z - q.far - 1Z else q.far + 1Z', 'if 0Z < c.bent then q.far + 1Z else 0Z - q.far - 1Z'), (PM, 'if 0Z < threes l then 0Z - far else far', 'if 0Z < threes l then far else 0Z - far'),
    ('index_laws', 'let z = if 0Z < v.bent then 0Z - far - 1Z else far + 1Z in let w = if 0Z < v.bent then 0Z - far else far in', 'let z = if 0Z < v.bent then far + 1Z else 0Z - far - 1Z in let w = if 0Z < v.bent then far else 0Z - far in'),
    (W, 'if 0Z < Plain_month.threes l then 0Z - far else far', 'if 0Z < Plain_month.threes l then far else 0Z - far'), (MODEL, '(-far if t > 0 else far), 0, 1', '(far if t > 0 else -far), 0, 1')]),
 'E2': ('January to June of the last half year are never in the reference', [(C, 'i mod 12Z = c && (let year', 'i mod 12Z = c && i < many q.balance - 6Z && (let year'), (PC, 'else if all_there q.balance (month_of q c y) k then', 'else if month_of q c y < amount_of q.balance - 6Z && all_there q.balance (month_of q c y) k then'),
    ('sum_laws', 'chosen_is q k c (i + 1Z) r; year_moves q c i; is_chosen_def q c i;', 'chosen_is q k c (i + 1Z) r; year_moves q c i; is_chosen_def q c i; many_is q.balance;'),
    (W, 'else if Plain_curve.all_there q.Asked_spec.balance (Plain_curve.month_of q c y) k then', 'else if Plain_curve.month_of q c y < Plain_range.amount_of q.Asked_spec.balance - 6Z && Plain_curve.all_there q.Asked_spec.balance (Plain_curve.month_of q c y) k then'),
    (MODEL, 'for j in range(c, months, 12)', 'for j in range(c, months - 6, 12)')]),
 'E3': ('`from` above 9,000 is refused', [(R, 'in_ 1Z q.since 9_999Z', 'in_ 1Z q.since 9_000Z'), (PR, 'off 1Z q.since 9_999Z', 'off 1Z q.since 9_000Z'), ('range_laws', 'is_there 1Z q.since 9_999Z', 'is_there 1Z q.since 9_000Z'), (W, 'Plain_range.off 1Z q.Asked_spec.since 9_999Z', 'Plain_range.off 1Z q.Asked_spec.since 9_000Z'),
    (MODEL, '1 <= since <= until <= 9999', '1 <= since <= until <= 9999 and since <= 9000')]),
 'E4': ('reason 3 before 2 when some sums are there', [(C, 'if m < least then 2Z else if apart = 0Z then 3Z', 'if m < least && (m = 0Z || apart <> 0Z) then 2Z else if apart = 0Z then 3Z'), (PI_, 'else if amount_of l < q.least then 2Z', 'else if amount_of l < q.least && (amount_of l = 0Z || not (all_equal l)) then 2Z'),
    ('index_laws', 'v.no = (if amount_of l < q.least then 2Z', 'v.no = (if amount_of l < q.least && (amount_of l = 0Z || not (all_equal l)) then 2Z'), (W, 'else if Plain_range.amount_of l < q.Asked_spec.least then 2Z', 'else if Plain_range.amount_of l < q.Asked_spec.least && (Plain_range.amount_of l = 0Z || not (Plain_curve.all_equal l)) then 2Z'),
    (MODEL, 'if len(l) < least: return 2', 'if len(l) < least and len(set(l)) != 1: return 2')]),
 'E5': ('reason 3 before 1', [(I, 'None -> without 1Z c.many_', 'None -> without (if c.no = 3Z then 3Z else 1Z) c.many_'), (PI_, 'if not (all_there q.balance i k) then 1Z', 'if not (all_there q.balance i k) then (if q.least <= amount_of l && all_equal l then 3Z else 1Z)'),
    ('index_laws', 'without_def 1Z v.many_;', 'without_def 1Z v.many_; without_def 3Z v.many_;'), (W, 'if not (Plain_curve.all_there q.Asked_spec.balance i k) then 1Z', 'if not (Plain_curve.all_there q.Asked_spec.balance i k) then (if q.Asked_spec.least <= Plain_range.amount_of l && Plain_curve.all_equal l then 3Z else 1Z)'),
    (MODEL, '(None, 1, 0) if sums[i] is None', '(None, 3 if curves[c] == 3 else 1, 0) if sums[i] is None')]),
 'E6': ('reason 4 before 1', [(I, 'None -> without 1Z c.many_', 'None -> without (if c.no = 4Z then 4Z else 1Z) c.many_'), (PI_, 'if not (all_there q.balance i k) then 1Z', 'if not (all_there q.balance i k) then (if q.least <= amount_of l && not (all_equal l) && all_but_one l then 4Z else 1Z)'),
    ('index_laws', 'without_def 1Z v.many_;', 'without_def 1Z v.many_; without_def 4Z v.many_;'), (W, 'if not (Plain_curve.all_there q.Asked_spec.balance i k) then 1Z', 'if not (Plain_curve.all_there q.Asked_spec.balance i k) then (if q.Asked_spec.least <= Plain_range.amount_of l && not (Plain_curve.all_equal l) && Plain_curve.all_but_one l then 4Z else 1Z)'),
    (MODEL, '(None, 1, 0) if sums[i] is None', '(None, 4 if curves[c] == 4 else 1, 0) if sums[i] is None')]),
 'E7': ('the table also for b above 1', [(I, 'if s.a = 100Z * s.b then', 'if s.a = 100Z then'), (PM, 'if a = 100Z * b then', 'if a = 100Z then'), ('index_laws', 's.a <> 100Z * s.b', 's.a <> 100Z'), ('index_laws', 's.a = 100Z * s.b', 's.a = 100Z'),
    (W, 'if a = 100Z * b then', 'if a = 100Z then'), (MODEL, 'g = edge(F((2 * k - 1) * b, 2 * a))', 'g = edge(F((2 * k - 1) * (1 if a == 100 else b), 2 * a))')]),
 'E8': ('t with the other sign', [(C, 'let bent = bent_of m s in', 'let bent = 0Z - bent_of m s in'), (PM, '(pairs l) (2Z * threes l) (Curve_spec.sine_for (count_of l) (pairs l) (2Z * threes l))', '(pairs l) (0Z - 2Z * threes l) (Curve_spec.sine_for (count_of l) (pairs l) (0Z - 2Z * threes l))'),
    (PM, '(sum_all l) (pairs l) (2Z * threes l) <= 0Z', '(sum_all l) (pairs l) (0Z - 2Z * threes l) <= 0Z'), (PM, 'if 0Z < threes l then 0Z - far else far', 'if threes l < 0Z then 0Z - far else far'),
    ('index_laws', 'v.bent = 2Z * threes l', 'v.bent = 0Z - 2Z * threes l'), ('index_laws', 'Curve_spec.size_of_def (2Z * threes l);', 'Curve_spec.size_of_def (0Z - 2Z * threes l);'), ('index_laws', 'reason_of_def q.least m (pairs l) (2Z * threes l)', 'reason_of_def q.least m (pairs l) (0Z - 2Z * threes l)'),
    (W, '(Plain_month.pairs l) (2Z * Plain_month.threes l)', '(Plain_month.pairs l) (0Z - 2Z * Plain_month.threes l)'), (W, 'if 0Z < Plain_month.threes l then 0Z - far else far', 'if Plain_month.threes l < 0Z then 0Z - far else far'),
    (W, 'Plain_month.is_spread (Plain_month.count_of l) (Plain_month.pairs l) (0Z - 2Z', 'Plain_month.is_spread (Plain_month.count_of l) (Plain_month.pairs l) (2Z'), (MODEL, 't = l3 / l2;', 't = -l3 / l2;')]),
 'E9': ('no margin: an edge is reached or missed by the two numbers alone', [(CS, '1_000_000_000_000_000_000_000Z\n', '0Z\n'), (CS, 'e + margin () <= edge', 'e + margin () < edge')]),
 'E10': ('a margin of 10^-11, so reason 5 more often than the rule allows', [(CS, '1_000_000_000_000_000_000_000Z\n', '10_000_000_000_000_000_000_000_000Z\n')]),
 'E11': ('for 12 months the reference begins a year later, as in SPEI 1.7', [(C, 'let[@def] is_chosen (q : question) (c : t) (i : t) : bool = i mod 12Z = c && (let year = q.first + i / 12Z in q.since <= year', 'let[@def] is_chosen (q : question) (k : t) (c : t) (i : t) : bool = i mod 12Z = c && (let year = q.first + i / 12Z in begins q k <= year'),
    (C, 'let[@def] is_chosen', 'let[@def] begins (q : question) (k : t) : t = if k = 12Z then q.since + 1Z else q.since\nlet[@def] is_chosen'), (C, 'chosen (q : question) (c : t)', 'chosen (q : question) (k : t) (c : t)'), (C, 'is_chosen q c i then', 'is_chosen q k c i then'), (C, 'chosen q c (i', 'chosen q k c (i'), (C, 'curve_of (q : question) (c : t)', 'curve_of (q : question) (k : t) (c : t)'), (C, 'chosen q c 0Z l', 'chosen q k c 0Z l'),
    (I, 'curve_of q c sums', 'curve_of q k c sums'), (PC, 'by_years q k c q.since', 'by_years q k c (if k = 12Z then q.since + 1Z else q.since)'), (W, 'Plain_curve.by_years q k c q.Asked_spec.since)', 'Plain_curve.by_years q k c (if k = 12Z then q.Asked_spec.since + 1Z else q.Asked_spec.since))'),
    ('sum_laws', 'chosen q c', 'chosen q k c'), ('sum_laws', 'chosen_def q c', 'chosen_def q k c'), ('sum_laws', 'latest q.since', 'latest (begins q k)'), ('sum_laws', 'latest_def q.since', 'latest_def (begins q k)'), ('sum_laws', 'reference_def q k c; year', 'reference_def q k c; begins_def q k; year'), ('sum_laws', 'if q.since < q.first then no_years_early q k c q.since', 'if begins q k < q.first then no_years_early q k c (begins q k)'),
    ('index_laws', 'curve_of q c', 'curve_of q k c'), ('index_laws', 'curve_of_def q c', 'curve_of_def q k c'), ('index_laws', 'years_within q k c q.since', 'years_within q k c q.since; years_within q k c (q.since + 1Z)'), ('list_laws', 'curve_of q (', 'curve_of q k ('),
    (MODEL, 'since <= first', 'since + (k == 12) <= first')]),
 'E12': ('90 terms for each edge', [(CS, 'else if 2Z * top <= 17Z * low then 170Z else 320Z', 'else 90Z')]),
}
def compile_(work, names, trust=()):
    """The first file that is refused, and what is said."""
    for m in names:
        lib = m in ('vox_sequence', 'vox_int_sequence', 'vox_iarray', 'vox_string_view', 'borrow_iarray', 'real_spec', 'walk_spec', 'maps_spec')
        r = subprocess.run([voxc, '-O3', '-w', '-222-228' if lib else '+228-222', *(['-smt-assume-verified'] if m in trust or '*' in trust else ['-warn-error', '+228']), '-c', f'{m}.ml'], cwd=work, capture_output=True, text=True)
        if r.returncode: return m, r.stderr
def kind(said):
    if re.search('returned unknown|canceled|resource limit|timed out|timeout', said): return 'the solver gave up'
    if re.search('counterexample|not satisfied|invalid|refute|could not|cannot prove|cannot be proved|falsif', said, re.I): return 'counterexample' if 'ounterexample' in said else 'proof'
    return 'other: ' + ' '.join(said.split())[-160:]
def link(work, to):
    names = order[:order.index('text_laws')]; r = subprocess.run([voxc, '-O3', '-w', '-222-228', *(f'{m}.cmx' for m in names), 'run.ml', '-o', to], cwd=work, capture_output=True, text=True); assert r.returncode == 0, r.stderr
ASK = [q for s in (5, 6) for q in own.questions(350, s) if len(q) < 160]
def smallest(program, work):
    """The shortest question that the program answers otherwise than own.py, with its first wrong entry."""
    global RIGHT
    if 'RIGHT' not in globals(): RIGHT = [own.answer(q) for q in ASK + EXTRA]
    qs = ASK + EXTRA; (work / 'i').write_text(''.join(' '.join('M' if x is None else str(x) for x in q) + '\n' for q in qs))
    try: r = subprocess.run([program, work / 'i', work / 'o'], capture_output=True, timeout=300)
    except subprocess.TimeoutExpired: return 'runs without end'
    if r.returncode: return f'ends with {r.returncode}'
    found = []
    for q, (want, five), line in zip(qs, RIGHT, (work / 'o').read_text().split('\n')):
        got = [None if w == 'M' else int(w) for w in line.split()]
        if len(got) != len(want): found.append((len(q), f'{q}: {len(got)} values and not {len(want)}, first {got[0]} and not {want[0]}')); continue
        bad = [j for j in range(len(want)) if got[j] != want[j]]
        bad = [j for j in bad if not (j and got[(j - 1) // 4 * 4 + 2] == 5 and five[(j - 1) // 4])]
        if bad: e = (bad[0] - 1) // 4; at = 1 + 4 * e; found.append((len(q), f'{q}: entry {e} is {got[at:at + 4]} and not {want[at:at + 4]}' if want[0] == 0 else f'{q}: {got[0]} and not {want[0]}'))
    return f'{len(found)} of {len(qs)} questions; ' + min(found)[1] if found else ''
Z = lambda n: [0] * n
def jan(l): return [x for i, v in enumerate(l) for x in [v] + Z(5 if i == len(l) - 1 else 11)]
EXTRA = [[9000, 9001, 9001, 4, 100, 1, 800, *Z(18)], [2001, 2001, 2003, 4, 100, 1, 800, *Z(18)], [2001, 2001, 2004, 4, 100, 1, 800, None, *Z(53)], [2001, 2001, 2004, 4, 100, 1, 800, 0, None, *Z(10), *jan([0, 0, 7, 0, 0])], [2001, 2001, 2005, 4, 100, 1, 800, *jan([1, 2, 3, 4, 6])],
    [2001, 2002, 2005, 4, 100, 1, 800, *jan([1, 2, 3, 4, 6])], [2001, 2001, 2005, 4, 100, 2, 400, *jan([1, 2, 3, 4, 6, 0])], [2001, 2001, 2004, 4, 100, 1, 800, None, *Z(11), *jan([0, 0, 0, 7, 0, 0])], [2001, 2001, 2005, 4, 100, 1, 800, None, *Z(11), *jan([0, 0, 0, 7, 0, 0])]]
def run(name):
    said, patches = CHANGES[name]; work = here / 'work' / name; shutil.rmtree(work, ignore_errors=True); shutil.copytree(built, work); model = (native / 'spei/model.py').read_text(); changed = set()
    for f, old, new in patches:
        if f == MODEL: assert old in model, old; model = model.replace(old, new); continue
        t = (work / f'{f}.ml').read_text(); assert old in t, (name, f, old); (work / f'{f}.ml').write_text(t.replace(old, new))
        if old != new: changed.add(f)
    first = min(order.index(f) for f in changed); names = order[first:]; proof = ''; trust = []; refused = []
    while True:
        r = compile_(work, names, trust)
        if not r: break
        m, text = r; (work / f'{m}.said').write_text(text); k = kind(text); refused.append(f'{m}: {k}'); trust.append(m); names = order[order.index(m):]
        if not k.startswith('the solver gave up') and name[0] != 'E': break
        if k.startswith('other'): break
    # The program with the change, without its proofs, for a wrong answer.
    result = ''
    if name[0] != 'S':
        r = compile_(work, order[first:order.index('text_laws')], ['*']); result = 'does not compile: ' + r[1][-200:] if r else (link(work, 'changed'), smallest(work / 'changed', work))[1]
    tests = lean = marks = ''
    if name[0] == 'E' and not result.startswith('does not'):
        t = work / 'tests'; t.mkdir(); (t / 'model.py').write_text(model); shutil.copy(native / 'spei/examples.py', t)
        r = subprocess.run([sys.executable, '-I', '-B', t / 'examples.py', work / 'changed'], capture_output=True, text=True); tests = 'examples.py: ' + (r.stdout + r.stderr).strip().split('\n')[-1][:230]
        w = [f'{m}.ml' for m in order]; i = w.index('text_laws.ml'); shared = ['real_spec.ml', 'walk_spec.ml', 'maps_spec.ml']
        mine = [x for x in w if x not in shared and not x.startswith(('vox_', 'borrow_'))]
        r = subprocess.run([sys.executable, '-I', '-B', native / 'spei/marks.py', *mine, '--', *shared, '--', 'words.ml', 'letters.ml', '--', *'plain.ml common_plain.ml plain_range.ml plain_curve.ml plain_month.ml plain_index.ml rule_plain.ml -- text_spec.ml text_laws.ml whole_laws.ml asked_spec.ml -- Question_spec.reply Table_spec.known_edges Curve_spec.edge_by_sums Curve_spec.is_reached Curve_spec.is_missed Curve_spec.exponent Curve_spec.sine_for Curve_spec.r_top'.split()], cwd=work, capture_output=True, text=True)
        marks = 'marks.py: ' + (r.stdout + r.stderr).strip().split('\n')[-1][:160] if r.returncode else ''
        import os; r = subprocess.run([sys.executable, '-I', '-B', native / 'spei/against_reference.py', '1', '600'], capture_output=True, text=True, env={**os.environ, 'SPEI': str(work / 'changed')}); tests += '; reference/spei: ' + (r.stdout.strip().split('\n')[-1] or r.stderr[-200:])
    if changed & {CS, PM}:
        r = subprocess.run([sys.executable, '-I', '-B', native / 'spei/lean/check.py', 'keep', f'curve_spec.ml={work}/curve_spec.ml', f'plain_month.ml={work}/plain_month.ml', f'out={work}/lean'], capture_output=True, text=True); lines = [l for l in r.stdout.split('\n') if 'rror' in l]
        lean = 'Lean: ' + ('proved' if r.returncode == 0 else 'refused, ' + (re.sub(r'^\S*?(\w+\.lean)', r'\1', lines[0])[:150] if lines else r.stdout[-200:]))
    if not (here / 'keep').exists(): shutil.rmtree(work)
    return [name, {'D': 'definition and code', 'S': 'second statement', 'E': 'everywhere alike'}[name[0]], said, 'yes', '; '.join(refused) or 'nothing in Vox', lean, '; '.join(x for x in (marks, tests) if x), result]
if __name__ == '__main__':
    names = sys.argv[2:] or list(CHANGES); rows = []
    for n in names: rows.append(run(n)); print(' | '.join(rows[-1]).replace(str(here), '')[:1500], '\n', flush=True)
    if not sys.argv[2:]:
        with open(here / 'changes.csv', 'w', newline='') as f: w = csv.writer(f); w.writerow('number where what compiles vox_refuses lean tests wrong_result'.split()); w.writerows(rows)
