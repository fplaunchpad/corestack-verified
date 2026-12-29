"""36 changes to native/spei. usage: changes.py COPY MINE.py [PART OF A NAME] ; COPY has native/build/spei from build.sh, and Mathlib unpacked by lean/check.py keep for those of curve_spec.
CODE: in the definition, which is the code. PLAIN: in the second statement. ALIKE: in both, in the laws, and in what Lean reads.
For each: which file of the laws refuses, and with which message; for ALIKE also contract.ml, words.ml, premises.ml each alone, examples.py, and lean/check.py; then the program is linked with the proofs on
trust and compared with MINE.py, which shows a wrong answer."""
import os, pathlib, re, shutil, subprocess, sys, csv
root = pathlib.Path(sys.argv[1]).resolve(); mine = pathlib.Path(sys.argv[2]).resolve(); part = sys.argv[3] if len(sys.argv) > 3 else ''
nat = root / 'native'; here = nat / 'spei'; built = nat / 'build/spei'; voxc = nat / 'areas/voxc'; os.environ.setdefault('VOX', str(root / '.tools/vox/_install/bin/ocamlopt'))
ALL = [pathlib.Path(x).name for x in (here / 'order.txt').read_text().split()]
def e(f, *p): return [(f, a, b) for a, b in p]
cs, ix, ra, pr, pc, px, ru, cu, il, ll, rl, sl = 'curve_of_spec index_spec range_spec plain_range plain_curve plain_index rule_plain curve_spec index_laws list_laws range_laws sum_laws'.split()
CODE = {
 'A1 11 months for 12': e(ix, ('sums_of k [] q.balance in entries', 'sums_of (if k = 12Z then 11Z else k) [] q.balance in entries')),
 'A2 the reference by the year from July': e(cs, ('q.first + i / 12Z', 'q.first + (i + 6Z) / 12Z')),
 'A3 t near 1 has reason 4 too': e(cs, ('Curve_spec.size_of bent = Curve_spec.under m apart', 'Curve_spec.under m apart - Curve_spec.size_of bent <= 1Z')),
 'A4 the sine of m - 1 sums': e(cs, ('Curve_spec.sine_for m apart bent', 'Curve_spec.sine_for (m - 1Z) apart bent')),
 'A5 no sums behind the table': e(ix, ('[] -> summed_edges s k n', '[] -> []')),
 'A6 above all edges is far': e(ix, ('[] -> Some (k - 1Z)', '[] -> Some (k - 2Z)')),
 'A7 m without the missing month': e(ix, ('without 1Z c.many_', 'without 1Z (c.many_ - 1Z)')),
 'A8 r a little above 0 is beyond': e(ix, ('c.bent <= 0Z then', 'c.bent <= 1Z then')),
 'A9 the last June is left out': e(ix, ('12Z <= i && i mod 12Z = 5Z', '12Z <= i && i < n - 6Z && i mod 12Z = 5Z')),
 'A10 the curve of the month before': e(ix, ('if c <= 0Z then x', 'if c <= 1Z then x')),
 'A11 half years are enough': e(ra, ('n mod 12Z = 6Z', 'n mod 6Z = 0Z')),
 'A12 the line of four edges at once': e(ix, ('if Curve_spec.is_reached g e then last_reached e (k + 1Z) r', 'if Curve_spec.is_reached (g + 1_000_000_000_000_000_000_000_000_000_000Z) e then last_reached e (k + 1Z) r')),
}
PLAIN = {
 'B1 no lower end of an index': e(px, ('0Z - q.far <= z && z <= q.far &&', 'z <= q.far &&')),
 'B2 no upper end of an index': e(px, ('0Z - q.far <= z && z <= q.far &&', '0Z - q.far <= z &&')),
 'B3 reason 5 beyond the curve too': e(px, ('else if not (beyond (month_at q k i)) && some_open', 'else if some_open')),
 'B4 any open edge': e(px, ('((all_reached q.scale e (0Z - q.far) (j - 1Z) && is_open q.scale e j)', '(is_open q.scale e j')),
 'B5 only the last month has to be there': e(pc, ('if all_there q.balance (month_of q c y) k then', 'if known_at q.balance (month_of q c y) then')),
 'B6 all but two are equal': e(pc, ('(amount_of l - 1Z)', '(amount_of l - 2Z)')),
 'B7 the middle one counts once': e(pc, ('most - 2Z * middle + least', 'most - middle + least')),
 'B8 reason 5 at any time': e(px, ('gives a (o + 1Z) why &&', '(gives a (o + 1Z) why || gives a (o + 1Z) 5Z) &&')),
 'B9 the last December is not said': e(px, ('3Z 2Z 3Z (4Z * y)', '3Z 2Z 3Z (4Z * y - 1Z)')),
 'B10 any months behind the years': e(pr, (' || amount_of q.balance <> 12Z * years q + 6Z', '')),
 'B11 more behind a 2': e(ru, ('Plain.alone a 2Z', 'Plain.gives a 0Z 2Z')),
 'B12 the edge of k is that of -k': e(px, ('edge_above s (1Z - k)', 'edge_above s (0Z - k)')),
}
def alike(*l): return [x for y in l for x in y]
ALIKE = {
 'C1 r = 0 is within the curve': alike(e(ix, ('c.bent <= 0Z then', 'c.bent < 0Z then')), e(px, ('n.three <= 0Z', 'n.three < 0Z'))),
 'C2 t with m - 1': e(cu, ('= (m - 2Z) * l2', '= (m - 1Z) * l2')),
 'C3 y with m': e(cu, ('(m * s - b0) * (m - 1Z)', '(m * s - b0) * m')),
 'C4 another place to fold': e(cu, ('if 2Z * size_of l3 <= under m l2 then sine_of', 'if 3Z * size_of l3 <= under m l2 then sine_of')),
 'C5 t up to a millionth is 0, as in the R package': e(cu, ('if l3 = 0Z then ahead', 'if 1_000_000Z * size_of l3 <= under m l2 then ahead')),
 'C6 few doublings of ln': e(cu, ('ln_up p q 160Z else 0Z - ln_up q p 160Z', 'ln_up p q 60Z else 0Z - ln_up q p 60Z')),
 'C7 February, May, August and November': alike(e(ix, ('i mod 3Z = 2Z', 'i mod 3Z = 1Z'), ('c mod 3Z = 2Z', 'c mod 3Z = 1Z')), e(px, ('3Z 2Z 3Z (4Z * y)', '3Z 1Z 3Z (4Z * y)')), [(ll, 'k = 3Z then 2Z else 17Z', 'k = 3Z then 1Z else 17Z'), (ll, 'k = 3Z then i / 3Z else', 'k = 3Z then (i + 1Z) / 3Z else'), (ll, 'row_right q 3Z 2Z 3Z', 'row_right q 3Z 1Z 3Z'), (ll, 'row_places q 3Z 2Z 3Z', 'row_places q 3Z 1Z 3Z'), (ll, '3Z 2Z 3Z (4Z * y) a b', '3Z 1Z 3Z (4Z * y) a b'), (ll, 'i = 3Z * (i / 3Z) + i mod 3Z', 'i + 1Z = 3Z * ((i + 1Z) / 3Z) + (i + 1Z) mod 3Z && 0Z <= (i + 1Z) mod 3Z && (i + 1Z) mod 3Z < 3Z && i = 3Z * (i / 3Z) + i mod 3Z')]),
 'C8 Size and Year change numbers': alike(e(ra, ('then 11Z', 'then 12Z'), ('q.since <= q.until) then 12Z', 'q.since <= q.until) then 11Z')), e(pr, ('code = 11Z', 'code = 99Z'), ('code = 12Z', 'code = 11Z'), ('code = 99Z', 'code = 12Z'))),
 'C9 far up to 9 a / b': alike(e(ra, ('8Z * q.scale.a', '9Z * q.scale.a')), e(px), e(pr, ('8Z * q.scale.a', '9Z * q.scale.a')), e(il, ('8Z * q.scale.a', '9Z * q.scale.a'))),
 'C10 a up to 10,000': alike(e(ra, ('q.scale.a 1_000Z', 'q.scale.a 10_000Z')), e(pr, ('q.scale.a 1_000Z', 'q.scale.a 10_000Z')), e(rl, ('q.scale.a 1_000Z', 'q.scale.a 10_000Z'))),
 'C11 t with the other sign': alike(e(cs, ('let bent = bent_of m s in', 'let bent = 0Z - bent_of m s in')), e(px, ('three = 2Z * threes l', 'three = 0Z - 2Z * threes l')),
    e(il, ('v.bent = 2Z * threes l', 'v.bent = 0Z - 2Z * threes l'), ('reason_of_def q.least m (pairs l) (2Z * threes l); Curve_spec.size_of_def (2Z * threes l)', 'reason_of_def q.least m (pairs l) (0Z - 2Z * threes l); Curve_spec.size_of_def (0Z - 2Z * threes l)'))),
 'C12 an index of far is cut': alike(e(ix, ('q.far < k then', 'q.far <= k then')), e(px, ('z <= q.far && all', 'z < q.far && all'), ('(0Z - q.far) (q.far + 1Z)))', '(0Z - q.far) q.far))'))),
}
def folder(name): d = root / 'work' / name.split()[0]; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); return d
def run(d, f, *w): return subprocess.run([voxc, '-O3', *(w or ('-w', '+228-222', '-warn-error', '+228')), '-c', f'{f}.ml'], cwd=d, capture_output=True, text=True)
def said(r):
    if r.returncode == 0: return ''
    t = r.stderr; i = t.find('Error'); return ' '.join(t[i:].split())[:110] + ' [line ' + ''.join(re.findall(r'lines? (\d+)', t[:i])[-1:]) + ']'
def one(kind, name, changes):
    d = folder(name); text = {}
    for f, a, b in changes:
        t = text.get(f, (here / f'{f}.ml').read_text())
        if t.count(a) != 1 and not (f in (il, ll, 'pair_laws', rl) and a in t): return f'NOT ONCE ({t.count(a)}) {f}: {a}'
        text[f] = t.replace(a, b)
    first = min(ALL.index(f) for f in text); again = ALL[first:]
    for x in built.iterdir():
        if x.suffix in ('.ml', '.mli') or x.suffix in ('.cmi', '.cmx', '.o') and x.stem not in again: shutil.copy2(x, d)
    for f, t in text.items(): (d / f'{f}.ml').write_text(t)
    out = {}
    for f in again:                              # every file is tried; one that is refused is taken on trust, so that a later law or equation is asked too
        r = run(d, f)
        if r.returncode:
            out[f] = said(r); r = run(d, f, '-smt-assume-verified', '-w', '-a')
            if r.returncode: out[f] += ' NOT EVEN ON TRUST ' + said(r); break
        if kind != 'ALIKE' and f == again[-1]: break
    if kind == 'ALIKE':
        for f in ('contract', 'words', 'premises'):
            if m := said(run(d, f)): out[f] = m
    wrong = ''
    if kind != 'PLAIN':
        l = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'spei'], cwd=d, capture_output=True, text=True)
        if l.returncode: wrong = 'not linked ' + l.stderr[-200:]
        else:
            r = subprocess.run([sys.executable, '-I', '-B', here / 'examples.py', d / 'spei', '40'], capture_output=True, text=True); wrong = 'examples.py: ' + ' | '.join((r.stdout + r.stderr[-200:]).split('\n')[:2])[:330] if r.returncode else 'examples.py sees nothing'
            r = subprocess.run([sys.executable, '-I', '-B', mine, d / 'spei', '5', '150'], capture_output=True, text=True); wrong += ' // own program: ' + (r.stdout + r.stderr[-200:]).strip().split('\n')[-1][-22:]
    if cu in text and (nat / 'build/spei_lean/mathlib/done').exists():
        r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'{cu}.ml={d}/{cu}.ml', f'out={d}/lean'], capture_output=True, text=True); out['lean'] = ' '.join((r.stdout + r.stderr).split('Lean', 1)[0].split())[:10] + ' '.join(re.findall(r'\w+\.lean:\d+:\d+: error[^\n]*', r.stdout)[:1])[:200] + ' ' + r.stdout.strip().split('\n')[-1]
    shutil.rmtree(d); return ' ## '.join(f'{k}: {v}' for k, v in out.items()) or 'NOTHING REFUSES', wrong
if __name__ == '__main__':
    rows = []
    for kind, l in (('CODE', CODE), ('PLAIN', PLAIN), ('ALIKE', ALIKE)):
        for name, c in l.items():
            if part and not re.search(part, name): continue
            print(kind, name, '=>', *(x if isinstance(x := one(kind, name, c), tuple) else (x,)), sep='\n   ', flush=True)
