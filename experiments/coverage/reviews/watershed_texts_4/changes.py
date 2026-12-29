#!/usr/bin/env python3
"""changes.py COPY OUT.csv [NAME]: plants 24 changes, one at a time, in entries 297, 300 and 306 of COPY/native/watershed_texts, which has been built (COPY/native/build).
D: in the definition alone. S: in the second statement alone. A: everywhere alike, also in what build.sh writes out (words.ml) and in model.py.
A change of D or S has to fail in a proof. A change of A passes every proof, and then entries.py, effects.py, against_entries.py and own.py (beside this file) are asked. Two at a time.
WORDS=no leaves words.ml as it is and asks no test. ENTRIES=FILE takes another entries.py, such as the one with examples.patch, and asks only that."""
import csv, os, pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode = True
copy = pathlib.Path(sys.argv[1]).resolve(); folder = copy/'native/watershed_texts'; built = copy/'native/build/watershed_texts'; me = pathlib.Path(__file__).resolve().parent
rs, rp, rl, as_, ap, al, ss, sp, sl = [f'{a}_{b}.ml' for a in ('rain', 'advice', 'surface') for b in ('spec', 'plain', 'laws')]; W = 'words.ml'; M = 'model.py'
C = {
'D1 a limit belongs to the class below': [(rs, 'limit * mean.under <= mean.top', 'limit * mean.under < mean.top')],
'D2 the farmland names its reason before the class': [(as_, '[ is_not 0Z x.form; is_not 2Z x.form; is_above k.farms (farmland k.one x) ]', '[ is_above k.farms (farmland k.one x); is_not 0Z x.form; is_not 2Z x.form ]')],
'D3 a class of 4 is in range': [(as_, 'column_fits 0Z 3Z 6Z', 'column_fits 0Z 4Z 6Z')],
'D4 the falls as shares are compared after rounding': [(ss, '(Drought_spec.order (lost d * Drought_spec.sum_a 3Z o) (lost o * Drought_spec.sum_a 3Z d))', '(Drought_spec.order (num f.Drought_spec.drop) (num g.Drought_spec.drop))')],
'D5 without a trend the shares are compared': [(ss, 'else if trend.lack <> 0Z then missing trend.lack else if trend.top = 1Z', 'else if trend.lack = 0Z && trend.top = 1Z')],
'D6 the number beside a fall counts all years of the group': [(ss, 'let n = Drought_spec.used 3Z l in put f.Drought_spec.drop (Some n ::', 'let n = Drought_spec.used 3Z l in put f.Drought_spec.drop (Some (Drought_spec.years l) ::')],
'D7 the trend always leaves blank years out': [(ss, '(trend_of 1Z gaps k.crit (single', '(trend_of 1Z 1Z k.crit (single')],
'D8 the share of rabi in the whole of a year is in that of kharif': [(ss, 'put (part 1Z) (put (part 2Z)', 'put (part 1Z) (put (share_of gaps (beside (in_year size w 2Z y l) (in_year size w 1Z y l)))')],
'S1 any answer when the first mean is missing': [(rp, 'bool = shows a 1Z (class_items', 'bool = rain_reason l 9Z <> 0Z || shows a 1Z (class_items')],
'S2 the fourth limit has no range': [(rp, ' || bad_limit l 8Z', '')],
'S3 any answer when the first class of landform is missing': [(ap, 'bool = shows a 1Z (advice_items', 'bool = why l 20Z <> 0Z || shows a 1Z (advice_items')],
'S4 a class of 2 with little said of the farmland': [(ap, 'number_at l (p + 12Z) = 0Z || number_at l (p + 12Z) = 2Z', 'number_at l (p + 12Z) = 0Z || (number_at l (p + 12Z) = 2Z && farm_reason l p = 0Z)')],
'S5 any answer without a trend': [(sp, 'bool = shows a 1Z (surface_items l)', 'bool = (number_at l 9Z = 2Z && kharif_reason l <> 0Z) || shows a 1Z (surface_items l)')],
'S6 weeks of severe drought have the range of an area': [(sp, ' || bad_in_watersheds l 23Z 12Z (number_at l 3Z) (surface_size l) (number_at l 2Z) 0Z 100Z', '')],
'S7 no layer at all is no answer': [(sp, 'if never_a_layer l 1Z then 1Z else 5Z', '5Z')],
'S8 a question on advice may be no question': [('entry_plain.ml', '(Advice_plain.advice_says l a) a', '(Advice_plain.advice_says l a) a || alone a 2Z')],
'A1 with a falling trend too the falls are compared as areas': [(ss, 'else if trend.top = 1Z then by_area', 'else if trend.top <> 0Z then by_area'), (sp, 'number_at l 9Z = 2Z && kharif_trend l = 1Z', 'number_at l 9Z = 2Z && kharif_trend l <> 0Z'),
    (W, 'Plain.number_at l 9Z = 2Z && Surface_plain.kharif_trend l = 1Z', 'Plain.number_at l 9Z = 2Z && Surface_plain.kharif_trend l <> 0Z'), (M, 'said(int(t[0] == 1) if on == 2', 'said(int(t[0] != 0) if on == 2')],
'A2 with a rising trend no answer when a group has no water in kharif': [(ss, 'if trend.top = 1Z then by_area d o f g', 'if trend.top = 1Z && Drought_spec.first_of f.Drought_spec.drop.why g.Drought_spec.drop.why = 0Z then by_area d o f g'),
    (sp, '  if is_by_area l then Figure', '  if is_by_area l && (number_at l 9Z = 1Z || or_else (share_reason d) (share_reason o) = 0Z) then Figure'),
    (sl, 'let area = is_by_area l in let s = if area', 'Drought_spec.first_of_def sx sy; or_else_def sx sy; let area = is_by_area l && (number_at l 9Z = 1Z || or_else sx sy = 0Z) in let s = if area'),
    (W, '      if Surface_plain.is_by_area l then', '      if Surface_plain.is_by_area l && (Plain.number_at l 9Z = 1Z || Plain.or_else (Surface_plain.share_reason d) (Surface_plain.share_reason o) = 0Z) then'),
    (M, 'said(int(t[0] == 1) if on == 2 else on)[-2:]', 'said(int(t[0] == 1 and said(0)[-1] == 0) if on == 2 else on)[-2:]')],
'A3 no layer when the watershed itself has none, whatever the others have': [(ss, 'absent = Latest_spec.no_layer c }', 'absent = (Latest_spec.cell_in c own).why = 1Z }'),
    (sp, '(no_layer_at l (surface_at y 4Z) (number_at l 2Z) && never_a_layer', '(why l (surface_at y 4Z + (number_at l 4Z - 1Z) * surface_size l) = 1Z && never_a_layer'),
    (sl, 'let y = j + i - 1Z in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === no_layer_at q.l (surface_at y 4Z) q.w', 'let y = j + i - 1Z in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === (why q.l (own_surface q.l y) = 1Z)'),
    (sl, 'q.y 1Z y in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === no_layer_at q.l (surface_at y 4Z) q.w', 'q.y 1Z y in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === (why q.l (own_surface q.l y) = 1Z)'),
    (sl, 'cell_in_column l (surface_at j 4Z) (surface_size l) q.w c (number_at l 4Z) end', 'cell_in_column l (surface_at j 4Z) (surface_size l) q.w c (number_at l 4Z); num_is l (own_surface l j) (Latest_spec.cell_in c (number_at l 4Z)) end'),
    (sl, 'never_is q (y + 1Z); ', 'never_is q (y + 1Z); own_surface_def q.l y; '),
    (W, '(Surface_plain.no_layer_at l (Surface_plain.surface_at y 4Z) (Plain.number_at l 2Z) && Surface_plain.never_a_layer', '(Plain.why l (Surface_plain.surface_at y 4Z + (Plain.number_at l 4Z - 1Z) * Surface_plain.surface_size l) = 1Z && Surface_plain.never_a_layer'),
    (M, 'figure = tuple(figure)\n    share = lambda l: cell(row(3', 'figure = tuple(figure)\n    if not year: figure = None, 1 if all(y[3][1] == 1 for y in sheds[w-1][1]) else 5\n    share = lambda l: cell(row(3')],
'A4 with nonzero a year in which the watershed itself has 0 is passed over': [(ss, 'full = Latest_spec.some_filled filled c;', 'full = (Latest_spec.some_filled filled c && not (filled = 0Z && (Latest_spec.cell_in c own).why = 0Z && num (Latest_spec.cell_in c own) = 0Z));'),
    (sp, 'else if some_filled_at l (surface_at y 4Z) (number_at l 2Z) then y', 'else if some_filled_at l (surface_at y 4Z) (number_at l 2Z) && not (number_at l 5Z = 0Z && why l (surface_at y 4Z + (number_at l 4Z - 1Z) * surface_size l) = 0Z && number_at l (surface_at y 4Z + (number_at l 4Z - 1Z) * surface_size l) = 0Z) then y'),
    (sl, 'let y = j + i - 1Z in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w &&', 'let y = j + i - 1Z in x.Latest_spec.full === (some_filled_at q.l (surface_at y 4Z) q.w && not (number_at q.l 5Z = 0Z && why q.l (own_surface q.l y) = 0Z && number_at q.l (own_surface q.l y) = 0Z)) &&'),
    (sl, 'q.y 1Z y in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w &&', 'q.y 1Z y in x.Latest_spec.full === (some_filled_at q.l (surface_at y 4Z) q.w && not (number_at q.l 5Z = 0Z && why q.l (own_surface q.l y) = 0Z && number_at q.l (own_surface q.l y) = 0Z)) &&'),
    (sl, 'cell_in_column l (surface_at j 4Z) (surface_size l) q.w c (number_at l 4Z) end', 'cell_in_column l (surface_at j 4Z) (surface_size l) q.w c (number_at l 4Z); num_is l (own_surface l j) (Latest_spec.cell_in c (number_at l 4Z)) end'),
    (sl, 'latest_is q (y + 1Z); ', 'latest_is q (y + 1Z); own_surface_def q.l y; '),
    (W, 'else if Surface_plain.some_filled_at l (Surface_plain.surface_at y 4Z) (Plain.number_at l 2Z) then y', 'else if Surface_plain.some_filled_at l (Surface_plain.surface_at y 4Z) (Plain.number_at l 2Z) && not (Plain.number_at l 5Z = 0Z && Plain.why l (Surface_plain.surface_at y 4Z + (Plain.number_at l 4Z - 1Z) * Surface_plain.surface_size l) = 0Z && Plain.number_at l (Surface_plain.surface_at y 4Z + (Plain.number_at l 4Z - 1Z) * Surface_plain.surface_size l) = 0Z) then y'),
    (M, 'for y in range(len(sheds[0][1]))]; year, *figure = latest(w, filled, 0, len(sheds), [whole], [])', 'for y in range(len(sheds[0][1]))]; year, *figure = latest(w, filled, 0, len(sheds), [[[(0, 0)]*len(l) if not filled and l[w-1] == (0, 0) else l for l in whole]], [])')],
'A5 broad sloppy and hilly land with unknown farmland has no answer': [(as_, ': cell = Pattern_spec.pattern_state [ is_not 0Z', ': cell = if x.form.why = 0Z && num x.form = 0Z && (farmland k.one x).lack <> 0Z then missing (farmland k.one x).lack else Pattern_spec.pattern_state [ is_not 0Z'),
    (ap, 'bool = is_hilly l p || (farm_reason', 'bool = (is_hilly l p && (number_at l (p + 12Z) = 2Z || farm_reason l p = 0Z)) || (farm_reason'),
    (al, 'let e = farmland k.one x in\n  let c = {', 'num_is l q x.form; missing_def (farm_reason l p); let e = farmland k.one x in\n  let c = {'),
    (W, '(Advice_plain.is_hilly l p || (Advice_plain.farm_reason', '((Advice_plain.is_hilly l p && (Plain.number_at l (p + 12Z) = 2Z || Advice_plain.farm_reason l p = 0Z)) || (Advice_plain.farm_reason'),
    (M, '*state(0, (whole(once[6]), 2, (0, 1)), (whole(once[6]), 2, (2, 1)), above)]', '*((None, crops[0]) if once[6] == (0, 0) and crops[0] else state(0, (whole(once[6]), 2, (0, 1)), (whole(once[6]), 2, (2, 1)), above))]')],
'A6 the farmland is at most 100 percent': [(as_, ': exact = total_of 0Z (single (if one = 1Z then [ x.kharif; x.other; x.two; x.three ] else [ x.kharif; x.two; x.three ]))', ': exact =\n  let e = total_of 0Z (single (if one = 1Z then [ x.kharif; x.other; x.two; x.three ] else [ x.kharif; x.two; x.three ])) in { top = (if 1_000_000Z < e.top then 1_000_000Z else e.top); under = e.under; lack = e.lack }'),
    (ap, ': t = number_at l (p + 4Z) + number_at l (p + 8Z) + number_at l (p + 10Z) + (if number_at l 7Z = 1Z then number_at l (p + 6Z) else 0Z)', ': t =\n  let s = number_at l (p + 4Z) + number_at l (p + 8Z) + number_at l (p + 10Z) + (if number_at l 7Z = 1Z then number_at l (p + 6Z) else 0Z) in if 1_000_000Z < s then 1_000_000Z else s'),
    (W, '(Plain.number_at l (p + 4Z) + Plain.number_at l (p + 8Z) + Plain.number_at l (p + 10Z) + (if Plain.number_at l 7Z = 1Z then Plain.number_at l (p + 6Z) else 0Z))} = Advice', '(let s = Plain.number_at l (p + 4Z) + Plain.number_at l (p + 8Z) + Plain.number_at l (p + 10Z) + (if Plain.number_at l 7Z = 1Z then Plain.number_at l (p + 6Z) else 0Z) in if 1_000_000Z < s then 1_000_000Z else s)} = Advice'),
    (M, 'if single or i != 1)); above', 'if single or i != 1)); crops = (crops[0], min(crops[1] or 0, 10**6), *crops[2:]); above')],
'A7 a limit counts only when those before it are reached': [(rs, 'over mean.lack (is_reached limits.first mean + is_reached limits.second mean + is_reached limits.third mean + is_reached limits.fourth mean)', 'over mean.lack (if is_reached limits.first mean = 0Z then 0Z else if is_reached limits.second mean = 0Z then 1Z else if is_reached limits.third mean = 0Z then 2Z else if is_reached limits.fourth mean = 0Z then 3Z else 4Z)'),
    (rp, '= 4Z - misses l p 5Z - misses l p 6Z - misses l p 7Z - misses l p 8Z', '= if misses l p 5Z = 1Z then 0Z else if misses l p 6Z = 1Z then 1Z else if misses l p 7Z = 1Z then 2Z else if misses l p 8Z = 1Z then 3Z else 4Z'),
    (rl, 'let v = is_reached k.first mean + is_reached k.second mean + is_reached k.third mean + is_reached k.fourth mean in', 'let v = rain_class_at l p in'),
    (W, '(4Z - Rain_plain.misses l p 5Z - Rain_plain.misses l p 6Z - Rain_plain.misses l p 7Z - Rain_plain.misses l p 8Z)', '(if Rain_plain.misses l p 5Z = 1Z then 0Z else if Rain_plain.misses l p 6Z = 1Z then 1Z else if Rain_plain.misses l p 7Z = 1Z then 2Z else if Rain_plain.misses l p 8Z = 1Z then 3Z else 4Z)'),
    (M, 'why or sum(F(a, b) >= l for l in (first_, second, third, fourth))', 'why or next((i for i, l in enumerate((first_, second, third, fourth)) if F(a, b) < l), 4)')],
'A8 the share of the latest surface in an area of 0 is 0': [(ss, 'put surface (put (share_of gaps [ { x = surface; y = area } ])', 'put surface (put (if surface.why = 0Z && area.why = 0Z && num area <= 0Z then known 0Z else share_of gaps [ { x = surface; y = area } ])'),
    (sp, 'Figure (or_else (or_else r (why l (own_area l))) (no_answer_if (area <= 0Z)), 1_000_000Z * v, area)', 'Figure (or_else r (why l (own_area l)), (if area <= 0Z then 0Z else 1_000_000Z * v), if area <= 0Z then 1Z else area)'),
    (sl, '  rounded_put 1_000_000Z (ratio_of gaps one) s v d b2 i2; let b1 = put (share_of gaps one) b2 in let i1 = Figure (s, 1_000_000Z * v, d) :: i2 in', '''  let g = if surface.why = 0Z && area.why = 0Z && num area <= 0Z then known 0Z else share_of gaps one in or_else_def why_ 0Z; over_def why_ 0Z; known_def 0Z;
  (if d <= 0Z then begin rounded_def 1_000_000Z (ratio_of gaps one); over_def why_ (nearest (1_000_000Z * (ratio_of gaps one).top) (ratio_of gaps one).under); missing_def why_; whole_put why_ 0Z g b2 i2 end else rounded_put 1_000_000Z (ratio_of gaps one) s v d b2 i2);
  let b1 = put g b2 in let i1 = Figure (why_, (if d <= 0Z then 0Z else 1_000_000Z * v), if d <= 0Z then 1Z else d) :: i2 in'''),
    (W, 'Grid_plain.Figure (Plain.or_else (Plain.or_else r (Plain.why l (Surface_plain.own_area l))) (Plain.no_answer_if (area <= 0Z)), 1_000_000Z * v, area)', 'Grid_plain.Figure (Plain.or_else r (Plain.why l (Surface_plain.own_area l)), (if area <= 0Z then 0Z else 1_000_000Z * v), if area <= 0Z then 1Z else area)'),
    (M, 'share([(figure, area)])', '(0, 0) if area == (0, 0) and not figure[1] else share([(figure, area)])')],
}
voxc = copy/'native/areas/voxc'; ORDER = [l.strip().split('/')[-1] for l in open(folder/'order.txt')]; OWN = [l.strip() for l in open(folder/'order.txt') if '/' not in l]
GIVEN = 'refinement solver', 'returned unknown', 'canceled', 'resource limit', 'timed out'
def uses(m, t): return f'{m[0].upper()}{m[1:]}' in __import__('re').findall(r'\b[A-Z]\w*', t)
def vox(d, m, *more):
    c = subprocess.run([voxc, '-O3', '-w', '-a' if more else '+228-222', *more, '-c', f'{m}.ml'], cwd=d, capture_output=True, text=True); at = c.stderr.find('Error')
    line = c.stderr[:at].split('line')[-1].split(',')[0].strip(' s') if at >= 0 else ''
    return None if not c.returncode else f'{m}.ml line {line}: {" ".join(c.stderr[at:].split())[:230]}'
def one(name):
    d = pathlib.Path(tempfile.mkdtemp(prefix='wt-')); text = {}
    try:
        for f, a, b in C[name]:
            if f == W and os.environ.get('WORDS') == 'no': continue
            t = text.get(f) or ((built if f == W else folder)/f).read_text(); assert t.count(a) == 1, (name, f, t.count(a), a[:80]); text[f] = t.replace(a, b)
        for f in built.iterdir():
            if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy2(f, d)
        tests = d/'tests'; tests.mkdir(); [shutil.copy2(folder/f, tests) for f in ('examples.py', 'entries.py', 'effects.py', M)]
        if os.environ.get('ENTRIES'): shutil.copy2(os.environ['ENTRIES'], tests/'entries.py')
        for f, t in text.items(): ((tests if f == M else d)/f).write_text(t)
        dirty = {f[:-3] for f in text if f.endswith('.ml')}; again = []
        for m in [*ORDER, 'contract', 'words', 'letters', 'premises', 'run']:
            if m in dirty or any(uses(x, (d/f'{m}.ml').read_text()) for x in dirty if x != m): dirty.add(m); again.append(m)
        for m in again:
            for e in ('cmi', 'cmx', 'o'): (d/f'{m}.{e}').unlink(missing_ok=True)
        bad = []
        for m in again:
            if m == 'run': continue
            e = vox(d, m)
            if e:
                bad.append(('GAVE UP: ' if any(g in e.lower() for g in GIVEN) else '')+e)
                if name[0] != 'A' and not bad[-1].startswith('GAVE'): break
                if (x := vox(d, m, '-smt-assume-verified')): bad.append('not compiled: '+x); break
        r = {'proofs': ' | '.join(bad) or 'all pass'}
        if not bad and os.environ.get('WORDS') != 'no':
            linked = [m for m in ORDER if m not in OWN or OWN.index(m) < OWN.index('text_laws')]
            c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in linked], 'run.ml', '-o', 'watershed_texts'], cwd=d, capture_output=True, text=True); assert not c.returncode, c.stderr[-400:]
            P = d/'watershed_texts'; py = [sys.executable, '-I', '-B']
            for t in ('entries', 'effects')[:1 if os.environ.get('ENTRIES') else 2]: c = subprocess.run([*py, tests/f'{t}.py', P], capture_output=True, text=True); r[t] = ('passes' if not c.returncode else 'FAILS')+': '+(c.stdout.strip().split('\n')[-1]+' / '+c.stdout[:330] if c.returncode else c.stdout.strip().split('\n')[-1])[:600]+c.stderr[-200:]
            if os.environ.get('ENTRIES'): return name, r
            fake = d/'x/native/watershed_texts'; fake.mkdir(parents=True); (d/'x/native/build/watershed_texts').mkdir(parents=True); shutil.copy2(folder/'against_entries.py', fake); os.link(P, d/'x/native/build/watershed_texts/watershed_texts')
            c = subprocess.run([*py, fake/'against_entries.py', '1', '1000', copy/'reference/report_texts'], capture_output=True, text=True); r['second program'] = c.stdout.strip().split('\n')[-1]+c.stderr[-200:]
            c = subprocess.run([*py, me/'own.py', P, '20000', '7'], capture_output=True, text=True); r['own.py'] = c.stdout.strip().split('\n')[-1]+' / '+c.stdout[:500]+c.stderr[-200:]
        return name, r
    finally: shutil.rmtree(d)
if __name__ == '__main__':
    part = sys.argv[3] if len(sys.argv) > 3 else ''; names = [n for n in C if n.startswith(tuple(part.split(',')))]
    with ThreadPoolExecutor(2) as pool:
        out = [x for x in pool.map(one, names) if print(x[0], x[1], flush=True) or True]
    with open(sys.argv[2], 'a', newline='') as h: w = csv.writer(h); [w.writerow([n, r['proofs'], r.get('entries', ''), r.get('effects', ''), r.get('second program', ''), r.get('own.py', '')]) for n, r in out]
