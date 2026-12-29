"""The changes of kind A that examples.py accepts, now also in the second statement, the laws, the words and, for A2x, in two laws of contract.ml. alike.py COPY WORK [NAME ...]
A1 and A7 leave each law as it is. A2 leaves contract.ml as it is, and A2x changes its two laws on the reach too."""
import sys, pathlib, shutil, subprocess
from changes import C, G, R, M, QUARTERS, quarters, new, through, linked
Lq, Lr, Lu, Lh, W, K = 'quarter_laws.ml', 'raster_laws.ml', 'rule_laws.ml', 'heart_laws.ml', 'words.ml', 'contract.ml'
MANY = 'let n = nearest l i j q in if n = 0Z then 0Z else count l i j q n (chosen l i j q n)'; TOP = 'let n = nearest l i j q in if n = 0Z then 0Z else total l i j q n (chosen l i j q n)'
wMANY, wTOP = ('let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else Rule_plain.%s l i j q n (Rule_plain.chosen l i j q n)' % f for f in ('count', 'total'))
def full(s): return s.replace('nearest l', 'Rule_plain.nearest l').replace('count l', 'Rule_plain.count l').replace('total l', 'Rule_plain.total l').replace('(chosen l', '(Rule_plain.chosen l').replace('tenths ', 'Rule_plain.tenths ').replace('number_at', 'Plain.number_at')
nMANY = 'let n = nearest l i j q in if n = 0Z then 0Z else let c = count l i j q n (chosen l i j q n) in if c <= 1Z then c else 10Z'
nTOP = 'let n = nearest l i j q in if n = 0Z then 0Z else let c = count l i j q n (chosen l i j q n) in let s = total l i j q n (chosen l i j q n) in if c <= 1Z then s else tenths s c'
SIZE = 'if high l <= wide l then wide l else high l'
nSIZE = 'if (if wide l < high l then wide l else high l) = 1Z || (if wide l < high l then high l else wide l) <= (if wide l < high l then wide l else high l) + 1Z then (if wide l < high l then high l else wide l) else (if wide l < high l then wide l else high l) + 1Z'
rp = lambda s: s.replace('wide l', 'Rule_plain.wide l').replace('high l', 'Rule_plain.high l')
LIMIT = 'let[@def] limit (l : word list) (q : quarter) : t = match q with Lower_left -> 100_000_000Z | _ -> reach l * reach l\n'
A2 = [(R, '(* The smallest squared distance, which is at least 1.', LIMIT + '(* The smallest squared distance, which is at least 1.'), (R, 'nearest_from l i j q 1Z (reach l * reach l)', 'nearest_from l i j q 1Z (limit l q)'),
      (W, 'let (nearest_is @', 'let (limit_is @ total) (l : Word_spec.word list) (q : Rule_plain.quarter) : {ok : unit | Rule_plain.limit l q === (match q with Rule_plain.Lower_left -> 100_000_000Z | _ -> Rule_plain.reach l * Rule_plain.reach l)} = Rule_plain.limit_def l q\nlet (nearest_is @'),
      (W, '(Rule_plain.nearest_from l i j q 1Z (Rule_plain.reach l * Rule_plain.reach l))', '(Rule_plain.nearest_from l i j q 1Z (Rule_plain.limit l q))'),
      (Lq, '{far : t | far = reach l * reach l}', '{far : t | 0Z <= far && far = limit l (quarter_of up left)}'),
      (Lr, 'p2 = nearest_in q.tie far i (pile_from l false true j i)', 'p2 = nearest_in q.tie 100_000_000Z i (pile_from l false true j i)'), (Lr, 'Quarter_laws.quarter_is l true true i j tie far; Quarter_laws.quarter_is l false true i j tie far;', 'limit_def l Upper_left; limit_def l Lower_left; limit_def l Upper_right; limit_def l Lower_right; let _ : {u : unit | 0Z <= reach l * reach l} = () in Quarter_laws.quarter_is l true true i j tie far; Quarter_laws.quarter_is l false true i j tie 100_000_000Z;'),
      (Lu, 'Quarter_laws.quarter_is l up left i j q.tie (far_of q);', 'limit_def l s; Count_laws.quarter_of_def up left; let _ : {u : unit | 0Z <= reach l * reach l} = () in Quarter_laws.quarter_is l up left i j q.tie (if left && not up then 100_000_000Z else far_of q);'),
      (Lh, 'Quarter_laws.quarter_is l up left i j g.Gaps_spec.tie (Gaps_spec.far_of g)', 'limit_def l q; Count_laws.quarter_of_def up left; let _ : {u : unit | 0Z <= reach l * reach l} = () in Quarter_laws.quarter_is l up left i j g.Gaps_spec.tie (if left && not up then 100_000_000Z else Gaps_spec.far_of g)'),
      (Lh, 'let p = nearest l i j q in let d = distance i j x y in 0Z <= p && p <= reach l * reach l && (if d <= reach l * reach l then', 'let p = nearest l i j q in let d = distance i j x y in 0Z <= p && p <= limit l q && (if d <= limit l q then'),
      (Lh, 'let last = reach l * reach l in let _ : {u : unit | 0Z <= reach l * reach l} = () in', 'let last = limit l q in limit_def l q; let _ : {u : unit | 0Z <= reach l * reach l} = () in'), (Lh, 'distance i j x y <= reach l * reach l}', 'distance i j x y <= limit l q}')]
FAR = 'Bigint.( * ) (Rule_plain.reach l) (Rule_plain.reach l)'
ALIKE = {
 'A1': C['A1'][1] + [(R, '(* The value is [top] / [many]. *)', 'let[@def] tenths (s : t) (c : t) : t = (2Z * (10Z * s) + c) / (2Z * c)\n(* The value is [top] / [many]. *)'), (R, MANY, nMANY), (R, TOP, nTOP), (W, wMANY, full(nMANY)), (W, wTOP, full(nTOP)),
        (W, 'let (top_is @', 'let (tenths_is @ total) (s : t) (c : t) : {ok : unit | Rule_plain.tenths s c === ((2Z * (10Z * s) + c) / (2Z * c))} = Rule_plain.tenths_def s c\nlet (top_is @'),
        (Lq, 'if far < n then ()\n', '(let t_ = total l i j q n (chosen l i j q n) in let c = count l i j q n (chosen l i j q n) in tenths_def t_ c; Cell_spec.nearest_def (10Z * t_) c);\n  if far < n then ()\n')],
 'A7': C['A7'][1] + [(R, SIZE, nSIZE), (W, rp(SIZE), rp(nSIZE))],
 'A2': C['A2'][1] + A2,
}
HIGH = 'if high l <= wide l then wide l else if wide l = 1Z then high l else wide l + 1Z'
ALIKE['A7h'] = [(G, '| None -> if q.wide < q.high then q.high else q.wide in', '| None -> if q.wide < q.high then (if q.wide = 1Z then q.high else q.wide + 1Z) else q.wide in'), (M, 'if reach is None: reach = max(wide, high)', 'if reach is None: reach = high if wide == 1 else min(max(wide, high), wide + 1)'), (R, SIZE, HIGH), (W, rp(SIZE), rp(HIGH))]
ALIKE['A2x'] = ALIKE['A2'] + [(K, f'let far = {FAR} in', 'let far = Rule_plain.limit l q in'), (K, f'Heart_laws.first_within l i j q 1Z ({FAR})', 'Heart_laws.first_within l i j q 1Z (Rule_plain.limit l q)'), (K, f'(Rule_plain.distance i j x y) ({FAR})', '(Rule_plain.distance i j x y) (Rule_plain.limit l q)')]
if __name__ == '__main__':
    copy, top = (pathlib.Path(a).resolve() for a in sys.argv[1:3]); folder = copy/'native/raster_gaps'
    for k in sys.argv[3:] or ALIKE:
        work = top/('full'+k); new(copy, work); shutil.copy(folder/M, work); shutil.copy(folder/'examples.py', work)
        for f, a, b in ALIKE[k]: s = (work/f).read_text(); assert s.count(a) == 1, (f, a[:80], s.count(a)); (work/f).write_text(s.replace(a, b))
        said = through(copy, work, {f for f, *_ in ALIKE[k] if f not in (W, K, M)}); print(k, *(f'\n   {m}: {kind}: {t[:900]}' for m, kind, t in said) if said else ('each file, contract, words, letters and premises compile',), flush=True)
        if said: continue
        line = next(l for l in (folder/'build.sh').read_text().splitlines() if 'raster_gaps/marks.py "${own[@]}"' in l); o = (folder/'order.txt').read_text().split()
        own = ' '.join(m.split('/')[-1]+'.ml' for m in o if '/' not in m or m.startswith('watershed')); shared = ' '.join(m.split('/')[-1]+'.ml' for m in o if m.startswith('zones'))
        line = line.replace('"$python"', sys.executable).replace('$native', str(copy/'native')).replace('"${own[@]}"', own).replace('$written', 'contract.ml words.ml letters.ml premises.ml').replace('"${shared[@]}"', shared)
        p = subprocess.run(line, shell=True, cwd=work, capture_output=True, text=True); print('   marks.py:', p.returncode, (p.stdout+p.stderr).strip()[-300:])
        linked(copy, work)
        for t in ('examples', 'effects'):
            shutil.copy(folder/f'{t}.py', work); p = subprocess.run([sys.executable, '-B', f'{t}.py', './changed'], cwd=work, capture_output=True, text=True); print(f'   {t}.py:', p.returncode, (p.stdout+p.stderr).strip()[-300:])
        shutil.copy(work/'changed', top/f'{k}.full')
