"""The changes of the second review of native/image_fits, tag image-fits-v2. changes.py NATIVE WORK [NAME...]
NATIVE is a copy of the folder native in which image_fits/build.sh has run, with .tools beside it. WORK is a folder for the copies.
Each change is a list of (file, old, new); every old text has to be there once. Files: those of image_fits by name, and contract.ml, words.ml, letters.ml, premises.ml, which
build.sh writes. Every file from the first changed one on is compiled as build.sh does. When the solver gives up or finds a counterexample this is written down; with TRUST the
changed file is then compiled with -smt-assume-verified, to see what later files say. The program is linked and examples.py asks its questions, first only those worked out by hand."""
import os, pathlib, re, shutil, subprocess, sys
PINF = 'let[@def] is_band'
C = 'code'; D = 'definition and second statement'; E = 'everywhere'
CH = {}
def add(name, where, what, *p): CH[name] = (where, what, p)
# {1 The code alone}
add('C1', C, 'the rings of a line are not turned back', ('index.ml', 'match l with [] -> Some (turn_rings a [])', 'match l with [] -> Some a'))
add('C2', C, 'merge takes the later of two', ('sorting.ml', 'if before w v then begin ghost_ (smallest_first w v a b\')', 'if before v w then begin ghost_ (smallest_first w v a b\')'))
add('C3', C, 'the merged list is not turned back', ('sorting.ml', 'sorted = turned (merge a.part.sorted b.part.sorted []) []', 'sorted = merge a.part.sorted b.part.sorted []'))
add('C4', C, 'the worst quality is the one before the last', ('index.ml', 'highest_in (Sorting.sorted_part l k) k)', 'highest_in (Sorting.sorted_part l k) (k - 1Z))'))
add('C5', C, 'the worst quality without putting them in order', ('index.ml', 'highest_in (Sorting.sorted_part l k) k)', 'highest_in l k)'))
add('C6', C, 'the values of MODIS from the window of the own images', ('index.ml', 'seen = quick_or_none (greens_in w q.seens)', 'seen = quick_or_none (greens_in v q.seens)'))
add('C7', C, 'dates L apart and not S', ('index.ml', 'let r = quick_dates q (d + q.step) in e :: r', 'let r = quick_dates q (d + q.length) in e :: r'))
add('C8', C, 'words behind the last image are let through', ('index.ml', '| _ :: _ -> None)\n              | None -> None)', '| _ :: _ -> Some (Series { first; last; step; length; cut; ahead; behind; worst; fit_to; least; zeroed; series_scale = { a; b }; shots = g.shots_; seens = h.seens_ }))\n              | None -> None)'))
add('C9', C, 'the square with equal y has the reason 2', ('index.ml', 'Line_spec.f_of s = 0Z then 3Z else why', 'Line_spec.f_of s = 0Z then 2Z else why'))
add('C10', C, 'one image more is counted', ('index.ml', 'series_refusal q (count_shots q.shots 0Z)', 'series_refusal q (count_shots q.shots 1Z)'))
add('C11', C, 'the count is that of the values of MODIS', ('index.ml', 'own = quick_or_none l; count = many l;', 'own = quick_or_none l; count = many (greens_in w q.seens);'))
add('C12', C, 'the middle offset from the medians exchanged', ('index.ml', 'middle_offset v (Sorting.quick_middle (all_x l)) (Sorting.quick_middle (all_y l))', 'middle_offset v (Sorting.quick_middle (all_y l)) (Sorting.quick_middle (all_x l))'))
# {1 The definition and the second statement}
add('D1', D, 'with cut the images of MODIS end at B too', ('series_spec.ml', 'Window_spec.from = d - q.ahead; behind = d + q.behind }', 'Window_spec.from = d - q.ahead; behind = (if q.cut && q.last < d + q.behind then q.last else d + q.behind) }'),
    ('plain_series.ml', 'greens (d - q.ahead) (d + q.behind) q.seens', 'greens (d - q.ahead) (if q.cut && q.last <= d + q.behind then q.last else d + q.behind) q.seens'), ('plain_series.ml', 'let l = grades (d - q.ahead) (d + q.behind) q.seens', 'let l = grades (d - q.ahead) (if q.cut && q.last <= d + q.behind then q.last else d + q.behind) q.seens'))
add('D2', D, 'the quality has to be below fit to', ('series_spec.ml', 'if e.grade.top <= fit_to * e.grade.low then Some { x; y }', 'if e.grade.top < fit_to * e.grade.low then Some { x; y }'), ('plain_series.ml', 'not (q.fit_to * (grade_at q d).low < (grade_at q d).top)', 'not (q.fit_to * (grade_at q d).low <= (grade_at q d).top)'))
add('D3', D, 'an index is missing only when both bands are below 0', ('series_spec.ml', 'if p < 0Z || q < 0Z then None else if p + q = 0Z then', 'if (p < 0Z && q < 0Z) || p + q < 0Z then None else if p + q = 0Z then'), ('plain_series.ml', 'p <= -1Z || q <= -1Z || (p = 0Z && q = 0Z && not zeroed)', 'q + p <= -1Z || (p + q = 0Z && not zeroed)'), ('plain_series.ml', 'if p = 0Z && q = 0Z then { top = 0Z; low = 1Z }', 'if p + q = 0Z then { top = 0Z; low = 1Z }'))
add('D4', D, 'a quality from 1 on has the mark 5', ('series_spec.ml', 'else if g.top = g.low then 5Z else if 2Z * g.low <= g.top then 2Z else 10Z', 'else if 2Z * g.low <= g.top then 2Z else if g.low <= g.top then 5Z else 10Z'), ('plain_series.ml', 'else if g.top = g.low then 5Z else if g.top < 2Z * g.low then 10Z else 2Z', 'else if g.top < 2Z * g.low then 5Z else 2Z'))
add('D5', D, 'of two pieces with one score the nearer one', ('rings_spec.ml', 'if s <= x.score then later', 'if s < x.score then later'), ('plain_rings.ml', '(k = l && m < j)', '(k = l && j < m)'))
add('D6', D, 'the flag looks six pieces on', ('rings_spec.ml', '2Z <= i && i <= 5Z', '2Z <= i && i <= 6Z'), ('plain_rings.ml', '|| falls_by p n bar k (k + 5Z)', '|| falls_by p n bar k (k + 5Z) || falls_by p n bar k (k + 6Z)'))
add('D7', D, 'the distance is where the piece begins', ('rings_spec.ml', '3Z * q.width * (x.to_piece + 1Z)', '3Z * q.width * x.to_piece'), ('plain_rings.ml', '3Z * q.width * (j + 1Z)', '3Z * q.width * j'))
add('D8', D, 'the percent of the median of y, not of the error', ('cells_spec.ml', '(given 0Z error { a = 10_000Z; b = q.whole_cell } [])', '(given 0Z (middle (all_y q.pairs)) { a = 10_000Z; b = q.whole_cell } [])'), ('index.ml', '(given 0Z error { a = 10_000Z; b = q.whole_cell } [])', '(given 0Z (Sorting.quick_middle (all_y l)) { a = 10_000Z; b = q.whole_cell } [])'), ('plain_cells.ml', '{ top = error.top * 10_000Z; low = error.low * q.whole_cell }', '{ top = y.top * 10_000Z; low = y.low * q.whole_cell }'))
add('D9', D, 'the square needs no reason of its own: 0 with equal y', ('series_spec.ml', '(if f_of s = 0Z then None else Some', '(if f_of s = 0Z then Some 0Z else Some'), ('plain_series.ml', '(if f.high = 0Z then is_gone square else', '(if f.high = 0Z then is_ square 0Z else'))
add('D10', D, 'without any quality of MODIS the date is good', ('series_spec.ml', 'match l with [] -> whole 3Z', 'match l with [] -> whole 0Z'), ('index.ml', 'match l with [] -> whole 3Z', 'match l with [] -> whole 0Z'), ('plain_series.ml', 'if none_in l then { top = 3Z; low = 1Z }', 'if none_in l then { top = 0Z; low = 1Z }'))
add('D11', D, 'a missing ring counts as 0', ('rings_spec.ml', 'if not (all_there q.profile) then [ None; Some 1Z; None; None ]', 'if not (all_there q.profile) && long_enough q.profile then [ None; Some 1Z; None; None ]'), ('rings_spec.ml', 'let[@def] smaller (v : t)', 'let[@def] long_enough (l : t option list) : bool = match l with None :: _ -> false | _ -> true\nlet[@def] smaller (v : t)'),
    ('plain_rings.ml', 'if one_missing q.profile then', 'if one_missing q.profile && (match q.profile with v :: _ -> not (is_gone v) | [] -> true) then'))
add('D12', D, 'the threshold of the distance has to be passed', ('rings_spec.ml', 'if s < threshold then later', 'if s <= threshold then later'), ('plain_rings.ml', 'j <= pieces n - 2Z && bar <= score_at p n k j && not', 'j <= pieces n - 2Z && bar < score_at p n k j && not'), ('plain_rings.ml', '((bar <= score_at p n l m && goes_before', '((bar < score_at p n l m && goes_before'), ('plain_rings.ml', '(bar <= score_at p n l m || reached', '(bar < score_at p n l m || reached'))
# {1 Everywhere alike}  Those in FULL are changed in the definition, the second statement, the code, the laws and words.ml, and proved. The others are
# changed in the definition and the code only and are not proved: they show whether an answer worked out by hand refuses them.
FULL = {'E1', 'E2', 'E3', 'E6'}
def green(name, what, bad, ok):
    add(name, E, what, ('series_spec.ml', 'match s.green with Some x -> whole x :: v', f'match s.green with Some x -> if {bad.format("x")} then v else whole x :: v'),
        ('plain_series.ml', 'match s.green with Some v -> if falls_in from stop 0Z s.taken then', f'match s.green with Some v -> if falls_in from stop 0Z s.taken && {ok} then'),
        ('any_order_laws.ml', 'let[@def] part_of (q : bool) (s : seen) : frac option = match (if q then s.quality else s.green) with Some v -> Some (whole v)', f'let[@def] part_of (q : bool) (s : seen) : frac option = match (if q then s.quality else s.green) with Some v -> if not q && {bad.format("v")} then None else Some (whole v)'),
        ('unit_laws.ml', 'let rec (greens_grown @ total) (k : t)', 'let rec (greens_grown @ total) (k : {k : t | 0Z < k})'),
        ('unit_laws.ml', '(match s.green with Some v -> whole_def v;', '(match s.green with Some v -> (if 0Z < v then Quotient_laws.product_up k v else if v < 0Z then (Quotient_laws.product_up k (0Z - v); let _ : {u : unit | k * (0Z - v) = 0Z - k * v} = () in ()) else ()); whole_def v;'),
        ('words.ml', '(match s.green with Some x -> Frac_spec.whole x :: v | None -> v)', f'(match s.green with Some x -> if {bad.format("x")} then v else Frac_spec.whole x :: v | None -> v)'),
        ('words.ml', '(match s.green with Some v -> if Common_plain.falls_in from stop 0Z s.taken then', f'(match s.green with Some v -> if Common_plain.falls_in from stop 0Z s.taken && {ok} then'),
        ('words.ml', '=== (match (if q then s.quality else s.green) with Some v -> Some (Frac_spec.whole v)', f'=== (match (if q then s.quality else s.green) with Some v -> if not q && {bad.format("v")} then None else Some (Frac_spec.whole v)'))
green('E1', 'a value of MODIS below 0 counts as missing', '{} < 0Z', '-1Z < v')
green('E2', 'a value 0 of MODIS counts as missing', '{} = 0Z', 'not (v = 0Z)')
FALLS = 'let[@def] rec falls (threshold : t) (i : t) (score : t) (m : t list) : bool = match m with [] -> false | v :: r -> let s = score - v in (2Z <= i && i <= 5Z && threshold <= s) || falls threshold (i + 1Z) s r'
add('E3', E, 'from piece 1 on the flag looks four pieces on and not five', ('rings_spec.ml', FALLS, FALLS + '\n' + FALLS.replace('falls', 'falls_near').replace('i <= 5Z', 'i <= 4Z')), ('rings_spec.ml', '|| falls threshold 0Z 0Z (behind_ m 1Z)', '|| falls_near threshold 0Z 0Z (behind_ m 1Z)'),
    ('plain_rings.ml', '|| falls_by p n bar k (k + 5Z)', '|| (not (k = 1Z) && falls_by p n bar k (k + 5Z))'),
    ('rings_laws.ml', 'let (flag_told @ total)', '''let rec (near_are @ total) (p : t list) (n : t) (bar : t) (k : t) (i : {i : t | 0Z <= i}) (score : {s : t | s = score_at p n k (k + i - 1Z)}) (m : {m : t list | stand p n (k + i) m}) :
    {u : unit | falls_near bar i score m === ((i <= 2Z && falls_by p n bar k (k + 2Z)) || (i <= 3Z && falls_by p n bar k (k + 3Z)) || (i <= 4Z && falls_by p n bar k (k + 4Z)))} =
  falls_near_def bar i score m; stand_def p n (k + i) m; score_at_def p n k (k + i); falls_by_def p n bar k (k + 2Z); falls_by_def p n bar k (k + 3Z); falls_by_def p n bar k (k + 4Z);
  match m with [] -> () | v :: r -> near_are p n bar k (i + 1Z) (score - v) r
let (flag_told @ total)'''), ('rings_laws.ml', 'falls_are p n bar 1Z 0Z 0Z (behind_ m 1Z)', 'near_are p n bar 1Z 0Z 0Z (behind_ m 1Z)'),
    ('words.ml', '|| Plain_rings.falls_by p n bar k (k + 5Z))', '|| (not (k = 1Z) && Plain_rings.falls_by p n bar k (k + 5Z)))'))
add('E4', E, 'the same cell counts once', ('cells_spec.ml', 'let[@def] rec pairs_in', 'let[@def] rec there (c : cell) (l : cell list) : bool = match l with [] -> false | d :: r -> (c.actual = d.actual && c.predicted = d.predicted) || there c r\nlet[@def] rec once (l : cell list) : cell list = match l with [] -> [] | c :: r -> if there c r then once r else c :: once r\nlet[@def] rec pairs_in'),
    ('cells_spec.ml', 'let s = sums_of (pairs_in q.pairs) in', 'let q = { q with pairs = once q.pairs } in let s = sums_of (pairs_in q.pairs) in'), ('index.ml', 'let l = q.pairs in ghost_ (cells_figures_def q;', 'let l = once q.pairs in ghost_ (cells_figures_def q;'))
add('E5', E, 'the same cell counts once among the slopes', CH['E4'][2][0], ('cells_spec.ml', '(slopes_in q.pairs [])', '(slopes_in (once q.pairs) [])'), ('index.ml', '(slopes_in l []) in let w', '(slopes_in (once l) []) in let w'))
UP = '&& not (c.predicted = d.predicted)'
def flat_out(*names): return [(f, a, a.replace('c.actual < d.actual', 'c.actual < d.actual ' + UP).replace('d.actual < c.actual', 'd.actual < c.actual ' + UP)) for f, a in names]
add('E6', E, 'two cells with the same y give no slope', *flat_out(('cells_spec.ml', 'if c.actual < d.actual then Some { top = d.predicted - c.predicted; low = d.actual - c.actual } else if d.actual < c.actual then'),
    ('plain_cells.ml', 'if c.actual < d.actual then { top'), ('cells_laws.ml', 'match all with [] -> 0Z | d :: r -> (if c.actual < d.actual then'), ('cells_laws.ml', 'match cs with [] -> 0Z | c :: r -> (if c.actual < d.actual then'),
    ('any_order_laws.ml', 'if c.actual < d.actual then Cells_laws.counts y kind (Cells_laws.rising_slope c d) else if d.actual < c.actual then'),
    ('words.ml', '(if c.actual < d.actual then Some { Frac_spec.top = d.predicted - c.predicted; low = d.actual - c.actual } else if d.actual < c.actual then'), ('words.ml', 'if c.actual < d.actual then { Frac_spec.top'),
    ('words.ml', '(match all with [] -> 0Z | d :: r -> (if c.actual < d.actual then'), ('words.ml', '(match cs with [] -> 0Z | c :: r -> (if c.actual < d.actual then'), ('words.ml', '(if c.actual < d.actual then Cells_laws.counts y kind (Cells_laws.rising_slope c d) else if d.actual < c.actual then')))
add('E7', E, 'a filled value below -1 becomes -1', ('series_spec.ml', 'Some (rounded (on_line s x) q.series_scale)', 'Some (rounded (let v = on_line s x in if v.top < 0Z - v.low then whole (-1Z) else v) q.series_scale)'))
add('E8', E, 'the number of a date is that of its images, also of those without a value', ('series_spec.ml', 'let[@def] own_window', 'let[@def] rec shots_in (w : Window_spec.window) (l : shot list) : t = match l with [] -> 0Z | s :: r -> let v = shots_in w r in if Window_spec.is_in 0Z w s.time then v + 1Z else v\nlet[@def] own_window'),
    ('series_spec.ml', 'count = many l;', 'count = shots_in (own_window q d) q.shots;'), ('index.ml', 'count = many l;', 'count = shots_in v q.shots;'))
SEEN = 'let[@def] rec there (c : seen) (l : seen list) : bool = match l with [] -> false | d :: r -> c === d || there c r\n'
SAME = '''let[@def] same_part (a : t option) (b : t option) : bool = match a, b with None, None -> true | Some a, Some b -> a = b | _ -> false
let[@def] rec there (c : seen) (l : seen list) : bool = match l with [] -> false | d :: r -> (c.taken = d.taken && same_part c.green d.green && same_part c.quality d.quality) || there c r
let[@def] rec once (l : seen list) : seen list = match l with [] -> [] | c :: r -> if there c r then once r else c :: once r
let[@def] own_window'''
add('E9', E, 'the same image of MODIS counts once', ('series_spec.ml', 'let[@def] own_window', SAME), ('series_spec.ml', 'let l = own_in (own_window q d) q.zeroed q.shots in let w = seen_window q d in\n', 'let q = { q with seens = once q.seens } in let l = own_in (own_window q d) q.zeroed q.shots in let w = seen_window q d in\n'),
    ('index.ml', '  let l = own_in v q.zeroed q.shots in { own', '  let q = { q with seens = once q.seens } in let l = own_in v q.zeroed q.shots in { own'))
add('E10', E, 'the sign is that of the slope in millionths', ('series_spec.ml', 'Some (sign_of (c_of s))', 'Some (sign_of (rounded (slope s) { a = 1_000_000Z; b = 1Z }))'))
add('E11', E, 'the median of MODIS is rounded to a whole number', ('series_spec.ml', 'seen = middle_or_none (greens_in w q.seens)', 'seen = (match middle_or_none (greens_in w q.seens) with Some v -> Some (whole (rounded v { a = 1Z; b = 1Z })) | None -> None)'), ('index.ml', 'seen = quick_or_none (greens_in w q.seens)', 'seen = (match quick_or_none (greens_in w q.seens) with Some v -> Some (whole (rounded v { a = 1Z; b = 1Z })) | None -> None)'))
add('E12', E, 'the line goes through the own values as they are given out', ('series_spec.ml', 'let s = sums_of (pairs_of q.fit_to l) in four', 'let s = sums_of (given_pairs q.series_scale (pairs_of q.fit_to l)) in four'),
    ('series_spec.ml', 'let[@def] series_figures', 'let[@def] rec given_pairs (k : scale) (l : pair list) : pair list = match l with [] -> [] | p :: r -> { p with y = { top = rounded p.y k * k.b; low = k.a } } :: given_pairs k r\nlet[@def] series_figures'))

def run(name, native, work, trust=()):
    where, what, patches = CH[name]; base = native / 'build/image_fits'; out = work / name; shutil.rmtree(out, True); subprocess.run(['cp', '-RPc', str(base), str(out)], check=True)
    env = {**os.environ, 'VOX': str((native / '../.tools/vox/_install/bin/ocamlopt').resolve()), 'TMPDIR': str(work)}
    order = [m.split('/')[-1] + '.ml' for m in (native / 'image_fits/order.txt').read_text().split()] + ['contract.ml', 'words.ml', 'letters.ml', 'premises.ml']; first = len(order)
    for f, a, b in patches:
        t = (out / f).read_text(); assert t.count(a) == 1, (name, f, t.count(a), a[:60]); (out / f).write_text(t.replace(a, b)); first = min(first, order.index(f))
    print(f'== {name} [{where}] {what}', flush=True); said = []
    if where == E and name not in FULL: order_ = [f for f in order[first:order.index('text_laws.ml')]]
    else: order_ = order[first:]
    for f in order_:
        if where == E and name not in FULL:
            r = subprocess.run([str(native / 'areas/voxc'), '-O3', '-w', '-228-222', '-smt-assume-verified', '-c', f], cwd=out, env=env, capture_output=True, text=True)
            if r.returncode: print('   DOES NOT COMPILE', f, r.stderr[-700:]); break
            continue
        go = lambda *more: subprocess.run([str(native / 'areas/voxc'), '-O3', '-w', '+228-222', *(() if more else ('-warn-error', '+228')), *more, '-c', f], cwd=out, env=env, capture_output=True, text=True)
        r = go()
        if r.returncode:
            text = re.sub(r'\s+', ' ', r.stdout + r.stderr); gave = re.search(r'returned unknown|canceled|resource limit|timed out|incomplete', text); kind = 'GAVE UP' if gave else 'REFUSED'
            at = re.search(r'line (\d+)', text); line = (out / f).read_text().split('\n')[int(at[1]) - 1][:110] if at else ''
            said.append((kind, f)); print(f'   {kind} {f}:{at and at[1]} {line.strip()} || {' '.join(re.findall(r'[^.]*(?:counterexample|returned|canceled|[Cc]ould not|[Cc]annot|Error:)[^.]*', text))[:300] if '-v' not in sys.argv else text[:3000]}', flush=True)
            if go('-smt-assume-verified').returncode: print('   DOES NOT COMPILE, also on trust'); break
    objs = [m[:-3] + '.cmx' for m in order[:order.index('text_laws.ml')]]
    r = subprocess.run([str(native / 'areas/voxc'), '-O3', '-w', '-228-222', '-smt-assume-verified', *objs, 'run.ml', '-o', 'prog'], cwd=out, env=env, capture_output=True, text=True)
    if r.returncode: print('   not linked', r.stderr[-300:])
    else:
        for n in ('0', '10000'):
            r = subprocess.run([sys.executable, '-I', '-B', str(native / 'image_fits/examples.py'), str(out / 'prog'), n], capture_output=True, text=True, env=env, timeout=600); l = (r.stdout + r.stderr).strip().split('\n')
            print('   examples', 'by hand:' if n == '0' else 'all:', 'nothing wrong' if r.returncode == 0 else 'WRONG', '|', ' '.join(x.strip() for x in l[:3])[:330] if r.returncode else '', '|', l[-1][-60:], flush=True)
        shutil.copy(out / 'prog', work / f'prog_{name}')
    shutil.rmtree(out); print('   ->', said or 'nothing refused it', flush=True)
if __name__ == '__main__':
    native, work = (pathlib.Path(v).resolve() for v in sys.argv[1:3]); names = [n for n in sys.argv[3:] if n[0] != '-'] or list(CH)
    for n in names: run(n, native, work)
