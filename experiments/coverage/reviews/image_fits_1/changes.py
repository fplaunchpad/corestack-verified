"""The 40 changes of the first review. changes.py COPY OUT [NAMES]: COPY is an unpacked copy in which build.sh has run. Each change is compiled from the first changed
file on; a file that is rejected is noted and taken on trust, so that the later ones are looked at. Then the program is linked and asked the fixed examples (COUNT 0)
and those of model.py, changed too when the change is made everywhere."""
import pathlib, re, shutil, subprocess, sys
COPY, OUT = map(pathlib.Path, sys.argv[1:3]); BUILT = COPY / 'native/build/image_fits'; SRC = COPY / 'native/image_fits'; VOXC = COPY / 'native/areas/voxc'
ORDER = [m.split('/')[-1] for m in (SRC / 'order.txt').read_text().split()]; LATER = ['contract', 'words', 'letters', 'premises']; PLACE = {m.split('/')[-1]: m for m in (SRC / 'order.txt').read_text().split()}
C = {}   # name: (kind, what it does, {file: [(old, new)]})
def code(n, w, **p): C[n] = ('code', w, p)
def both(n, w, **p): C[n] = ('both', w, p)
def every(n, w, **p): C[n] = ('all', w, p)
# In the code alone
code('c1', 'bands exchanged when an image is read', index=[('let s = { time; near; red } in ghost_', 'let s = { time; near = red; red = near } in ghost_')])
code('c2', 'the quality of a date is taken in the window of the own images', index=[('quick_quality q.worst (qualities_in w q.seens)', 'quick_quality q.worst (qualities_in v q.seens)')])
code('c3', 'the next date is L days later, not S', index=[('quick_dates q (d + q.step)', 'quick_dates q (d + (if 0Z < q.length then q.length else q.step))')])
code('c4', 'the number of a date is that of the images in the window, with those without a value', index=[('count = many l; seen', 'count = many_shots q.shots; seen')])
code('c5', 'exactly LEAST cells are too few', index=[('if s.Line_spec.n < q.at_least', 'if s.Line_spec.n <= q.at_least')])
code('c6', 'flat y is not seen: the square has no reason 3', index=[('why = 0Z && Line_spec.f_of s = 0Z then 3Z', 'why = 0Z && Line_spec.e_of s = 0Z then 3Z')])
code('c7', 'the two lengths exchanged for Size, one of them twice', index=[('(count_shots q.shots 0Z) (count_seens q.seens 0Z)', '(count_seens q.seens 0Z) (count_seens q.seens 0Z)')])
code('c8', 'the worst quality is the last but one', index=[('Sorting.sorted_part l k) k)', 'Sorting.sorted_part l k) (if k = 1Z then 1Z else k - 1Z))')])
code('c9', 'merging takes the larger one first', sorting=[('if before w v then begin ghost_ (smallest_first', 'if before v w then begin ghost_ (smallest_first')])
code('c10', 'one of three is lost in sorting: a half of n - h - 1', sorting=[('let b = sort_first (n - h) a.part.others in', 'let b = sort_first (if n = 3Z then 1Z else n - h) a.part.others in')])
code('c11', 'OUT is opened before IN is read', run=[('let s = In_channel.with_open_bin file In_channel.input_all in\n', 'let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n'), ('      let ch = open_out_bin out in\n      Buffer', '      Buffer')])
code('c12', 'a full disk is not seen', run=[('Buffer.output_buffer ch b; close_out ch;', 'Buffer.output_buffer ch b; close_out_noerr ch;')])
code('c13', 'the last sign of an answer is lost when IN has over 1,000,000 bytes', run=[('Buffer.output_buffer ch b;', 'if String.length s > 1_000_000 then Buffer.truncate b (Buffer.length b - 1); Buffer.output_buffer ch b;')])
code('c14', 'the median of a list as it stands', sorting=[('let k = count_on l 0Z in middle_in (sorted_part l k) k', 'let k = count_on l 0Z in middle_in l k')])
# In the definition and the code
both('d1', 'a half goes down', frac_spec=[('Cell_spec.nearest (v.top * s.a) (v.low * s.b)', '0Z - Cell_spec.nearest (0Z - v.top * s.a) (v.low * s.b)')])
both('d2', 'a band below 0 is kept when the sum is above 0', series_spec=[('if p < 0Z || q < 0Z then None', 'if p + q < 0Z then None')])
both('d3', 'cut lets in the day B', series_spec=[('if q.cut && q.last < e then q.last else e', 'if q.cut && q.last + 1Z < e then q.last + 1Z else e')])
both('d4', 'the window of MODIS holds the last day too', series_spec=[('behind = d + q.behind }', 'behind = d + q.behind + 1Z }')])
both('d5', 'no quality counts as 2', series_spec=[('[] -> whole 3Z', '[] -> whole 2Z')], index=[('[] -> whole 3Z', '[] -> whole 2Z')])
both('d6', 'a quality equal to FIT TO is out', series_spec=[('e.grade.top <= fit_to', 'e.grade.top < fit_to')])
both('d7', 'quality 2 has mark 10', series_spec=[('2Z * g.low <= g.top then 2Z', '2Z * g.low < g.top then 2Z')])
both('d8', 'the degree is at most n - 2', rings_spec=[('(smaller q.degree (n - 1Z))', '(smaller q.degree (n - 2Z))')])
both('d9', 'a last piece of two rings has half its slope', rings_spec=[('[ 10Z * (b - a) ]', '[ 5Z * (b - a) ]')])
both('d10', 'the last piece is looked at for the distance', rings_spec=[('''      | [] -> None
      | _ :: _ ->
        let s = score - v in''', '''      | _ ->
        let s = score - v in''')])
both('d11', 'of equal scores the smaller j', rings_spec=[('if s <= x.score then later', 'if s < x.score then later')])
both('d12', 'of equal scores the larger k', rings_spec=[('if v.score < w.score then y else x', 'if v.score <= w.score then y else x')])
both('d13', 'the flag looks at k + 6 too', rings_spec=[('i <= 5Z && threshold', 'i <= 6Z && threshold')])
both('d14', 'the middle offset is the mean residual', cells_spec=[('middle_offset v (middle (all_x q.pairs)) (middle (all_y q.pairs))', 'middle_offset v (if s.n = 0Z then whole 0Z else { top = s.sx; low = s.n }) (middle (all_y q.pairs))')],
     index=[('middle_offset v (Sorting.quick_middle (all_x l)) (Sorting.quick_middle (all_y l))', 'middle_offset v (if s.Line_spec.n = 0Z then whole 0Z else { top = s.Line_spec.sx; low = s.Line_spec.n }) (Sorting.quick_middle (all_y l))')])
# Everywhere alike. The text of words.ml has the names in full.
MODEL = 'model'
every('e1', 'a quality between 2 and 3 has mark 10', series_spec=[('2Z * g.low <= g.top then 2Z', '2Z * g.low = g.top || 3Z * g.low <= g.top then 2Z')], plain_series=[('g.top < 2Z * g.low then 10Z', '(g.top < 2Z * g.low || (2Z * g.low < g.top && g.top < 3Z * g.low)) then 10Z')],
      words=[('2Z * g.low <= g.top then 2Z', '2Z * g.low = g.top || 3Z * g.low <= g.top then 2Z'), ('g.top < 2Z * g.low then 10Z', '(g.top < 2Z * g.low || (2Z * g.low < g.top && g.top < 3Z * g.low)) then 10Z')], model=[('2 if g >= 2 else 10', '2 if g in (2, 3) else 10')])
every('e2', 'a quality counts for FIT TO by its whole part: 1.5 passes 1', series_spec=[('e.grade.top <= fit_to * e.grade.low', 'e.grade.top < (fit_to + 1Z) * e.grade.low')], plain_series=[('not (q.fit_to * (grade_at q d).low < (grade_at q d).top)', 'not ((q.fit_to + 1Z) * (grade_at q d).low <= (grade_at q d).top)')],
      words=[('e.grade.top <= fit_to * e.grade.low', 'e.grade.top < (fit_to + 1Z) * e.grade.low'), ('not (q.fit_to * (Plain_series.grade_at q d).low < (', 'not ((q.fit_to + 1Z) * (Plain_series.grade_at q d).low <= (')], model=[('g <= fit_to]', 'g < fit_to + 1]')])
every('e3', 'no quality counts as 2', series_spec=[('[] -> whole 3Z', '[] -> whole 2Z')], index=[('[] -> whole 3Z', '[] -> whole 2Z')], plain_series=[('{ top = 3Z; low = 1Z }', '{ top = 2Z; low = 1Z }')], words=[('[] -> Frac_spec.whole 3Z', '[] -> Frac_spec.whole 2Z'), ('{ Frac_spec.top = 3Z; low = 1Z }', '{ Frac_spec.top = 2Z; low = 1Z }')], model=[('F(3) if not grades', 'F(2) if not grades')])
every('e4', 'the flag looks at k = 0 and 1 only', rings_spec=[(' || falls threshold 0Z 0Z (behind_ m 2Z)', '')], plain_rings=[(' || has_impact p n bar 2Z', '')], words=[(' || Plain_rings.has_impact p n bar 2Z', '')], model=[('for k in range(3) for j', 'for k in range(2) for j')])
every('e5', 'of equal scores the larger k', rings_spec=[('if v.score < w.score then y else x', 'if v.score <= w.score then y else x')], plain_rings=[('(k < l ||', '(l < k ||')], rings_laws=[('(k < l ||', '(l < k ||'), ('    if v.score < w.score then (if wins', '    if v.score <= w.score then (if wins')], words=[('(k < l ||', '(l < k ||')], model=[('(-score(k, j), k, -j)', '(-score(k, j), -k, -j)')])
every('e6', 'cut ends the window of MODIS at B too', series_spec=[('behind = d + q.behind }', 'behind = (if q.cut && q.last < d + q.behind then q.last else d + q.behind) }')], plain_series=[('(d - q.ahead) (d + q.behind)', '(d - q.ahead) (if q.cut && q.last < d + q.behind then q.last else d + q.behind)')],
      words=[('behind = d + q.behind }', 'behind = (if q.cut && q.last < d + q.behind then q.last else d + q.behind) }'), ('(d - q.ahead) (d + q.behind)', '(d - q.ahead) (if q.cut && q.last < d + q.behind then q.last else d + q.behind)')], model=[('< (d + after) * DAY', '< (min(b, d + after) if cut else d + after) * DAY')])
every('e7', 'a red band below 0 is kept when near infrared is larger', series_spec=[('if p < 0Z || q < 0Z then None', 'if p < 0Z || (q < 0Z && p + q <= 0Z) then None')], plain_series=[('p <= -1Z || q <= -1Z ||', 'p <= -1Z || (q <= -1Z && p + q <= 0Z) ||')],
      words=[('if p < 0Z || q < 0Z then None', 'if p < 0Z || (q < 0Z && p + q <= 0Z) then None'), ('p <= -1Z || q <= -1Z ||', 'p <= -1Z || (q <= -1Z && p + q <= 0Z) ||')], model=[('p < 0 or q < 0: return None', 'p < 0 or (q < 0 and p + q <= 0): return None')])
every('e8', 'a score equal to the threshold makes no impact', rings_spec=[('i <= 5Z && threshold <= s', 'i <= 5Z && threshold < s')], plain_rings=[('j < pieces n && bar <= score_at', 'j < pieces n && bar < score_at')], words=[('j < Plain_rings.pieces n && bar <= Plain_rings.score_at', 'j < Plain_rings.pieces n && bar < Plain_rings.score_at')], model=[('flag = int(any(score(k, j) >= threshold', 'flag = int(any(score(k, j) > threshold')])
every('e9', 'equal x comes before too few pairs', series_spec=[('if s.n < least then 1Z else if e_of s = 0Z then 2Z else 0Z', 'if 0Z < s.n && e_of s = 0Z then 2Z else if s.n < least then 1Z else 0Z')], cells_spec=[('if s.n < q.at_least then 1Z else if e_of s = 0Z then 2Z else 0Z', 'if 0Z < s.n && e_of s = 0Z then 2Z else if s.n < q.at_least then 1Z else 0Z')],
      index=[('if s.Line_spec.n < q.at_least then 1Z else if Line_spec.e_of s = 0Z then 2Z else 0Z', 'if 0Z < s.Line_spec.n && Line_spec.e_of s = 0Z then 2Z else if s.Line_spec.n < q.at_least then 1Z else 0Z')], plain_line=[('if least <= f.k then (if f.wide = 0Z then 2Z else 0Z) else 1Z', 'if 0Z < f.k && f.wide = 0Z then 2Z else if least <= f.k then 0Z else 1Z')],
      words=[('if s.n < least then 1Z else if Line_spec.e_of s = 0Z then 2Z else 0Z', 'if 0Z < s.n && Line_spec.e_of s = 0Z then 2Z else if s.n < least then 1Z else 0Z'), ('if least <= f.k then (if f.wide = 0Z then 2Z else 0Z) else 1Z', 'if 0Z < f.k && f.wide = 0Z then 2Z else if least <= f.k then 0Z else 1Z'), ('if s.n < q.at_least then 1Z else if Line_spec.e_of s = 0Z then 2Z else 0Z', 'if 0Z < s.n && Line_spec.e_of s = 0Z then 2Z else if s.n < q.at_least then 1Z else 0Z')],
      model=[('why = 1 if len(pairs) < least else 2 if fit is None else 0\n    out', 'why = 2 if pairs and fit is None else 1 if len(pairs) < least else 0\n    out'), ('why = 1 if len(pairs) < least else 2 if fit is None else 0; out', 'why = 2 if pairs and fit is None else 1 if len(pairs) < least else 0; out')])
every('e10', 'the quality counts only when the image has a value', series_spec=[('(match s.quality with Some x -> whole x :: v | None -> v)', '(match s.quality with Some x -> (match s.green with Some _ -> whole x :: v | None -> v) | None -> v)')],
      plain_series=[('(match s.quality with Some v -> if falls_in from stop 0Z s.taken then', '(match s.quality with Some v -> if falls_in from stop 0Z s.taken && not (match s.green with None -> true | Some _ -> false) then')],
      words=[('(match s.quality with Some x -> Frac_spec.whole x :: v | None -> v)', '(match s.quality with Some x -> (match s.green with Some _ -> Frac_spec.whole x :: v | None -> v) | None -> v)'), ('(match s.quality with Some v -> if Common_plain.falls_in from stop 0Z s.taken then', '(match s.quality with Some v -> if Common_plain.falls_in from stop 0Z s.taken && not (match s.green with None -> true | Some _ -> false) then')],
      model=[('for *_, g in near if g is not None', 'for _, v, g in near if g is not None and v is not None')])
every('e11', 'the degree is at most n - 2', rings_spec=[('(smaller q.degree (n - 1Z))', '(smaller q.degree (n - 2Z))')], plain_rings=[('if n <= q.degree then n - 1Z else q.degree', 'if n - 1Z <= q.degree then n - 2Z else q.degree')], rings_laws=[('if n <= q.degree then n - 1Z else q.degree', 'if n - 1Z <= q.degree then n - 2Z else q.degree')],
      heart_laws=[('if n <= q.degree then n - 1Z else q.degree', 'if n - 1Z <= q.degree then n - 2Z else q.degree', 0)], words=[('if n <= q.degree then n - 1Z else q.degree', 'if n - 1Z <= q.degree then n - 2Z else q.degree')], contract=[('if Bigint.( <= ) n q.Asked_spec.degree then Bigint.( - ) n 1Z else', 'if Bigint.( <= ) (Bigint.( - ) n 1Z) q.Asked_spec.degree then Bigint.( - ) n 2Z else')], model=[('pieces(n, min(degree, n - 1))', 'pieces(n, min(degree, n - 2))')])
every('e12', 'with cut, a filled value above 1 or below -1 is left as it is but an own value counts only from B - A >= L on: the last window that is cut is empty', series_spec=[('if q.cut && q.last < e then q.last else e', 'if q.cut && q.last < e then d else e')], plain_series=[('if q.cut && q.last <= d + q.length then q.last else', 'if q.cut && q.last < d + q.length then d else')],
      words=[('if q.cut && q.last < e then q.last else e', 'if q.cut && q.last < e then d else e'), ('if q.cut && q.last <= d + q.length then q.last else', 'if q.cut && q.last < d + q.length then d else')], model=[('stop = min(d + l, b) if cut else', 'stop = (d if b < d + l else d + l) if cut else')])
both('d15', 'flat y gives the square 0, not M', series_spec=[('(if f_of s = 0Z then None else', '(if f_of s = 0Z then Some 0Z else')])   # for d12, which changes no answer
every('e13', 'cut ends only the window of the last date', series_spec=[('if q.cut && q.last < e then q.last else e', 'if q.cut && q.last < e && q.last < d + q.step then q.last else e')], plain_series=[('if q.cut && q.last <= d + q.length then q.last else', 'if q.cut && q.last <= d + q.length && q.last < d + q.step then q.last else')],
      words=[('if q.cut && q.last < e then q.last else e', 'if q.cut && q.last < e && q.last < d + q.step then q.last else e'), ('if q.cut && q.last <= d + q.length then q.last else', 'if q.cut && q.last <= d + q.length && q.last < d + q.step then q.last else')], model=[('stop = min(d + l, b) if cut else', 'stop = min(d + l, b) if cut and d + s > b else')])   # for e5, which changes no answer
UP = re.compile(r'unknown|canceled|cancelled|resource limit|timed out|timeout', re.I)
def one(name):
    kind, what, patch = C[name]; d = OUT / name; shutil.rmtree(d, ignore_errors=True); d.parent.mkdir(exist_ok=True); subprocess.run(['cp', '-Rc', BUILT, d], check=True); m = None; notes = []
    for f, l in patch.items():
        p = SRC / 'model.py' if f == 'model' else d / f'{f}.ml'; t = p.read_text()
        for old, new, *n in l:
            k = t.count(old)
            if not k and not n: raise SystemExit(f'{name}: not in {f}: {old}')
            t = t.replace(old, new)
        (d / p.name).write_text(t)
    everything = ORDER + LATER; first = next((i for i, x in enumerate(everything) if x in patch), len(everything)); refused = []; strict = '-O3 -w +228-222 -warn-error +228'.split()
    for x in everything[first:]:
        if PLACE.get(x, '').startswith('vox/'): continue
        flags = '-O3 -w -222-228'.split() if PLACE.get(x, '').startswith('zones/') else strict
        p = subprocess.run([VOXC, *flags, '-c', f'{x}.ml'], cwd=d, capture_output=True, text=True)
        if p.returncode:
            t = p.stdout + p.stderr; sort = 'GAVE UP' if UP.search(t) else 'COUNTEREXAMPLE' if re.search('counterexample|counter-example|model', t, re.I) else 'ERROR'; (d / f'{x}.log').write_text(t); refused.append((x, sort)); print(name, x, sort, ' '.join(t.split())[:230], flush=True)
            if x not in LATER:
                p = subprocess.run([VOXC, *flags, '-smt-assume-verified', '-c', f'{x}.ml'], cwd=d, capture_output=True, text=True)
                if p.returncode: print(name, x, 'does not compile on trust', p.stderr[-600:], flush=True); return
            if kind != 'all' and sort == 'COUNTEREXAMPLE': break
    cmx = [f'{x}.cmx' for x in ORDER[:ORDER.index('text_laws')]]
    if kind == 'all' or kind == 'code' and 'run' in patch or not any(s == 'COUNTEREXAMPLE' for _, s in refused):
        p = subprocess.run([VOXC, *strict, *cmx, 'run.ml', '-o', 'image_fits'], cwd=d, capture_output=True, text=True)
        if p.returncode: print(name, 'no program', p.stderr[-300:], flush=True); return
        shutil.copy(SRC / 'examples.py', d); (d / 'model.py').exists() or shutil.copy(SRC / 'model.py', d)
        for n in ('0', '4000'):
            p = subprocess.run([sys.executable, '-I', d / 'examples.py', d / 'image_fits', n], capture_output=True, text=True); (d / f'examples{n}.log').write_text(p.stdout + p.stderr)
            l = [x for x in p.stdout.split('\n') if x.startswith('WRONG')]; notes.append(f"examples {n}: {(p.stdout.strip().split(chr(10)) or [''])[-1][-60:]} first: {l[0][:150] if l else ''}")
    print(name, kind, what, '|', refused, '|', *notes, flush=True)
for n in sys.argv[3:] or C: one(n)
