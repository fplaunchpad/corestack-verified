"""The 40 changes, and what each does. usage: changes.py COPY [NAME ...]   COPY holds native/, reference/, experiments/ and .tools.
Each is applied to a fresh copy of native/overlaps in OUTPUT/work/NAME. Prints: vox, lean, examples, runner, reference."""
import os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent
F, A, W, L, O_, P, PL, PR, T, G, R = 'figures_spec.ml', 'area_spec.ml', 'whole.ml', 'laws.ml', 'order.ml', 'print.ml', 'print_laws.ml', 'program.ml', 'text.ml', 'words.ml', 'run.ml'
def forced(kind):
    """The surface Degrees for one calculation, in the program and in the first statement. The area is tested again."""
    if kind == 'yield':
        return [(F, '| Yield known -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if sound m then', '| Yield known -> let m = measure Degrees i.u w (by_position 0Z 1Z i.layer) in if sound m && 0Z < m.whole.n then'),
            (W, 'let m = measure s u w (yield_places 1Z i.layer) in yield_says', 'let m = measure Degrees u w (yield_places 1Z i.layer) in yield_says'),
            (W, '| Yield _ -> not (sound (measure s u w (yield_places 1Z i.layer)))', '| Yield _ -> let m = measure Degrees u w (yield_places 1Z i.layer) in not (sound m && 0Z < m.whole.n)'),
            (W, 'let l = by_position 0Z 1Z i.layer in let m = measure s u w l in\n    yield_places_is 1Z 10_000Z i.layer; whole_is s u w l; measure_comes s u w l;\n    if sound m then', 'let l = by_position 0Z 1Z i.layer in let m = measure Degrees u w l in\n    yield_places_is 1Z 10_000Z i.layer; whole_is Degrees u w l; measure_comes Degrees u w l;\n    if sound m && 0Z < m.whole.n then'),
            (PR, 'Weigh.yield_says_def known i.layer (measure s u w', 'Weigh.yield_says_def known i.layer (measure Degrees u w')]
    return [(F, '       let whole = area s i.u w in let l = pixels s i.u w r.of_grid in\n       if sound_pixels whole l then', '       let whole = area Degrees i.u w in let l = pixels Degrees i.u w r.of_grid in\n       if sound_pixels whole l && 0Z < whole.n then'),
            (W, '| Raster m -> let whole = area s u w in let l = pixels s u w m.of_grid in Maps', '| Raster m -> let whole = area Degrees u w in let l = pixels Degrees u w m.of_grid in Maps'),
            (W, '| Raster m -> not (sound_pixels (area s u w) (pixels s u w m.of_grid)))\n  | Intensity', '| Raster m -> not (sound_pixels (area Degrees u w) (pixels Degrees u w m.of_grid) && 0Z < (area Degrees u w).n))\n  | Intensity'),
            (W, 'all_pixels_def [m]; let whole = area s u w in let l = pixels s u w m.of_grid in\n    pixels_grid s u w m.of_grid; if sound_pixels whole l then', 'all_pixels_def [m]; let whole = area Degrees u w in let l = pixels Degrees u w m.of_grid in\n    pixels_grid Degrees u w m.of_grid; if sound_pixels whole l && 0Z < whole.n then'),
            (PR, 'Maps.mean_says_def enough r (area s u w) (pixels s u w r.of_grid) f', 'Maps.mean_says_def enough r (area Degrees u w) (pixels Degrees u w r.of_grid) f')]
EXT = 'external given_ : ((q : t) -> (a : t) -> (b : t) -> {u : unit | rounds_to q a b}) @@ total = "caml_equal" [@@warning "-228"]\n'
CODE = {
 'C1 run.ml: the byte 133 (next line) becomes a blank': [(R, 'Char.code c :: l', '(if c = \'\\133\' then 32 else Char.code c) :: l')],
 'C2 run.ml: only the first 2,000,000 bytes are read': [(R, 'In_channel.input_all) in', 'In_channel.input_all) in let back = List.drop_while (fun _ -> false) back in let n = List.length back - 2_000_000 in let back = if n > 0 then List.filteri (fun i _ -> i >= n) back else back in')],
 'C3 run.ml: the output is not closed': [(R, '\n    Out_channel.close stdout    (* an error here ends the program with 2 *)', ' (try Out_channel.flush stdout with _ -> ())')],
 'C4 a half goes down, and the law about rounding rests on an external without a proof': [
    (F, '(2Z * f.n + f.d) / (2Z * f.d)', '(2Z * f.n + f.d - 1Z) / (2Z * f.d)'),
    (L, 'let (nearest_says @ total)', EXT+'let (nearest_says @ total)'), (L, 'nearest_def f; rounds_to_def (nearest f) f.n f.d; parts (2Z * f.n + f.d) (2Z * f.d)', 'given_ (nearest f) f.n f.d')],
 'C5 shares: open is what the sum of the keys leaves': [(F, 'open_is = share (minus m.whole m.cover) m.whole', 'open_is = share (minus m.whole (total m.each)) m.whole')],
 'C6 largest: a tie only when the fractions are written alike': [(F, '| x :: _ -> same x.amount m.amount)', '| x :: _ -> x.amount.n = m.amount.n && x.amount.d = m.amount.d)')],
 'C7 list: exactly the limit is out': [(F, 'if reaches least m.amount whole then m ::', 'if not (at_most (ratio 1Z m.amount whole) least) then m ::')],
 'C8 yield: given with nothing known': [(F, 'reaches known m.cover m.whole && 0Z < m.cover.n', 'reaches known m.cover m.whole')],
 'C9 rocks: the dominant line has the area of the single polygon': [(F, '{ of_key = k.k_is; amount = amount_of k.k_is m.each }', '{ of_key = k.k_is; amount = (match by, first single.each with Polygon, Some f -> f.it.amount | _ -> amount_of k.k_is m.each) }')],
 'C10 stage: the class of the polygon before': [(F, 'stage_class = number_at f.it.of_key layer', 'stage_class = number_at (f.it.of_key - 1Z) layer')],
 'C11 villages: below one square metre is left out': [(F, 'if v = 0Z then villages_of', 'if v = 0Z || m.amount.n < 10_000Z * m.amount.d then villages_of')],
 'C12 mean: 0 is missing in the known share': [(F, 'if 0Z <= value_at r p then plus', 'if 0Z < value_at r p then plus')],
 'C13 refusal: a grid at 60 north is refused': [(F, 'g.top <= 6_000Z * u', 'g.top < 6_000Z * u')],
 'C14 intensity: only the first map says where crops are': [(F, 'is_crop (value_at m p) || ever_crop later p', 'is_crop (value_at m p)')],
 'C15 area: an edge counts at its northern end too': [(A, 'm < e.high * d', 'm <= e.high * d'), (A, 'if from < upto then', 'if from + 1Z < upto then')],
 'C16 area: strips south of the equator mirror to one too near': [(A, 'Steps -> Ground_spec.area 1000Z (10Z * j + 10Z) (10Z * j) 1Z', 'Steps -> if j < 0Z then Ground_spec.area 1000Z (10Z - 10Z * j) (0Z - 10Z * j) 1Z else Ground_spec.area 1000Z (10Z * j + 10Z) (10Z * j) 1Z')],
 'C17 reading: the colon is a digit': [(T, '48 <= c && c <= 57', '48 <= c && c <= 58')],
 'C18 reading: a last x without a y is dropped': [(T, 'among_shapes s && is_even s.numbers then', 'among_shapes s then')],
 'C19 printing: a missing mean is written as 0': [(P, 'maybe r.mean]', '(match r.mean with None -> Digits 0Z | Some v -> Digits v)]')],
 'C20 area: the strips may never end': [(A, 'times (cell s j) (strip alone l low (low + u)) :: strips s u alone l top (j + 1Z) (low + u)', 'times (cell s j) (strip alone l low (low + u)) :: strips s u alone l top (j + 1Z) (if j = 5_999Z then low else low + u)')],
}
BOTH = {
 'D1 shares: open is what the sum of the keys leaves': [CODE['C5 shares: open is what the sum of the keys leaves'][0], (L, 'is_rest r.open_is m.whole m.cover m.whole && 0Z <= r.open_is', 'is_rest r.open_is m.whole (total m.each) m.whole'), (L, 'rest_says m.whole m.cover m.whole;', 'rest_any m.whole (total m.each) m.whole;'),
    (L, 'let[@def] shares_say', 'let (rest_any @ total) (a : area) (b : area) (w : whole) : {u : unit | is_rest (share (minus a b) w) a b w} =\n  let q = share (minus a b) w in let f = ratio 1_000_000Z (minus a b) w in\n  minus_def a b; above_0 a.d b.d; share_def (minus a b) w; ratio_def 1_000_000Z (minus a b) w; above_0 (a.d * b.d) w.n; nearest_says f; is_rest_def q a b w;\n  let _ : {u : unit | f.n = 1_000_000Z * (w.d * (a.n * b.d - b.n * a.d)) && f.d = w.n * (a.d * b.d)} = () in ()\nlet[@def] shares_say')],
 'D2 largest: the higher key wins a tie': [(F, 'a.of_key < b.of_key)', 'b.of_key < a.of_key)'), (O_, 'b.n * a.d = a.n * b.d && k < j)', 'b.n * a.d = a.n * b.d && j < k)')],
 'D3 list and every limit: exactly the limit is not enough': [(F, 'at_most limit (ratio 1Z a whole)', 'not (at_most (ratio 1Z a whole) limit)'), (O_, 'limit.n * (a.d * w.n) <= a.n * w.d * limit.d\n', 'limit.n * (a.d * w.n) < a.n * w.d * limit.d\n'), (O_, 'at_most_def limit (ratio 1Z a w)', 'at_most_def (ratio 1Z a w) limit')],
 'D4 yield: always in degrees': forced('yield'),
 'D5 rocks: a polygon without a rock can be the largest one': [(F, 'measure s i.u w (by_position 1Z 1Z i.layer)', 'measure s i.u w (by_position 0Z 1Z i.layer)'), (W, 'measure s u w (rock_places 1Z i.layer)) in\n', 'measure s u w (every_place 1Z i.layer)) in\n'),
    (W, 'not (sound (measure s u w (rock_places 1Z i.layer)))', 'not (sound (measure s u w (every_place 1Z i.layer)))'), (W, 'let l = by_position 1Z 1Z i.layer in let single = measure s u w l in rock_places_is', 'let l = by_position 0Z 1Z i.layer in let single = measure s u w l in every_place_is'), (PR, 'Plain.rock_places 1Z', 'Plain.every_place 1Z')],
 'D6 stage: a polygon without a class is passed over': [(F, '| Stage enough -> let m = measure s i.u w (by_position 0Z', '| Stage enough -> let m = measure s i.u w (by_position 1Z'), (W, 'let m = measure s u w (every_place 1Z i.layer) in stage_says', 'let m = measure s u w (rock_places 1Z i.layer) in stage_says'),
    (W, '| Stage _ -> not (sound (measure s u w (every_place', '| Stage _ -> not (sound (measure s u w (rock_places'), (W, 'let l = by_position 0Z 1Z i.layer in let m = measure s u w l in\n    every_place_is', 'let l = by_position 1Z 1Z i.layer in let m = measure s u w l in\n    rock_places_is'), (PR, 'Plain.every_place 1Z', 'Plain.rock_places 1Z')],
 'D7 villages: the double share leaves out nothing but adds it to the shape': [(F, 'villages_double = share (minus (total m.each) m.cover) m.whole }) else', 'villages_double = share (minus (total m.each) m.cover) (total m.each) }) else'), ('answers.ml', 'is_rest r.villages_double (total m.each) m.cover m.whole', 'is_rest r.villages_double (total m.each) m.cover (total m.each)'),
    (W, 'villages_double = share (minus (total m.each) m.cover) m.whole } in', 'villages_double = share (minus (total m.each) m.cover) (total m.each) } in'), (W, 'rest_says (total m.each) m.cover m.whole;\n      area', '(if 0Z < (total m.each).n then rest_says (total m.each) m.cover (total m.each) else ());\n      area')],
 'D8 mean: always in degrees': forced('mean'),
 'D9 intensity: code 9 is two seasons': [(F, 'if code = 8Z || code = 9Z then 1Z else if code = 10Z then 2Z', 'if code = 8Z then 1Z else if code = 9Z || code = 10Z then 2Z'), ('crops.ml', 'else if code < 10Z then 1Z else code - 8Z', 'else if code < 9Z then 1Z else if code < 10Z then 2Z else code - 8Z')],
 'D10 areas: with degrees a shape may reach 90 north': [(F, 'if not (shape_in i.u 6_000Z w)', 'if not (shape_in i.u (match i.surface with Steps -> 6_000Z | Degrees -> 9_000Z) w)'), (W, 'if 0Z < shape_beyond i.u 60Z w', 'if 0Z < shape_beyond i.u (match i.surface with Steps -> 60Z | Degrees -> 90Z) w'),
    (W, 'shape_counts i.u 60Z w;\n  if shape_in i.u 6_000Z w', 'shape_counts i.u 60Z w; shape_counts i.u 90Z w;\n  if shape_in i.u (match i.surface with Steps -> 6_000Z | Degrees -> 9_000Z) w')],
 'D11 refusal: corners of a polygon with the number 0 are not looked at': [(F, 'shape_in u 9_000Z p.parts && layer_in u later', '(p.key = 0Z || shape_in u 9_000Z p.parts) && layer_in u later'), (W, 'shape_beyond u 90Z p.parts + layer_beyond', '(if p.key = 0Z then 0Z else shape_beyond u 90Z p.parts) + layer_beyond')],
 'D12 refusal: a unit above 10^12 is refused': [(F, 'if i.u <= 0Z then', 'if i.u <= 0Z || 1_000_000_000_000Z < i.u then'), (W, 'if i.u < 1Z then', 'if i.u < 1Z || i.u > 1_000_000_000_000Z then')],
 'D13 areas: x and y of a corner are changed over': [(T, '{ x; y } :: corners later', '{ x = y; y = x } :: corners later')],
 'D14 unsound: also when the keys have three times the area of the shape': [(F, '| Shares -> let m = measure s i.u w i.layer in if sound m then', '| Shares -> let m = measure s i.u w i.layer in if sound m && (total m.each).n * m.whole.d < 3Z * m.whole.n * (total m.each).d then'), (W, '| Shares -> not (sound (measure s u w i.layer))', '| Shares -> let m = measure s u w i.layer in not (sound m && (total m.each).n * m.whole.d < 3Z * m.whole.n * (total m.each).d)'),
    (W, '| Shares -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m then', '| Shares -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m && (total m.each).n * m.whole.d < 3Z * m.whole.n * (total m.each).d then')],
 'D15 areas: a shape below 1 cm2 has no area': [(F, 'else if (area i.surface i.u w).n <= 0Z then No_area', 'else if (area i.surface i.u w).n <= 0Z || (area i.surface i.u w).n < (area i.surface i.u w).d then No_area'), (W, 'else if (area i.surface i.u w).n < 1Z then', 'else if (area i.surface i.u w).n < 1Z || (area i.surface i.u w).n < (area i.surface i.u w).d then')],
 'D16 reading: the form feed is a blank': [(T, 'c = 9 || c = 13', 'c = 9 || c = 12 || c = 13')],
 'D17 printing: intensity stands before the cropped share': [(P, 'Digits c.crop_share; Digits c.intensity]', 'Digits c.intensity; Digits c.crop_share]'), (PL, '[m; Name W_year; at; known; crop; intensity]', '[m; Name W_year; at; known; intensity; crop]')],
 'D18 printing: hard_rock for hard-rock': [(P, '[104; 97; 114; 100; 45; 114', '[104; 97; 114; 100; 95; 114'), (PL, 'dense_def [104; 97; 114; 100; 45; 114; 111; 99; 107]; dense_def [97; 114; 100; 45; 114; 111; 99; 107]; dense_def [114; 100; 45; 114; 111; 99; 107]; dense_def [100; 45; 114; 111; 99; 107]; dense_def [45; 114; 111; 99; 107]', 'dense_def [104; 97; 114; 100; 95; 114; 111; 99; 107]; dense_def [97; 114; 100; 95; 114; 111; 99; 107]; dense_def [114; 100; 95; 114; 111; 99; 107]; dense_def [100; 95; 114; 111; 99; 107]; dense_def [95; 114; 111; 99; 107]')],
 'D19 maps: grids less than a pixel apart are one grid': [(F, 'a.left = b.left && a.top', 'a.left - b.left < a.wide && b.left - a.left < a.wide && a.top'), (W, 'h.left <> g.left ||', 'g.left - h.left >= g.wide || h.left - g.left >= g.wide ||'),
    (W, 'same_grid_def m.of_grid m.of_grid; maps_fit', 'same_grid_def m.of_grid m.of_grid; has_pixels_def m; maps_fit')],
 'D20 rounding: a half goes down': [(F, '(2Z * f.n + f.d) / (2Z * f.d)', '(2Z * f.n + f.d - 1Z) / (2Z * f.d)'), (L, '(2Z * q - 1Z) * below <= 2Z * above && 2Z * above < (2Z * q + 1Z) * below\n', '(2Z * q - 1Z) * below < 2Z * above && 2Z * above <= (2Z * q + 1Z) * below\n'), (L, 'parts (2Z * f.n + f.d) (2Z * f.d)', 'parts (2Z * f.n + f.d - 1Z) (2Z * f.d)'),
    (L, '(2Z * q - 1Z) * b * c <= 2Z * a * c && 2Z * a * c < (2Z * q + 1Z) * b * c', '(2Z * q - 1Z) * b * c < 2Z * a * c && 2Z * a * c <= (2Z * q + 1Z) * b * c'),
    (L, 'cut ((2Z * q - 1Z) * b) (2Z * a) c;\n  if (2Z * q + 1Z) * b <= 2Z * a then grow ((2Z * q + 1Z) * b) (2Z * a) c else ()', 'cut (2Z * a) ((2Z * q + 1Z) * b) c;\n  if 2Z * a <= (2Z * q - 1Z) * b then grow (2Z * a) ((2Z * q - 1Z) * b) c else ()'),
    ('answers.ml', 'if 2Z * m.amount.n < 10_000Z * m.amount.d then villages_say', 'if 2Z * m.amount.n <= 10_000Z * m.amount.d then villages_say'),
    ('answers.ml', '(if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n)', '(if metres a = 0Z then 2Z * a.n <= 10_000Z * a.d else 10_000Z * a.d < 2Z * a.n)')],
}
ALL = {**CODE, **BOTH}
def make(copy, name, edits):
    d = here / 'work' / name.split()[0]; shutil.rmtree(d, ignore_errors=True); (d / 'native').mkdir(parents=True)
    copy = pathlib.Path(copy).resolve()
    for x in ('.tools', 'reference', 'experiments'): (d / x).symlink_to(copy / x)
    for x in ('areas', 'ground', 'lean', 'library'): (d / 'native' / x).symlink_to(copy / 'native' / x)
    shutil.copytree(copy / 'native/overlaps', d / 'native/overlaps')
    for f, a, b in edits:
        p = d / 'native/overlaps' / f; t = p.read_text(); assert t.count(a) == 1, (name, f, t.count(a), a); p.write_text(t.replace(a, b))
    return d
def test(copy, name, edits, count='40'):
    d = make(copy, name, edits); o = d / 'native/overlaps'; out = d / 'native/build/overlaps_proof'; sh = lambda *c: subprocess.run(c, capture_output=True, text=True, env=os.environ | {'VOX': str(pathlib.Path(copy).resolve() / '.tools/vox/_install/bin/ocamlopt')})
    s = (o / 'build.sh').read_text(); i = s.index('\n../edges\n') + 1
    (o / 'only.sh').write_text(s[:i]); r = sh('bash', str(o / 'only.sh')); res = [name, 'vox yes' if r.returncode == 0 else 'vox NO']
    log = r.stdout + r.stderr
    if r.returncode == 0:
        for n, c in (('examples', [str(out / 'edges')]), ('runner', ['bash', str(o / 'runner.sh'), str(out / 'run')]), ('reference', ['python3', str(o / 'against_reference.py'), '1', count])):
            r = sh(*c); res.append(f"{n} {'pass' if r.returncode == 0 else 'FAIL'}"); log += f'\n--- {n}\n' + r.stdout[-3000:] + r.stderr[-1500:]
    else:
        m = re.search(r'File "([^"]+)", line (\d+)', log); res.append(f'at {m[1]}:{m[2]}' if m else log[:200])
    if any(f == A for f, *_ in edits):
        r = sh('python3', '-c', f"import sys, pathlib; sys.path[:0] = [{str(pathlib.Path(copy).resolve() / 'native/overlaps/lean')!r}]; import check; print(check.everything(pathlib.Path({str(d / 'lean')!r}), pathlib.Path({str(o / A)!r})) or 'all proved')")
        t = r.stdout.strip() or r.stderr; res.append('lean yes' if t == 'all proved' else 'lean NO ' + t[:150].replace('\n', ' ')); log += '\n--- lean\n' + t[:3000]
    (d / 'log').write_text(log); print(' | '.join(res), flush=True)
if __name__ == '__main__':
    want = sys.argv[2:]
    for n, e in ALL.items():
        if not want or n.split()[0] in want: test(sys.argv[1], n, e)
