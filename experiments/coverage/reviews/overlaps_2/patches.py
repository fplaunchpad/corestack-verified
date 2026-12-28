"""The 40 changes of the second review of native/overlaps, written before breaks.py was opened.
usage: patches.py ROOT WORK [NAME ...]    ROOT has native/ (with build/overlaps_proof/run and, for Lean, mathlib kept) and .tools
Each change is made on a small copy in WORK. Prints whether Vox (and Lean, where area_spec.ml or ground is touched) accepts
it, which tests catch it, and what the changed and the unchanged program print on an input where they differ."""
import os, pathlib, re, shutil, subprocess, sys, importlib.util
root, work = map(lambda p: pathlib.Path(p).resolve(), sys.argv[1:3]); names = sys.argv[3:]
nat = root/'native'; env = os.environ | {'VOX': str(root/'.tools/vox/_install/bin/ocamlopt'), 'PYTHONDONTWRITEBYTECODE': '1'}
S, F, L, R, W, M, C, A, P = 'area_spec.ml', 'figures_spec.ml', 'laws.ml', 'order.ml', 'weigh.ml', 'maps.ml', 'crops.ml', 'answers.ml', 'plain.ml'
sq = 'shape part ring 0 0 1000000 0 1000000 1000000 0 1000000'
bx = lambda a, b: f'part ring {a} 0 {b} 0 {b} 1000000 {a} 1000000'
pl = lambda k, a, b: f'polygon {k} {bx(a*10000, b*10000)} '
mp = lambda *rows, per=1, dx=500000, dy=None: f' map 0 1000000 {dx} {dy or 1000000//len(rows)} {len(rows)} {len(rows[0].split())} {per} ' + ' '.join('row '+r for r in rows)
c, d = {}, {}   # code alone; definition (or contract) and code together
# ---------------------------------------------------------------- run.ml
c['c1 capitals are read as small letters'] = ([('run.ml', 'l) [] (In', 'l) [] (String.lowercase_ascii @@ In')], 'SHARES steps 1000000 '+sq)
c['c2 only the first million bytes are read'] = ([('run.ml', 'In_channel.input_all) in', '(fun ch -> let b = Bytes.create 1_000_000 in Bytes.sub_string b 0 (let rec go at = match In_channel.input ch b at (1_000_000 - at) with 0 -> at | n -> go (at + n) in go 0))) in')],
    'shares steps 1000000 '+pl(1, 0, 50)+(' '*999_900)+sq)
c['c3 more files are given and only the first is read'] = ([('run.ml', '[| _; path |] ->', 'a when Array.length a >= 2 -> let path = a.(1) in')], ('two files', 'shares steps 1000000 '+sq))
c['c4 bytes that are no ASCII are left out'] = ([('run.ml', 'l c -> Char.code c :: l', "l c -> if c > '\\127' then l else Char.code c :: l")], 'shares steps 1000000 '+pl(1, 0, 50).replace('500000', '500\u00a0000')+sq)
c['c5 a form feed is a blank'] = ([('run.ml', 'Char.code c :: l', "(if c = '\\012' then 32 else Char.code c) :: l")], 'shares\x0csteps 1000000 '+sq)
c['c6 only the first line is read'] = ([('run.ml', 'In_channel.input_all) in', '(fun ch -> Option.value ~default:"" (In_channel.input_line ch))) in')], 'shares steps 1000000\n'+pl(1, 0, 50)+'\n'+sq)
# ---------------------------------------------------------------- elsewhere
c['c7 edges of one part are not cut where they cross'] = ([(S, 'if from < upto then\n', 'if e.part = f.part then rest else if from < upto then\n')], None)
c['c8 the first part of the shape counts for the other too'] = ([(S, 'p < 0Z || in_second later', 'p <= 0Z || in_second later')], None)
c['c9 the last strip is left out when it is not full'] = ([(S, 'if 0Z < u && low < top then times', 'if 0Z < u && low + u <= top then times')], None)
c['c10 the first column is one too far east'] = ([(S, '(most 0Z ((west - g.left) / g.wide)) (down', '(most 0Z ((west - g.left) / g.wide + 1Z)) (down')], None)
c['c11 a yield of 0 is not known'] = ([(F, '| Yield known -> let m = measure s i.u w (by_position 0Z 1Z i.layer)', '| Yield known -> let m = measure s i.u w (by_position 1Z 1Z i.layer)')], None)
c['c12 south of the equator the cell of the next strip'] = ([(S, 'match s with Steps -> Ground_spec.area 1000Z (10Z * j + 10Z) (10Z * j) 1Z', 'match s with Steps -> if j < 0Z then Ground_spec.area 1000Z (10Z * j) (10Z * j - 10Z) 1Z else Ground_spec.area 1000Z (10Z * j + 10Z) (10Z * j) 1Z')], None)
c['c13 villages of 1 m2 are left out'] = ([(F, 'if v = 0Z then villages_of', 'if v <= 1Z then villages_of')], None)
c['c14 a year sees only the maps from its own on'] = ([(F, ':: years_of enough gap maps whole l later', ':: years_of enough gap later whole l later')], None)
c['c15 a farm is as large as its pixels'] = ([(F, 'if sound_pixels whole l then Figures (mean_of enough r whole l)', 'if sound_pixels whole l then Figures (mean_of enough r (total_pixels l) l)')], None)
c['c16 open and double are exchanged for rocks'] = ([('print.ml', '([Digits n; Name W_none; Digits r.none] :: [Digits n; Name W_double; Digits r.rocks_double]', '([Digits n; Name W_none; Digits r.rocks_double] :: [Digits n; Name W_double; Digits r.none]')], None)
c['c17 the last shape is left out'] = ([(F, "| w :: later -> for_shape i w :: for_shapes i later", "| w :: later -> (match later with [] -> [] | _ -> for_shape i w :: for_shapes i later)")], None)
c['c18 a last number without another is dropped'] = ([('text.ml', 'if among_shapes s && is_even s.numbers then', 'if among_shapes s then')], None)
c['c19 an unknown word is passed over'] = ([('text.ml', '| Unknown -> fail s\n', '| Unknown -> s\n')], None)
c['c20 the largest polygon without a class gives no stage'] = ([(F, 'if reaches enough f.it.amount m.whole then Some { stage_line', 'if reaches enough f.it.amount m.whole && 0Z < number_at f.it.of_key layer then Some { stage_line')], None)
# ---------------------------------------------------------------- definition and code
down = 'let[@def] nearest_down (f : fraction) : t = 0Z - ((0Z - 2Z * f.n + f.d) / (2Z * f.d))\n'
near = 'let[@def] near_down (q : t) (above : t) (below : t) : bool = (2Z * q - 1Z) * below < 2Z * above && 2Z * above <= (2Z * q + 1Z) * below\nlet (down_says @ total) (f : {f : fraction | 0Z < f.d}) : {u : unit | near_down (nearest_down f) f.n f.d} =\n  nearest_down_def f; near_down_def (nearest_down f) f.n f.d; parts (0Z - 2Z * f.n + f.d) (2Z * f.d)\n'
stays = '''let (stays_down @ total) (q : t) (above : t) (below : {b : t | 0Z < b && near_down q above b}) (low : {l : t | l * below <= above}) (high : {h : t | above <= h * below}) :
    {u : unit | low <= q && q <= high} =
  near_down_def q above below;
  if q < low then grow (q + 1Z) low below else ();
  if high < q then grow (high + 1Z) q below else ()

'''
d['d1 a half of a share goes down'] = ([(F, 'let[@def] share (a : fraction) (whole : fraction) : t = nearest (', down+'let[@def] share (a : fraction) (whole : fraction) : t = nearest_down ('),
    (L, '(* {1 Shares and areas} *)\n', near+stays+'(* {1 Shares and areas} *)\n'),
    (L, '(w : fraction) : bool = rounds_to q (1000Z', '(w : fraction) : bool = near_down q (1000Z'),
    (L, 'above_0 w.n a.d; nearest_says f; is_share_def (share a w) a w;', 'above_0 w.n a.d; down_says f; is_share_def (share a w) a w;'),
    (L, 'sign a.n w.d; stays q', 'sign a.n w.d; stays_down q'),
    (L, 'rounds_to q (1_000_000Z * (w.d', 'near_down q (1_000_000Z * (w.d'),
    (L, 'above_0 (a.d * b.d) w.n; nearest_says f;', 'above_0 (a.d * b.d) w.n; down_says f;'),
    (L, 'sign (a.n * b.d - b.n * a.d) w.d; rounds_to_def q f.n f.d;', 'sign (a.n * b.d - b.n * a.d) w.d; near_down_def q f.n f.d;')],
    'shares degrees 1000000 polygon 1 '+bx(0, 499_999).replace('499999', '499999')+' '+'shape part ring 0 0 2000000 0 2000000 1000000 0 1000000')
d['d2 a half of a year and of a mean goes down'] = ([(F, 'let[@def] share (a', down+'let[@def] share (a'),
    (F, 'then Some (nearest (ratio 10_000Z (summed', 'then Some (nearest_down (ratio 10_000Z (summed'), (F, 'then 0Z else nearest (ratio 10_000Z (season', 'then 0Z else nearest_down (ratio 10_000Z (season'),
    (F, 'Yield_is { over_whole = nearest (', 'Yield_is { over_whole = nearest_down ('), (F, 'then Some (nearest (ratio 100Z', 'then Some (nearest_down (ratio 100Z'),
    (L, '(* {1 Shares and areas} *)\n', near+stays+'(* {1 Shares and areas} *)\n'),
    (W, '(of_area : fraction) : bool = rounds_to q (unit', '(of_area : fraction) : bool = near_down q (unit'),
    (W, 'is_mean (nearest (ratio unit sum a)) unit sum a} =', 'is_mean (nearest_down (ratio unit sum a)) unit sum a} ='),
    (W, 'above_0 sum.d a.n; nearest_says f; is_mean_def (nearest f)', 'above_0 sum.d a.n; down_says f; is_mean_def (nearest_down f)'),
    (W, '  stays q (unit * (sum.n', '  stays_down q (unit * (sum.n'),
    (W, 're:nearest \\(ratio 100Z', 'nearest_down (ratio 100Z'), (W, '  rounds_to_def (nearest_down (ratio', '  near_down_def (nearest_down (ratio'),
    (C, 'let q = nearest (ratio', 'let q = nearest_down (ratio'),
    (M, 'let q = nearest (ratio', 'let q = nearest_down (ratio'), (M, 'of_area = 0', 'of_area = 0'),
    (M, 'k.d }; rounds_to_def q a b;', 'k.d }; near_down_def q a b;'),
    (M, 'let (sound_below @ total)', "let (not_neg_down @ total) (q : t) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b && near_down q a b}) : {u : unit | 0Z <= q} =\n  near_down_def q a b; if q < 0Z then grow (2Z * q + 1Z) (-1Z) b else ()\nlet (sound_below @ total)"),
    (M, 'sign s.n over.d; not_negative q', 'sign s.n over.d; not_neg_down q')],
    'mean 0 1 degrees 1000000 '+sq+mp('0 1', per=10000))
clip = 'share (let r = minus m.whole (total m.each) in if r.n < 0Z then zero () else r) m.whole'
law3 = 'let[@def] what_is_left (q : t) (a : fraction) (b : fraction) (w : fraction) : bool = if a.n * b.d < b.n * a.d then q = 0Z else is_rest q a b w\n'
d['d3 open is 1 less the sum of the shares, at least 0'] = ([(F, 'open_is = share (minus m.whole m.cover) m.whole', 'open_is = '+clip), (F, 'none = share (minus m.whole m.cover) m.whole', 'none = '+clip),
    (L, 'let[@def] shares_say (s', law3+'''let (left_says @ total) (a : whole) (b : area) : {u : unit | let q = share (let r = minus a b in if r.n < 0Z then zero () else r) a in what_is_left q a b a && 0Z <= q} =
  let q = share (let r = minus a b in if r.n < 0Z then zero () else r) a in what_is_left_def q a b a; minus_def a b; zero_def ();
  if a.n * b.d < b.n * a.d then begin let z = zero () in share_says z a; is_share_def (share z a) z a; above_0 a.n z.d; stays (share z a) 0Z (a.n * z.d) 0Z 0Z end else rest_says a b a
let[@def] shares_say (s'''),
    (L, 'is_rest r.open_is m.whole m.cover m.whole', 'what_is_left r.open_is m.whole (total m.each) m.whole'), (A, 'is_rest r.none m.whole m.cover m.whole', 'what_is_left r.none m.whole (total m.each) m.whole'),
    (L, 'at_most_def m.cover (total m.each); rest_says m.whole m.cover m.whole;', 'at_most_def m.cover (total m.each); left_says m.whole (total m.each);'),
    (A, 'lines_right s m.whole m.each; rest_says m.whole m.cover m.whole;\n  total_sign m.whole m.each;', 'lines_right s m.whole m.each;\n  total_sign m.whole m.each; left_says m.whole (total m.each);')],
    'shares degrees 1000000 '+pl(1, 0, 40)+pl(2, 0, 40)+sq)
cap = lambda: '(let r = minus (total m.each) m.cover in if at_most r m.cover then r else m.cover)'
law4 = '''let[@def] is_twice (q : t) (a : fraction) (b : fraction) (w : fraction) : bool =
  if (a.n * b.d - b.n * a.d) * b.d <= b.n * (a.d * b.d) then is_rest q a b w else is_share q b w
let (twice_says @ total) (a : area) (b : {b : area | b.n * a.d <= a.n * b.d}) (w : whole) : {u : unit | let q = share (let r = minus a b in if at_most r b then r else b) w in is_twice q a b w && 0Z <= q} =
  let q = share (let r = minus a b in if at_most r b then r else b) w in let r = minus a b in minus_def a b; at_most_def r b; is_twice_def q a b w;
  if at_most r b then rest_says a b w else begin share_says b w; is_share_def q b w; sign b.n w.d; above_0 w.n b.d; rounds_to_def q (1000Z * (1000Z * (b.n * w.d))) (w.n * b.d); if q < 0Z then grow (2Z * q + 1Z) (-1Z) (w.n * b.d) else () end
'''
d['d4 a place in three regions is double only once'] = ([(F, 're:share \\(minus \\(total m\\.each\\) m\\.cover\\) m\\.whole', f'share {cap()} m.whole'), ('whole.ml', 're:share \\(minus \\(total m\\.each\\) m\\.cover\\) m\\.whole', f'share {cap()} m.whole'),
    (L, 'let[@def] shares_say (s', law4+'let[@def] shares_say (s'), (L, 'is_rest r.double_is', 'is_twice r.double_is'), (W, 'is_rest r.double_too', 'is_twice r.double_too'), (A, 'is_rest r.rocks_double', 'is_twice r.rocks_double'), (A, 'is_rest r.villages_double', 'is_twice r.villages_double'),
    (L, 'rest_says m.whole m.cover m.whole; rest_says (total', 'rest_says m.whole m.cover m.whole; twice_says (total'), (W, 'rest_says t m.cover w;', 'twice_says t m.cover w;'), (A, 'rest_says (total m.each) m.cover m.whole', 'twice_says (total m.each) m.cover m.whole'), ('whole.ml', 'rest_says (total m.each) m.cover m.whole', 'twice_says (total m.each) m.cover m.whole')],
    'shares degrees 1000000 '+pl(1, 0, 40)+pl(2, 0, 40)+pl(3, 0, 40)+sq)
d['d5 shares of villages from the rounded square metres'] = ([(F, 'its_share = share m.amount whole } :: villages_of', 'its_share = share { n = v; d = 1Z } { n = most 1Z (metres whole); d = 1Z } } :: villages_of'),
    (A, 'is_share v.its_share m.amount w && 0Z <= v.its_share && v.its_share <= 1_000_000Z', 'is_share v.its_share { n = v.metres; d = 1Z } { n = most 1Z (metres w); d = 1Z } && 0Z <= v.its_share'),
    (A, 'metres_say m.amount; share_says m.amount w; share_range (share m.amount w) m.amount w\n', '''metres_say m.amount; let a = { n = metres m.amount; d = 1Z } in let b = { n = most 1Z (metres w); d = 1Z } in most_def 1Z (metres w); share_says a b;
    is_share_def (share a b) a b; not_negative (share a b) (1000Z * (1000Z * (a.n * b.d))) (b.n * a.d)\n''')],
    'villages steps 1000000 polygon 7 part ring 0 0 900 0 900 1300 0 1300 shape part ring 0 0 2600 0 2600 1300 0 1300')
d['d6 with gap-zero the cropped area leaves out what is not known'] = ([(F, '(match gap with Known -> is_known (value_at m p) | Zero -> true)', '(match gap with Known -> is_known (value_at m p) | Zero -> is_known (value_at m p))'), (C, 'match gap with Zero -> true |', 'match gap with Zero -> land_cover (value_of m p) |')],
    'intensity 0 1 gap-zero degrees 1000000 '+sq+mp('8 8')+mp('8 0'))
d['d7 the cropped area is that of the year alone'] = ([(F, '&& ever_crop maps p\n', '&& is_crop (value_at m p)\n'), (C, 'if used gap m p && 0Z < crop_years maps p then plus p', 'if used gap m p && 0Z < crops_in (value_of m p) then plus p'),
    (C, 'is_known_def v; land_cover_def v;', 'is_crop_def v; is_known_def v; land_cover_def v;'), (C, 'if used gap m p && 0Z < crop_years maps p then begin', 'if used gap m p && 0Z < crops_in v then begin')],
    'intensity 0 1 gap-known degrees 1000000 '+sq+mp('8 8')+mp('8 6'))
d['d8 the intensity is over the known area'] = ([(F, 'if crop.n = 0Z then 0Z else nearest (ratio 10_000Z (season_area m l) crop)', 'if crop.n = 0Z then 0Z else nearest (ratio 10_000Z (season_area m l) (match gap with Known -> known | Zero -> crop))'),
    (C, 'if crop.n = 0Z then c.intensity = 0Z else is_mean c.intensity 10_000Z (season_sum m l) crop', 'if crop.n = 0Z then c.intensity = 0Z else is_mean c.intensity 10_000Z (season_sum m l) (match gap with Known -> known | Zero -> crop)'),
    (C, '&& below k t && below e t && below s (times_of 3Z e)} =', '&& below k t && below e t && below s (times_of 3Z e) && below s (times_of 3Z k)} ='.replace('&& below s (times_of 3Z k)', '&& (match gap with Known -> below s (times_of 3Z k) | Zero -> true)')),
    (C, '    if used gap m p && 0Z < crop_years maps p then begin add', '    (match gap with Known -> if land_cover v then three y k s (crops_in v) else () | Zero -> ());\n    if used gap m p && 0Z < crop_years maps p then begin add'),
    (C, """    let q = nearest (ratio 10_000Z s' e') in
    Weigh.mean_says 10_000Z s' e'; is_mean_def q 10_000Z s' e'; is_mean_def q 10_000Z s e;
    times_of_def 0Z e; below_def (times_of 0Z e) s; sign s.n e.d; mean_between q 10_000Z s e 0Z 3Z""", """    if 0Z < k.n then begin
    let e = (match gap with Known -> k | Zero -> e) in let e' = (match gap with Known -> k' | Zero -> e') in
    let q = nearest (ratio 10_000Z s' e') in
    Weigh.mean_says 10_000Z s' e'; is_mean_def q 10_000Z s' e'; is_mean_def q 10_000Z s e;
    times_of_def 0Z e; below_def (times_of 0Z e) s; sign s.n e.d; mean_between q 10_000Z s e 0Z 3Z
    end else ()"""),
    ],
    'intensity 0 1 gap-known degrees 1000000 '+sq+mp('10 6'))
d['d9 a value of 0 is missing'] = ([(F, "if 0Z <= value_at r p then plus", "if 0Z < value_at r p then plus"), (F, 'if 0Z <= v then plus { n = p.inside_it.n * v', 'if 0Z < v then plus { n = p.inside_it.n * v'),
    (M, 're:if value_of m p < 0Z then', 'if value_of m p <= 0Z then'), (M, 'if v < 0Z then skip_below', 'if v <= 0Z then skip_below')], 'mean 0 1 degrees 1000000 '+sq+mp('0 4'))
d['d10 alluvium is 2 and hard rock is 1'] = ([(F, 'if k.k_is = alluvium then 1Z else 2Z', 'if k.k_is = alluvium then 2Z else 1Z'), (A, '(if k = alluvium then 1Z else 2Z)', '(if k = alluvium then 2Z else 1Z)')], 'rocks 14 by-rock degrees 1000000 '+pl(14, 0, 60)+sq)
d['d11 of a tie the higher key is first'] = ([(F, '&& a.of_key < b.of_key)', '&& b.of_key < a.of_key)'), (R, 'b.n * a.d = a.n * b.d && k < j)', 'b.n * a.d = a.n * b.d && j < k)')], 'largest 0 1 degrees 1000000 '+pl(1, 0, 50)+pl(2, 50, 100)+sq)
d['d12 cropped share over the known area'] = ([(F, 'crop_share = share crop whole;', 'crop_share = share crop (match gap with Known -> known | Zero -> whole);'),
    (C, 'is_share c.crop_share crop whole &&', 'is_share c.crop_share crop (match gap with Known -> known | Zero -> whole) &&'), (C, '&& below k t && below e t &&', '&& below k t && below e t && (match gap with Known -> below e k | Zero -> true) &&'),
    (C, 'begin add_below y y e t; three', 'begin add_below y y e t; (match gap with Known -> if land_cover v then add_below y y e k else () | Zero -> ()); three'), (C, '      skip_below y e t;\n', '      skip_below y e t; (match gap with Known -> if land_cover v then skip_below y e k else () | Zero -> ());\n'),
    (C, 'nothing 3Z; let z = zero () in below_def z z', 'nothing 3Z; let z = { n = 0Z; d = 1Z } in below_def z z; let z = zero () in below_def z z'),
    (C, "  if e'.n = 0Z then () else begin", "  (if 0Z < k.n then (match gap with Known -> below_def e k; share_says e' k'; is_share_def (share e' k') e' k'; is_share_def (share e' k') e k; share_range (share e' k') e k | Zero -> ()) else ());\n  if e'.n = 0Z then () else begin")],
    'intensity 0 1 gap-known degrees 1000000 '+sq+mp('8 0'))
d['d13 a form feed is a blank for the reader and in words'] = ([('text.ml', 'c = 32 || c = 10 || c = 9 || c = 13 ', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 12 '), ('words.ml', 're:\\(9 <= c && c <= 10\\) \\|\\| c = 13', '(9 <= c && c <= 10) || c = 13 || c = 12')], 'shares\x0csteps 1000000 '+sq)
d['d14 the yield over the known part is that of the largest polygon'] = ([(F, 'then Some (nearest (ratio 100Z sum (total m.each))) else None', 'then Some (match first m.each with None -> 0Z | Some f -> 100Z * number_at f.it.of_key layer) else None'),
    (W, 'is_mean q 100Z sum (total m.each) && 100Z', '(match first m.each with None -> true | Some f -> q = 100Z * number_at f.it.of_key layer) && 100Z'),
    (W, 'let[@def] yield_says (known', '''let rec (placed_in @ total) (layer : polygon list) (l : {l : met list | placed 0Z 1Z layer l}) (k : t) (a : {a : fraction | has k a l}) : {u : unit | 1Z <= k && 0Z <= number_at k layer} =
  placed_def 0Z 1Z layer l; has_def k a l; match l with [] -> () | m :: later -> if m.of_key = k && m.amount.n = a.n && m.amount.d = a.d then () else placed_in layer later k a
let[@def] yield_says (known'''),
    (W, '    (if t.n = 0Z then () else ());\n', '    first_says m.each; (match first m.each with None -> total_def []; zero_def () | Some f -> top_says_def m.each f.it.of_key f.it.amount f.tie; placed_in layer m.each f.it.of_key f.it.amount; number_between layer f.it.of_key);\n')],
    'yield 1 2 degrees 1000000 '+pl(300, 0, 60)+pl(200, 60, 100)+sq)
d['d15 the height of a pixel is read before its width'] = ([('text.ml', '| [left; top; wide; high; rows; columns; per] ->', '| [left; top; high; wide; rows; columns; per] ->'), ('grammar.ml', 're:g\\.left; g\\.top; g\\.wide; g\\.high;', 'g.left; g.top; g.high; g.wide;')], 'mean 0 1 degrees 1000000 '+sq+mp('1 3'))
d['d16 by polygon the area beside the dominant rock is that of the one polygon'] = ([(F, 'type main = { k_is : t; k_tie : bool }', 'type main = { k_is : t; k_tie : bool; k_area : fraction }'), (F, 'Some { k_is = f.it.of_key; k_tie = f.tie }', 'Some { k_is = f.it.of_key; k_tie = f.tie; k_area = amount_of f.it.of_key m.each }'),
    (F, 'Some { k_is = number_at f.it.of_key layer; k_tie = f.tie }', 'Some { k_is = number_at f.it.of_key layer; k_tie = f.tie; k_area = f.it.amount }'), (F, 'amount = amount_of k.k_is m.each }', 'amount = k.k_area }'),
    (A, 'let[@def] rec top_number (layer : polygon list) (all : met list) (key : t) (tie : bool) (part : met list) : bool =', 'let[@def] rec top_number (s : surface) (w : fraction) (x : line) (layer : polygon list) (all : met list) (key : t) (tie : bool) (part : met list) : bool ='),
    (A, 'number_at m.of_key layer = key) || top_number layer', 'number_at m.of_key layer = key && line_is s w key m.amount x) || top_number s w x layer'),
    (A, '(if k = alluvium then 1Z else 2Z) && line_is s m.whole k (find k m.each) x.rock\n', '(if k = alluvium then 1Z else 2Z)\n'),
    (A, 'top_says m.each k (find k m.each) x.rock_tie | Polygon -> top_number layer', 'top_says m.each k (find k m.each) x.rock_tie && line_is s m.whole k (find k m.each) x.rock | Polygon -> top_number s m.whole x.rock layer'),
    (A, 'let rec (number_top @ total) (layer', 'let rec (number_top @ total) (s : surface) (w : fraction) (x : line) (layer'),
    (A, '(m : {m : met | top_says all m.of_key m.amount tie}) (part', '(m : {m : met | top_says all m.of_key m.amount tie && line_is s w (number_at m.of_key layer) m.amount x}) (part'),
    (A, '{u : unit | top_number layer all', '{u : unit | top_number s w x layer all'), (A, '; top_number_def layer all (number_at', '; top_number_def s w x layer all (number_at'),
    (A, '  | x :: later -> if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then top_same m.of_key m.amount x.amount tie all else number_top layer', '  | y :: later -> if y.of_key = m.of_key && y.amount.n = m.amount.n && y.amount.d = m.amount.d then begin top_same m.of_key m.amount y.amount tie all; line_same s w (number_at m.of_key layer) m.amount y.amount x end else number_top s w x layer'),
    (A, 'number_top layer single.each f.tie f.it single.each; say (number_at f.it.of_key layer))', '''inside_within single.whole single.each f.it; let j = { of_key = number_at f.it.of_key layer; amount = f.it.amount } in line_any s m.whole j; line_of_def s m.whole j;
       number_top s m.whole (line_of s m.whole j) layer single.each f.tie f.it single.each)'''),
    (A, '(single : {m : measure | sound m && 0Z < m.whole.n}) :\n    {u : unit | rocks_say', '(single : {x : measure | sound x && 0Z < x.whole.n && x.whole.n = m.whole.n && x.whole.d = m.whole.d}) :\n    {u : unit | rocks_say'),
    (P, 're:top_number layer all key tie', 'top_number s w x layer all key tie'), (P, 'top_number_def layer all key tie part;', 'top_number_def s w x layer all key tie part;'),
    (P, 'let rec (rock_on_top_is @ total) (layer', 'let rec (rock_on_top_is @ total) (s : surface) (w : fraction) (x : line) (layer'), (P, 'end else rock_on_top_is layer', 'end else rock_on_top_is s w x layer'), (P, 'rock_on_top_is layer single.each k', 'rock_on_top_is s m.whole x.rock layer single.each k'),
    (P, 'if top_says all m.of_key m.amount tie && number_at m.of_key layer = key then begin', 'if top_says all m.of_key m.amount tie && number_at m.of_key layer = key && line_is s w key m.amount x then begin'),
    ],
    'rocks 14 by-polygon degrees 1000000 '+pl(2, 0, 50)+pl(2, 50, 60)+pl(14, 60, 100)+sq)
d['d17 a place in two parts of a shape is out'] = ([(S, 'part_edges part p (edges (part + step) step later rest)', 'part_edges part p (edges part step later rest)'), ('lean/Points.lean', 'Prop := ∃ part ∈ parts, InPart p part', 'Prop := Odd (parts.countP (InPart p))')], None)
d['d18 the ellipsoid is GRS 80'] = ([('../ground/ground_spec.ml', '(u : unit) = 298_257_223_563Z', '(u : unit) = 298_257_222_101Z'), ('../ground/lean/Ground.lean', ': ℝ := 1 / 298.257223563', ': ℝ := 1 / 298.257222101')], 'GRS')
d['d19 a polygon without a key covers'] = ([(S, 'if p.key <= 0Z || apart b', 'if p.key < 0Z || apart b'), (S, "    if 0Z < amount.n then { of_key = k; amount } :: rest else rest", "    if 0Z < amount.n && 0Z < k then { of_key = k; amount } :: rest else rest"), ('lean/Layer.lean', '{p | ∃ q ∈ layer, 0 < q.key ∧ p', '{p | ∃ q ∈ layer, 0 ≤ q.key ∧ p')], None)
d['d20 the rows of a map go from south to north'] = ([(F, 'item_at p.column (row_at p.row r.values)', 'item_at p.column (row_at (r.of_grid.rows - 1Z - p.row) r.values)'), (M, 'at (p.row * m.of_grid.columns + p.column) (flat m.values)', 'at ((m.of_grid.rows - 1Z - p.row) * m.of_grid.columns + p.column) (flat m.values)'),
    (M, 'm.of_grid.columns m.values p.row p.column', 'm.of_grid.columns m.values (m.of_grid.rows - 1Z - p.row) p.column'), (M, 'at_between none (flat m.values) (p.row *', 'at_between none (flat m.values) ((m.of_grid.rows - 1Z - p.row) *'),
    (P, 'sign p.row c; grow (p.row + 1Z) m.of_grid.rows c;', 'let r = m.of_grid.rows - 1Z - p.row in sign r c; grow (r + 1Z) m.of_grid.rows c;'), (P, '(p.row + 1Z) * c = p.row * c + c', '(r + 1Z) * c = r * c + c'), (P, 'at_all v (flat m.values) (p.row * c', 'at_all v (flat m.values) (r * c')],
    'mean 0 1 degrees 1000000 shape part ring 0 500000 1000000 500000 1000000 1000000 0 1000000'+mp('1 1', '3 3'))

def change(name, edits):
    to = work/name.split()[0]; shutil.rmtree(to, ignore_errors=True); n = to/'native'
    for x in ('overlaps', 'ground', 'areas', 'lean'): shutil.copytree(nat/x, n/x, ignore=shutil.ignore_patterns('*.o', '*.cm*', '__pycache__'))
    os.symlink(root/'.tools', to/'.tools'); shutil.copytree(root/'reference', to/'reference')
    for f, old, new in edits:
        p = n/'overlaps'/f; t = p.read_text()
        if old == new: continue
        if old.startswith('re:'): t, k = re.subn(old[3:], lambda _: new, t); assert k, (name, f, old)
        else: assert t.count(old) >= 1, (name, f, old); assert t.count(old) == 1 or name[:3] in ('d1 ',), (name, f, old, t.count(old)); t = t.replace(old, new)
        p.write_text(t)
    return to
def vox(to):
    n = to/'native'; out = n/'build/overlaps_proof/vox'; out.mkdir(parents=True); order = (n/'overlaps/order.txt').read_text().split()
    shutil.copy(n/'ground/ground_spec.ml', out)
    for m in order+['run', 'edges']:
        if m != 'ground_spec': shutil.copy(n/f'overlaps/{m}.ml', out)
    x = str(n/'areas/voxc'); go = lambda *a: subprocess.run([x, '-O3', *a], cwd=out, env=env, capture_output=True, text=True)
    for m in order:
        r = go('-w', '-222', '-smt-timeout', '20000', '-c', f'{m}.ml')
        if r.returncode: return f'{m}: '+(r.stderr+r.stdout)
    for m in ('run', 'edges'):
        r = go(*[f'{o}.cmx' for o in order], f'{m}.ml', '-o', f'../{m}')
        if r.returncode: return f'{m}: '+r.stderr
def lean(to):
    n = to/'native'; s = importlib.util.spec_from_file_location('check', nat/'overlaps/lean/check.py'); k = importlib.util.module_from_spec(s); s.loader.exec_module(k)
    k.ground = n/'ground'; k.here = n/'overlaps/lean'
    return k.everything(to/'lean', spec=n/'overlaps/area_spec.ml')
def out_of(program, input):
    two = isinstance(input, tuple); t = work/f'input{os.getpid()}.txt'; t.write_text(input[1] if two else input)
    r = subprocess.run([program, t] + [work/'nothing-there']*two, capture_output=True, text=True); return (r.stdout.strip().replace('\n', '; ') or f'exit {r.returncode}')[:400]
if __name__ == '__main__':
    work.mkdir(exist_ok=True)
    for name, (edits, input) in [*c.items(), *d.items()]:
        if names and name.split()[0] not in names: continue
        to = change(name, edits); wrong = vox(to); print(f'== {name}\n   Vox:', 'accepts' if not wrong else 'rejects: '+' '.join(wrong.split())[:int(os.environ.get('LONG', 330))], flush=True)
        if wrong: continue
        if any(f == S or 'lean' in f or 'ground' in f for f, _, _ in edits):
            w = lean(to); print('   Lean:', 'accepts' if not w else 'rejects: '+' '.join(w.split())[:330], flush=True)
            if w: continue
        b = to/'native/build/overlaps_proof'; e = subprocess.run([b/'edges'], capture_output=True, text=True); print('   edges.ml:', e.stdout.strip().split('\n')[-1], *re.findall('^example ([^:]*):', e.stdout, re.M)[:5], sep=' | ')
        r = subprocess.run(['bash', to/'native/overlaps/runner.sh', b/'run'], capture_output=True, text=True); print('   runner.sh:', 'passes' if r.returncode == 0 else 'catches '+r.stdout.strip())
        a = subprocess.run([sys.executable, to/'native/overlaps/against_reference.py', '1', '100'], capture_output=True, text=True, env=env); print('   reference:', (a.stdout or a.stderr).split(';')[0][:200], flush=True)
        if input and input != 'GRS': print('   input:', re.sub(' {9,}', ' ... ', input[1] if isinstance(input, tuple) else input)[:300], '\n   wrong:', out_of(b/'run', input), '\n   right:', out_of(nat/'build/overlaps_proof/run', input), flush=True)
