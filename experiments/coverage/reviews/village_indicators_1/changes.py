#!/usr/bin/env python3
"""The 60 changes, written before breaks.py, README.md and build.sh were opened (each is a list of file, old text, new text).
changes.py apply N FOLDER   makes change N in a copy of native/village_indicators.   changes.py list"""
import pathlib, sys
M = -10**12
R, Q, C, P, T = 'rule_spec.ml', 'question_spec.ml', 'cell_spec.ml', 'plain.ml', 'text_spec.ml'
I, H, RUN = 'index.ml', 'heart_laws.ml', 'run.ml'
X = []
def ch(kind, what, patches, inp='', wrong='', right=''): X.append((len(X) + 1, kind, what, patches, inp, wrong, right))
# ---------------------------------------------------------------- (a) program and definition, not plain.ml
a = lambda *x: ch('a', *x)
a('a large animal weighs 4', [(R, '(3Z * num l + num s)', '(4Z * num l + num s)')])
a('0 is a village', [(R, 'if v < 1Z then villages rest else', 'if v < 0Z then villages rest else')])
a('a village that comes twice counts twice', [(R, 'v :: without v (villages rest)', 'v :: villages rest')])
a('first: k is always 1', [(R, 'counted f (one_if (f.reason = 0Z)) (length r) rest', 'counted f 1Z (length r) rest')])
a('a missing list has reason 5', [(R, 'counted (none list.why) 0Z 0Z rest', 'counted (none 5Z) 0Z 0Z rest')])
a('the last missing one gives the reason', [(C, '| why :: rest -> if why <> 0Z then why else first_reason rest', '| why :: rest -> let later = first_reason rest in if later <> 0Z then later else why')])
a('an empty layer counts as absent', [(R, 'Lines l -> (match l with [] -> true | _ -> some_full l)', 'Lines l -> some_full l')])
a('sectors without watershed W', [(R, 'if 1Z <= x.key && x.key <= w then x :: inside', 'if 1Z <= x.key && x.key < w then x :: inside')])
a('sectors count lines outside the tehsil', [(R, '(sectors there (inside w l) 1Z s)', '(sectors there l 1Z s)'), (I, 'let here = inside w l in', 'let here = l in')])
a('the flag needs two', [(R, 'one_if (1Z <= n)', 'one_if (2Z <= n)'), (I, 'one_if (1Z <= n)', 'one_if (2Z <= n)')])
a('a half goes down', [(C, '(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)')])
a('height against the rounded mean', [(R, '(nearest (num x.mean * d - b) d)', '(num x.mean - nearest b d)')])
a('a place names the area first', [(R, '[ x.mean; x.area ]', '[ x.area; x.mean ]')])
a('relief names lo first', [(R, 'figure_if [ x.hi; x.lo ]', 'figure_if [ x.lo; x.hi ]')])
a('a flat watershed has no relief', [(R, '(num x.lo <= num x.hi)', '(num x.lo < num x.hi)')])
a('a village of two counts each time it stands in ours', [(R, 'one_if (not (is_in v rest) && has_two (gps_of v l))', 'one_if (has_two (gps_of v l))'), (I, 'one_if (not (member r.set v) && has_two', 'one_if (has_two')])
a('rows without a panchayat stand first', [(R, 'else if s.at.gp = m () then true else if r.at.gp = m () then false else', 'else if s.at.gp = m () then false else if r.at.gp = m () then true else')])
a('a blank beside a known value is left out', [(C, 'if x.key = key then field x.fields j :: found key j rest else', 'if x.key = key && not (same_value (field x.fields j) Blank) then field x.fields j :: found key j rest else')])
a('Size before Argument in section 3', [(Q, 'all_from_to 1Z v.w v.asked) then 11Z', 'all_from_to 1Z v.w v.asked) && v.w <= 100_000Z then 11Z')])
a('animals are not looked at for Range', [(Q, ' && layer_right Animals v.animals', '')])
# ---------------------------------------------------------------- (b) alike everywhere
b = lambda *x: ch('b', *x)
b('lines without a sector count from outside the tehsil too', [(R, 'if 1Z <= x.key && x.key <= w then x :: inside', 'if (1Z <= x.key && x.key <= w) || same_value (field x.fields 1Z) Blank then x :: inside'),
  (P, 'outside 1Z (number_at l p) w || number_at l (p + 2Z) <> s', '(outside 1Z (number_at l p) w && s <> gone ()) || number_at l (p + 2Z) <> s')],
  '4 1 1 1 1 9 1 -1000000000000', '0 0 0 0 0 0 0 1 0', '0 0 0 0 0 0 0 0 0')
b('the key of a line whose list is missing has no range', [(Q, 'not x.odd && 1Z <= x.key && values_right', 'not x.odd && (1Z <= x.key || (match sort with Lists -> (match x.fields with [ Blank ] -> true | _ -> false) | _ -> false)) && values_right'),
  (P, '(number_at l p <= 0Z || some_odd_word l p (behind_line l p f)', '((number_at l p <= 0Z && not (which = 1Z && number_at l (p + 1Z) = gone ())) || some_odd_word l p (behind_line l p f)')],
  '3 0 0 0 1 1 1 1 1 0 -1000000000000 0 0 0', '0 ' + ' '.join([f'{M} 2 0 0'] * 4), '13')
b('the key of a feature that is not full has no range', [(Q, 'not x.odd && 1Z <= x.key && values_right', 'not x.odd && (1Z <= x.key || (match sort with Kinds _ -> same_value (field x.fields 0Z) (Num 0Z) | _ -> false)) && values_right'),
  (P, '(number_at l p <= 0Z || some_odd_word l p (behind_line l p f)', '((number_at l p <= 0Z && not (which = 5Z && number_at l (p + 1Z) = 0Z)) || some_odd_word l p (behind_line l p f)')],
  '4 0 1 1 1 0 0 -1000000000000', f'0 {M} 1 {M} 1 {M} 1', '13')
b('a layer may have 20,000,000 lines', [(Q, 'how_many l <= 10_000_000Z && lines_short l', 'how_many l <= 20_000_000Z && lines_short l'), (P, '10_000_001Z <= number_at l (p + 1Z)', '20_000_001Z <= number_at l (p + 1Z)')],
  '5 0 0 1 1 10000001 and 10,000,001 times 1 5 6 7, 0', '0 7 0 1 1 1 0 0 0', '12')
b('our list may have 9,000,000 villages', [(Q, '10_000_000Z < length p.ours', '9_000_000Z < length p.ours'), (P, '10_000_001Z <= v 1Z', '9_000_001Z <= v 1Z')],
  '6 9000001, that many times 1, 0', '12', f'0 0 0 3 1 {M}')
b('a list that begins with no village has no limit', [(Q, 'Entries l -> length l <= 1_000Z', 'Entries l -> length l <= 1_000Z || (match l with [] -> true | v :: _ -> v < 1Z)'),
  (P, '(1_000Z < number_at l (p + 1Z) || some_long', '((1_000Z < number_at l (p + 1Z) && 1Z <= number_at l (p + 2Z)) || some_long')],
  '3 0 0 0 1 1 1 1 1 1 1001, 1,001 times 0, 0 0 0', '0 ' + ' '.join([f'{M} 5 0 0'] * 4), '12')
b('without lists the other layers have no range', [(Q, 'else if not (layer_right Lists v.lists && layer_right Distances', 'else if (match v.lists with Absent -> false | Lines _ -> true) && not (layer_right Lists v.lists && layer_right Distances'),
  (P, 'why = 13Z && (bad_layer l (lists_from l) (-1Z) 1Z 0Z', 'why = 13Z && v (lists_from l) <> 0Z && (bad_layer l (lists_from l) (-1Z) 1Z 0Z')],
  '3 0 0 0 1 1 1 0 1 1 1 -1 0 0 0 0 0', '0 ' + ' '.join([f'{M} 1 0 0'] * 4), '13')
b('a share of 3,333 is given as 3,334', [(R, 'in figure [ g ] (num g))', 'in figure [ g ] (if num g = 3_333Z then 3_334Z else num g))'), (P, '  else a\n(* [v] stands', '  else if a = 3_333Z then 3_334Z else a\n(* [v] stands')],
  '3 0 0 0 1 1 1 1 1 1 1 7 0 0 1 1 7 3333', f'0 {M} 1 0 1 {M} 1 0 1 {M} 1 0 1 3334 0 1 1', f'0 {M} 1 0 1 {M} 1 0 1 {M} 1 0 1 3333 0 1 1')
b('relief is 0 when hi is below lo', [(R, '(num x.lo <= num x.hi) (num x.hi - num x.lo)', 'true (if num x.lo <= num x.hi then num x.hi - num x.lo else 0Z)'), (P, '(or_else (why x 0Z) (if hi < lo then 5Z else 0Z))) (hi - lo)\n    &&', '(why x 0Z)) (if hi < lo then 0Z else hi - lo)\n    &&'),
  ('unique_laws.ml', '(or_else (why x 0Z) (if hi < lo then 5Z else 0Z))) (hi - lo)', '(why x 0Z)) (if hi < lo then 0Z else hi - lo)'),
  (H, 'else if num x.hi < num x.lo then 5Z else 0Z', 'else 0Z'), (H, 'let ok = num y.lo <= num y.hi in let rise = num y.hi - num y.lo in', 'let ok = true in let rise = (if num y.lo <= num y.hi then num y.hi - num y.lo else 0Z) in')],
  '5 0 0 1 1 1 1 5 4 4 0', '0 4 0 1 1 0 0 0 0', f'0 4 0 1 1 {M} 5 0 0')
b('the divisor has the areas of places without a height too', [(R, '(if why_spot weigh x = 0Z then weight weigh x else 0Z) + weights', '(if why_spot weigh x = 0Z || (weigh = 1Z && x.area.why = 0Z) then weight weigh x else 0Z) + weights'),
  (P, 'sum_weights l (v + 1Z) w + (if place_why l v = 0Z then', 'sum_weights l (v + 1Z) w + (if place_why l v = 0Z || (by_area l && why (area_at l v) 0Z = 0Z) then')],
  'example 5.3', 'mean 572 m', 'mean 715 m')
b('a half goes away from 0', [(C, '(2Z * a + b) / (2Z * b)', 'if a < 0Z then 0Z - (b - 2Z * a) / (2Z * b) else (2Z * a + b) / (2Z * b)'),
  (P, '2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q', '(if p < 0Z then 2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q else 2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q)')],
  'example 5.5', 'relative -1', 'relative 0')
b('a place names the area first', [(R, '[ x.mean; x.area ]', '[ x.area; x.mean ]'), (P, 'or_else (why (heights_at l v) 2Z) (if by_area l then why (area_at l v) 0Z else 0Z)', 'or_else (if by_area l then why (area_at l v) 0Z else 0Z) (why (heights_at l v) 2Z)')],
  '5 0 1 1 1 0 1 1 1 -1000000000000', 'reason 4', 'reason 2')
b('an empty layer counts as absent', [(R, 'Lines l -> (match l with [] -> true | _ -> some_full l)', 'Lines l -> some_full l'), (P, 'else if 1Z <= number_at l 4Z && not', 'else if not')],
  '4 0 1 1 0', f'0 {M} 1 {M} 1 {M} 1', '0 0 0 0 0 0 0')
b('first: k is always 1', [(R, 'counted f (one_if (f.reason = 0Z)) (length r) rest', 'counted f 1Z (length r) rest'), (P, 'out a (o + 2Z) = (if village_why what z = 0Z then 1Z else 0Z)', 'out a (o + 2Z) = 1Z'), (H, 'give f (one_if (f.reason = 0Z)) (length r)', 'give f 1Z (length r)')],
  'example 3.4', 'k 1', 'k 0')
b('only M counts as a village without a number', [(R, 'one_if (v < 1Z) + unnumbered rest', 'one_if (v = m ()) + unnumbered rest'), (P, '(if number_at l i < 1Z then 1Z else 0Z)\n[@@decreases if i < ours_end', '(if number_at l i = gone () then 1Z else 0Z)\n[@@decreases if i < ours_end')],
  'example 6.2', '1 without', '2 without')
b('only full lines of the tehsil make the layer present', [(R, 'let there = is_there layer in flags', 'let there = is_there layer && (match layer with Lines (_ :: _) -> (match inside w l with [] -> false | _ -> true) | _ -> true) in flags'), (I, 'let there = is_there layer in let here = inside w l in', 'let here = inside w l in let there = is_there layer && (match layer with Lines (_ :: _) -> (match here with [] -> false | _ -> true) | _ -> true) in'),
  (P, 'number_at l (p + 1Z) = 1Z || some_is_full', '(number_at l (p + 1Z) = 1Z && not (outside 1Z (number_at l p) (number_at l 2Z))) || some_is_full')],
  'example 4.6', 'M, no layer', '0')
b('rows without a panchayat stand first', [(R, 'else if s.at.gp = m () then true else if r.at.gp = m () then false else', 'else if s.at.gp = m () then false else if r.at.gp = m () then true else'), (P, 'r.g <> gone () && (s.g = gone () || r.g < s.g)', 's.g <> gone () && (r.g = gone () || r.g < s.g)')],
  'example 6.1', 'the rows of kind 3 first', 'last')
b('a village has to have three panchayats to be counted', [(R, 'let[@def] has_two (l : t list) : bool = match l with [] -> false | g :: rest -> some_unlike g rest', 'let[@def] has_two (l : t list) : bool = match l with [] -> false | g :: rest -> some_unlike g rest && 3Z <= length l'),
  (P, 'has_two_gps l (source_from l) v then', 'has_two_gps l (source_from l) v && 3Z <= gps_count l (source_from l) v then'), (P, 'let[@def] rec in_two (l', 'let[@def] rec gps_count (l : t option list) (i : t) (v : t) : t = if amount l <= i + 1Z then 0Z else gps_count l (i + 2Z) v + (if number_at l i = v && 1Z <= number_at l (i + 1Z) then 1Z else 0Z)\n[@@decreases if i < amount l then amount l - i else 0Z]\nlet[@def] rec in_two (l')],
  'example 6.3', '0', '1')
b('a plus may stand in front of a number', [(T, 'else digits_from 0Z w', 'else if c = 43 then (match later with [] -> None | _ -> digits_from 0Z later) else digits_from 0Z w'), ('scan.ml', '  else Wrong\n\nlet rec', '  else if c = 43 then (match f with Digits (v, _) -> Minus v | _ -> Wrong)\n  else Wrong\n\nlet rec')],
  '4 +0 1 0', f'0 {M} 1 {M} 1 {M} 1', '11')
b('animals name the small ones first', [(R, 'figure [ l; s ]', 'figure [ s; l ]'), (P, 'if what = 3Z then or_else (why y 0Z) (why y 1Z)', 'if what = 3Z then or_else (why y 1Z) (why y 0Z)'),
  (H, 'first_missing_def [ l; s ]; first_missing_def [ s ]; let x = 3Z * num l + num s in let why = first_missing [ l; s ] in figure_def [ l; s ] x;', 'first_missing_def [ s; l ]; first_missing_def [ l ]; let x = 3Z * num l + num s in let why = first_missing [ s; l ] in figure_def [ s; l ] x;'),
  (H, '(of_village 3Z of_ layer v).reason = (if c 0Z <> 0Z then c 0Z else c 1Z)', '(of_village 3Z of_ layer v).reason = (if c 1Z <> 0Z then c 1Z else c 0Z)'),
  (H, 'figure_def [ a; b ] (3Z * p + q)', 'figure_def [ b; a ] (3Z * p + q)'), (H, 'unless_is (first_missing [ a; b ])', 'unless_is (first_missing [ b; a ])'), (H, 'first_missing_def [ a; b ]; first_missing_def [ b ];', 'first_missing_def [ b; a ]; first_missing_def [ b ];')],
  'animals of a village with large differing and small blank', 'reason 4', 'reason 3')
# ---------------------------------------------------------------- the code alone
c = lambda *x: ch('code', *x)
c('tree.ml: keys up to 2 end at the top', [('tree.ml', 'if key <= 1 then here else if is_even key then get l', 'if key <= 2 then here else if is_even key then get l')])
c('tree.ml: larger keys go into the tree', [('tree.ml', 'Bigint.( <= ) v 1_000_000_000_000_000Z then (match', 'Bigint.( <= ) v 10_000_000_000_000_000Z then (match')])
c('index.ml: the rows are not sorted', [(I, 'told (Sort.quick all)', 'told all')])
c('sort.ml: two alike rows both stay', [('sort.ml', 'let more = merge r s in', 'let more = merge r b in')])
c('scan.ml: 11 stands between words', [('scan.ml', 'if c = 32 || c = 9 || c = 13 then begin', 'if c = 32 || c = 9 || c = 11 || c = 13 then begin')])
c('writing.ml: 10 is one digit', [('writing.ml', 'if n < 10 then 48', 'if n <= 10 then 48')])
c('program.ml: the character behind a line feed is lost', [('program.ml', 'Line (t, { from = e + 1 })', 'Line (t, { from = if e + 2 <= View.length s then e + 2 else e + 1 })')])
c('index.ml: groups from the layer of animals', [(I, '(of_villages_quick 4Z of_ (ghost_ people) p l)', '(of_villages_quick 4Z of_ (ghost_ people) a l)')])
c('run.ml: answers end at 250,000,000 characters', [(RUN, 'Buffer.output_buffer ch b;', 'output_string ch (Buffer.sub b 0 (min (Buffer.length b) 250_000_000));')], '84,000,000 empty lines', '250,000,000 bytes', '252,000,000 bytes')
c('run.ml: a file whose length is a multiple of 65,536 loses its last block', [(RUN, 'let b = lines s in', 'let n = String.length s in let s = if n > 0 && n mod 65536 = 0 then String.sub s 0 (n - 65536) else s in\n      let b = lines s in')], '65,536 line feeds', 'an empty file', '65,536 lines 2')
c('run.ml: only 250,000,000 characters are read', [(RUN, 'let b = lines s in', 'let s = if String.length s > 250_000_000 then String.sub s 0 250_000_000 else s in\n      let b = lines s in')], '260,000,000 line feeds', '250,000,000 lines', '260,000,000 lines')
c('run.ml: a last line of blanks without a line feed is no line', [(RUN, 'let b = lines s in', "let s = (match String.rindex_opt s '\\n' with Some i when i + 1 < String.length s && String.trim (String.sub s i (String.length s - i)) = \"\" -> String.sub s 0 (i + 1) | _ -> s) in\n      let b = lines s in")], '6 0 0, a line feed, a blank', '0 0 0', '0 0 0 and 2')
c('run.ml: - is standard input', [(RUN, 'In_channel.with_open_bin file In_channel.input_all in', '(if file = "-" then In_channel.input_all stdin else In_channel.with_open_bin file In_channel.input_all) in')])
c('run.ml: a full disk is not told', [(RUN, 'close_out ch;', 'close_out_noerr ch;')])
c('run.ml: any other words end with 3', [(RUN, 'say "village_indicators IN OUT"; exit 1', 'say "village_indicators IN OUT"; exit 3')])
c('run.ml: ends after 70,000,000 lines', [(RUN, 'let rec go (p', 'let n = ref 0 in\n  let rec go (p'), (RUN, 'Program.Line (t, later) -> List.iter', 'Program.Line (t, later) -> incr n; if !n <= 70_000_000 then List.iter')], '70,000,001 empty lines', '70,000,000 lines', '70,000,001 lines')
c('run.ml: an answer of more than 40,000,000 characters is cut', [(RUN, 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later', 'let k = ref 0 in List.iter (fun v -> incr k; if !k <= 40_000_000 || v = 10 then Buffer.add_char b (Char.chr v)) t; go later')], '6 2000000 and the numbers 1 to 2,000,000, 0', '40,000,001 characters', 'all rows')
c('run.ml: a full stack ends with 0', [(RUN, 'close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit (match why with Stack_overflow -> 0 | _ -> 3)')])
c('run.ml: OUT is added to', [(RUN, 'open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_append; Open_binary ] 0o666 out')])
c('run.ml: a signal that nobody reads ends the program', [(RUN, '  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', '')])

def apply(n, folder):
    folder = pathlib.Path(folder); _, kind, what, patches, *_ = X[n - 1]
    for f, old, new in patches:
        p = folder / f; s = p.read_text()
        if s.count(old) != 1: sys.exit(f'{n} {f}: the text stands {s.count(old)} times: {old[:90]}')
        p.write_text(s.replace(old, new))
if __name__ == '__main__':
    if sys.argv[1] == 'apply': apply(int(sys.argv[2]), sys.argv[3])
    else:
        for x in X: print(x[0], x[1], x[2])
