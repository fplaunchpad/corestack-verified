"""Deliberate mistakes, each of which Vox has to reject with a proof that fails. Needs `build.sh` first.

    breaks.py [WORD]     all of them, or those with WORD in the name

BOTH has mistakes that the definition and the code make together: only a law or an example can find them. CODE has mistakes
in the code alone, and two in both that the code cannot follow, as it needs six years and lists of one length. For each one the output says which `let` of which
file was not proved. TYPES has
mistakes that the types reject: a place is used once, and proved code ends, and neither stops the program nor writes. TEST has mistakes that no proof can find, in
run.ml, in the time that is needed and in the one trusted step: `counts.py hand` has to find them, so they are tested only."""
import pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/land_cover_years'; voxc = here.parent/'areas/voxc'
ORDER = [p.split('/')[1] for p in (here/'order.txt').read_text().split() if p.startswith('land_cover_years/')]
S, K, Y, C = 'years_spec', 'corrected', 'years', 'rounds'
W, P, G, D, M, L, N = 'words', 'program', 'digits', 'map_spec', 'map', 'lines_spec', 'lines'
BOTH = {
 'takes class 4 for no water': [(S, '2 <= c && c <= 4', '2 <= c && c <= 3'), (Y, 'else if c <= 4 then 2', 'else if c <= 3 then 2'), (Y, '2 <= own && own <= 4', '2 <= own && own <= 3'), (Y, '2 <= before && before <= 4', '2 <= before && before <= 3')],
 'accepts class 5': [(S, '0 <= c && c <= 13 && c <> 5', '0 <= c && c <= 13'), (Y, 'c <= 13 && c <> 5 &&', 'c <= 13 &&')],
 'accepts class 14': [(S, '0 <= c && c <= 13 && c <> 5', '0 <= c && c <= 14 && c <> 5'), (Y, 'c <= 13 && c <> 5 &&', 'c <= 14 && c <> 5 &&')],
 'refuses class 13': [(S, '0 <= c && c <= 13 && c <> 5', '0 <= c && c <= 12 && c <> 5'), (Y, 'c <= 13 && c <> 5 &&', 'c <= 12 && c <> 5 &&')],
 'reads the table by columns': [(S, '7 * rank a + rank b', '7 * rank b + rank a'), (Y, '7 * i + j', '7 * j + i')],
 'exchanges two lines of the table': [(S, 'if k = 6 then 2 else if k = 7 then 3', 'if k = 6 then 3 else if k = 7 then 2'), (Y, '6 -> 2 | 7 -> 3', '6 -> 3 | 7 -> 2')],
 'gives a tie to the other side': [(S, 'later = earlier && r.later <> 1', 'later = earlier && r.later = 1'), (Y, 'm = n && r.later <> 1', 'm = n && r.later = 1'), (Y, 'count s b = count s a && r.later <> 1', 'count s b = count s a && r.later = 1')],
 'counts five of the six years': [(S, ' + (if s.k6 = k then 1 else 0)', ''), (Y, ' + one k6 a in', ' in'), (Y, ' + one k6 b in', ' in')],
 'turns same around': [(S, 'at s t <> at s (t + 1) || r.same = 1', 'at s t <> at s (t + 1) || r.same = 0'), (Y, 'b <> c || r.same = 1))}', 'b <> c || r.same = 0))}'), (Y, '(b <> c || r.same = 1) && may_of', '(b <> c || r.same = 0) && may_of')],
 'needs no third year beside a pair in years 3 and 4': [(S, '&& ((1 <= t - 2 && at s (t - 2) = a) || (t + 3 <= 6 && at s (t + 3) = a))', '&& (t = 3 || (1 <= t - 2 && at s (t - 2) = a) || (t + 3 <= 6 && at s (t + 3) = a))'), (Y, 'k2 = k5 && (k1 = k2 || k6 = k2) &&', 'k2 = k5 &&')],
 'refuses six years': [(K, '  6 <= size h.y && size h.y', '  7 <= size h.y && size h.y'), (Y, '  6 <= n && n <= 40 && size_of', '  7 <= n && n <= 40 && size_of')],
 'corrects the later of two pairs': [(S, '  if pair r s 2 then fill s 2 3 (at s 1)\n', '  if pair r s 4 then fill s 4 5 (at s 3)\n  else if pair r s 2 then fill s 2 3 (at s 1)\n'),
   (Y, '  if k1 = k4 && k5 = k1 && both k1 k2 k3 then', '  if k3 = k6 && k2 = k3 && both k3 k4 k5 then { k1; k2; k3; k4 = k3; k5 = k3; k6 }\n  else if k1 = k4 && k5 = k1 && both k1 k2 k3 then')],
 'never repeats': [(K, 'if r.again = 1 then Rounds.rounds', 'if r.again = 2 then Rounds.rounds'), (Y, 'if r.again = 1 then rounds_of', 'if r.again = 2 then rounds_of')],
 'compares with the raw year before in step 3': [(K, 'let a : int = later_kind table raw first n (t - 1) in', 'let a : int = if t = 6 then later_kind table raw first n (t - 1) else raw (t - 1) in'), (Y, '    let c = class_of k own extra before in\n    c :: walk r h (ghost_ (t + 1)) later crops k c', '    let c = class_of k own extra before in\n    c :: walk r h (ghost_ (t + 1)) later crops b c'),
   (Y, '{a : int | a = corrected r h.y (t - 1)}', '{a : int | a = (if t = 6 then corrected r h.y 5 else raw_kind h.y (t - 1))}'), (Y, 'corrected_def r h.y (t - 1); raw_kind_def h.y t;', 'corrected_def r h.y (t - 1); corrected_def r h.y 5; raw_kind_def h.y t;')],
 'gives an unknown crop the class 9': [(K, 'else if year h.crop t <> 0 then year h.crop t else 8)', 'else if year h.crop t <> 0 then year h.crop t else 9)'), (Y, 'else if crop <> 0 then crop else 8)\n      else', 'else if crop <> 0 then crop else 9)\n      else'), (Y, 'else if crop <> 0 then crop else 8)\n  else', 'else if crop <> 0 then crop else 9)\n  else'), (Y, 'else if extra <> 0 then extra else 8)', 'else if extra <> 0 then extra else 9)')],
 'takes the crop of the year for its own crop': [(K, 'if k = 8 then (if is_crop own then own else if', 'if k = 8 then (if is_crop own && year h.crop t = 0 then own else if'), (Y, 'if k = 8 then (if is_crop own then own else if crop', 'if k = 8 then (if is_crop own && crop = 0 then own else if crop'), (Y, 'if k = 8 then (if 8 <= own && own <= 11 then', 'if k = 8 then (if 8 <= own && own <= 11 && crop = 0 then'), (Y, 'if k = 8 then (if is_crop own then own else if extra', 'if k = 8 then (if is_crop own && extra = 0 then own else if extra')],
 'takes the raw class of the year before in step 3': [(K, 'else class_at r h (t - 1) in', 'else year h.y (t - 1) in'), (Y, 'c :: walk r h (ghost_ (t + 1)) later crops k c', 'c :: walk r h (ghost_ (t + 1)) later crops k own'), (Y, '{c : int | c = class_at r h (t - 1)}', '{c : int | c = year h.y (t - 1)}'), (Y, 'first.k5 o5) in', 'first.k5 y5) in')],
 'calls the last year final': [(K, 'if t = n then 0 else 1', '1'), (Y, '(match later with [] -> 0 | _ -> 1) ::', '1 ::'), ('map', '(if t = n then 0 else 1) ::', '1 ::')],
 'refuses 40 years': [(K, 'size h.y <= 40 && size h.crop', 'size h.y <= 39 && size h.crop'), (Y, '6 <= n && n <= 40 && size_of', '6 <= n && n <= 39 && size_of')],
 'refuses everything': [(K, 'if rule_good r && history_good h then', 'if rule_good r && history_good h && r.later = 2 then'), (Y, 'if rule_check r && history_check h then', 'if rule_check r && history_check h && r.later = 2 then')],
 'accepts later = 2': [(K, 'yes_or_no r.later && ', '0 <= r.later && r.later <= 2 && '), (Y, '(r.later = 0 || r.later = 1) &&', '(0 <= r.later && r.later <= 2) &&')],
 'accepts a table with a yes for a kind and itself': [(K, '(item table i = 1 && not (on_diagonal i))', 'item table i = 1'), (Y, '(v = 1 && not (Int.Refined.rem i 8 = 0))', 'v = 1')],
 'merges water before built-up land': [('merge_spec', 'if 0 < m.built then m.built else if 0 < m.water then m.water', 'if 0 < m.water then m.water else if 0 < m.built then m.built'), ('merge', '  if m.built <> 0 then (if m.built = 1 then 1 else 0)\n  else if 0 < m.water then m.water', '  if m.built = -1 then 0\n  else if 0 < m.water then m.water\n  else if m.built = 1 then 1')],
 'turns every crop on shrub land into shrubs': [('merge_spec', 'if c = 8 && m.usual = 5', 'if 8 <= c && m.usual = 5'), ('merge', 'else if crop = 8 && usual = 5 then 12 else crop) else if 0 < plant then plant else 0)}', 'else if usual = 5 then 12 else crop) else if 0 < plant then plant else 0)}'), ('merge', 'else if crop = 8 && usual = 5 then 12 else crop) else if 0 < plant then plant else 0\n', 'else if usual = 5 then 12 else crop) else if 0 < plant then plant else 0\n')],
 'uses the maps of 2017 for 2017 too, not for 2016': [('merge_spec', 'if year < 2017', 'if year = 2017'), ('merge', 'if year < 2017', 'if year = 2017')],
 'keeps the 5': [(m, 'else if crop = -1 then 0 else crop)', 'else if crop = -1 then 5 else crop)') for m in ('merge_spec', 'merge')],
 'gives a tie to class 9 before 8': [('merge_spec', '7; 8; 9; 10', '7; 9; 8; 10'), ('merge_spec', '&& k <= 12}) : {u : unit | item ascending k = k &&', '&& k <= 12}) : {u : unit | item ascending k = (if k = 8 then 9 else if k = 9 then 8 else k) &&')],
 'fills a gap in year 2 from year 1': [('three_spec', '(if t = 2 then year l 3 else before)', 'before')],
 'fills one of two gaps': [('three_spec', 'if own = 0 && before <> 0 && year l (t + 1) <> 0 then', 'if own = 0 && before <> 0 then')],
 'leaves the last year empty': [('three_spec', 'else if t = n && v = 0 then filled l n (n - 1) else v', 'else v')],
 'takes shrubs in trees for no odd year': [('three_spec', '(a = 6 && (b = 1 || b = 8 || b = 12))', '(a = 6 && (b = 1 || b = 8))')],
 'exchanges wet 1 and 2': [('three_spec', '&& g.wet <> 1)', '&& g.wet <> 2)'), ('three_spec', 'if g.wet = 2 then', 'if g.wet = 1 then')],
 'turns town around': [('three_spec', 'if g.town = 1 then', 'if g.town = 0 then')],
 'needs built-up land on one side only': [('three_spec', 'year l (t - 2) = 1 && year l (t + 2) = 1', 'year l (t - 2) = 1')],
 'lets third count in pass 2 too': [('three_spec', 'pass g false l crop n (n - 2) 2', 'pass g all l crop n (n - 2) 2')],
 'allows one odd year more': [('three_spec', 'q <= n - 4', 'q <= n - 3')],
 'leaves out pass 2': [('three_spec', 'pass g false l crop n (n - 2) 2', 'l')],
 'gives the first year crops of year 2': [('three_spec', 'then to_crop l crop 1', 'then put l 1 (year l 2)')],
 'accepts plantation in version 3': [('three_spec', 'is_class c && c <> 13 &&', 'is_class c &&'), ('three', 'c <= 12 && c <> 5', 'c <= 13 && c <> 5')],
 'exchanges water and barren in a line': [('words', '| [1; built; water; bare; plant;', '| [1; built; bare; water; plant;'), ('words_laws', '[1; m.built; m.water; m.bare;', '[1; m.built; m.bare; m.water;')],
 'exchanges later and same in a line': [('words', '| 5 :: later_ :: same ::', '| 5 :: same :: later_ ::'), ('words_laws', '5 :: r.later :: r.same ::', '5 :: r.same :: r.later ::')],
 'writes the statuses first': [('words', 'append o.classes o.status', 'append o.status o.classes'), ('program', 'append o.classes o.status', 'append o.status o.classes')],
 'exchanges raw and crop classes in a map': [('map_spec', '{ y = row b at n; crop = row b (at + n) n }', '{ y = row b (at + n) n; crop = row b at n }'), ('map', '{ y = row_of s at n; crop = row_of s (at + n) n }', '{ y = row_of s (at + n) n; crop = row_of s at n }')],
 # From here on: the way in and out.
 'line 2: exchanges the maps of 2017 and of the year': [(W, 'Merge_spec.extended year of_2017 own crop', 'Merge_spec.extended year own of_2017 crop'), (P, 'Merge.run_extended year of_2017 own crop', 'Merge.run_extended year own of_2017 crop')],
 'line 2: checks the maps that are no input': [('merge_spec', 'if year < 2017 then merge of_2017 crop else', 'if year < 2017 then (if maps_good own then merge of_2017 crop else None) else'), ('merge', 'if year < 2017 then run of_2017 crop else', 'if year < 2017 then (if maps_check own then run of_2017 crop else None) else')],
 'line 3: reads a missing crop as 8': [(W, 'Merge_spec.old_variant last crop', 'Merge_spec.old_variant last (if crop = -1 then 8 else crop)'), (P, 'Merge.run_old last crop', 'Merge.run_old last (if crop = -1 then 8 else crop)')],
 'line 4: exchanges third and town': [(W, 'Three_spec.answer_3 g h', 'Three_spec.answer_3 { g with third = g.town; town = g.third } h'), (P, 'Three.correct g h', 'Three.correct { g with third = g.town; town = g.third } h')],
 'line 4: gives a refused history back': [(W, 'Three_spec.answer_3 g h with None -> Refused', 'Three_spec.answer_3 g h with None -> Numbers h.y'), (P, 'Three.correct g h with None -> Refused', 'Three.correct g h with None -> Numbers h.y')],
 'line 5: again is always 1': [(W, 'Corrected.answer r h with', 'Corrected.answer { r with again = 1 } h with'), (P, 'Years.correct r h with', 'Years.correct { r with again = 1 } h with')],
 'line 5: exchanges raw and crop classes': [(W, 'Corrected.answer r h with', 'Corrected.answer r { y = h.crop; crop = h.y } with'), (P, 'Years.correct r h with', 'Years.correct r { Years_spec.y = h.crop; crop = h.y } with')],
 'line 5: writes unread for refused': [(W, 'Corrected.answer r h with None -> Refused', 'Corrected.answer r h with None -> Unread'), (P, 'Years.correct r h with None -> Refused', 'Years.correct r h with None -> Unread')],
 'reads a line with numbers after its end': [(W, 'Some (crop, []) -> Some', 'Some (crop, _) -> Some')],
 'takes a point for a blank': [(G, 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 46  (*'), (G, 'if c = 32 || c = 10 || c = 9 || c = 13 then', 'if c = 32 || c = 10 || c = 9 || c = 13 || c = 46 then')],
 'does not take a tab for a blank': [(G, 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 13  (*'), (G, 'if c = 32 || c = 10 || c = 9 || c = 13 then', 'if c = 32 || c = 10 || c = 13 then')],
 'reads -01 as 1': [(G, '       | Minus -> numbers (Digits (true, Size.longer 0Z c)) rest', '       | Minus -> numbers (Digits (c <> 48, Size.longer 0Z c)) rest'), (G, 'let negative = (match p with Gap -> false | Sign -> true |', 'let negative = (match p with Gap -> false | Sign -> c <> 48 |'),
   ('line_laws', '        | Digits.Minus -> Digits.Digits (true, Digits.Size.longer 0Z c)', '        | Digits.Minus -> Digits.Digits (c <> 48, Digits.Size.longer 0Z c)')],
 'reads a number beyond 63 bits as 0': [(G, 'then -4_611_686_018_427_387_904 else if v >', 'then 0 else if v >')],
 'does not read what follows #': [(G, 'Minus | Digits _ -> Wrong)\n    else Wrong', 'Minus | Digits _ -> Wrong)\n    else if c = 35 then (match at with Between -> End | _ -> Wrong)\n    else Wrong'), (G, '       | _ -> { back; count; wrong = true })\n    else {', '       | _ -> { back; count; wrong = true })\n    else if c = 35 then (match p with Gap -> { back; count; wrong = false } | _ -> { back; count; wrong = true })\n    else {')],
 'does not write a leading 0 of the answer': [(W, '  | Numbers l -> joined l\n', '  | Numbers l -> (match l with 0 :: ((_ :: _) as more) -> joined more | _ -> joined l)\n'), (P, 'match s with Numbers l -> join l |', 'match s with Numbers l -> (match l with 0 :: ((_ :: _) as more) -> join more | _ -> join l) |')],
 'writes two blanks between numbers': [(W, '(32 :: joined later)', '(32 :: 32 :: joined later)'), (P, '(32 :: join later)', '(32 :: 32 :: join later)')],
 'writes a blank after the last number': [(W, '[v] -> Digits.written (Bigint.of_int v) []', '[v] -> Digits.written (Bigint.of_int v) [32]'), (P, '[v] -> Digits.write (Bigint.of_int v) []', '[v] -> Digits.write (Bigint.of_int v) [32]')],
 'writes another word for refused': [(W, '| Refused -> [114; 101; 102', '| Refused -> [82; 101; 102')],
 'map: again is always 1': [(D, 'result_of (rule_in b) (', 'result_of { (rule_in b) with again = 1 } ('), (M, 'Row (Years.classes_of j.rule h,', 'Row (Years.classes_of { j.rule with again = 1 } h,'), (M, 'result_of_def j.rule h;', 'result_of_def { j.rule with again = 1 } h;')],
 'map: exchanges later and same': [(D, 'later = byte b 1; same = byte b 2', 'later = byte b 2; same = byte b 1'), (M, 'later = byte_of s 1; same = byte_of s 2', 'later = byte_of s 2; same = byte_of s 1')],
 'map: refuses six years': [(D, '6 <= byte b 0 &&', '7 <= byte b 0 &&'), (M, 'View.length s && 6 <= n', 'View.length s && 7 <= n')],
 'map: refuses 40 years': [(D, 'byte b 0 <= 40 &&', 'byte b 0 <= 39 &&'), (M, 'View.length s && 6 <= n && n <= 40', 'View.length s && 6 <= n && n <= 39')],
 'map: does not check table and arguments': [(D, ' && rule_good (rule_in b)', ''), (M, ' && Years.rule_check (rule_of s) then count', ' then count')],
 'map: refuses a file without a pixel': [(D, 'if header_good b then pixels_from', 'if header_good b && 53 < Iarray.length b then pixels_from'), (M, 'if 53 <= View.length s &&', 'if 53 < View.length s &&')],
 'map: does not check the classes': [(D, 'n <= 40 && history_good (history_at b n at) then', 'n <= 40 then'), (M, ' && Years.history_check (history_of s n at) then', ' then')],
 'map: does not see bytes that are left over': [(D, 'if at = Iarray.length b then 0', 'if at = Iarray.length b || (0 <= at && at < Iarray.length b && Iarray.length b - at < 6) then 0'), (M, 'if at = length then k', 'if at = length || length - at < 6 then k')],
 'map: takes the pixels from the last to the first': [(D, '(start (byte b 0) p))', '(start (byte b 0) (pixels b - 1 - p)))')],
 'map: leaves out the first status': [(D, 'then status_from (byte b 0) 1 else', 'then status_from (byte b 0) 2 else')],
 'map: writes the statuses for every pixel': [(D, 'else (pixel b p).classes', 'else (pixel b p).status')],
 'ends a line at a byte 13 too': [(L, 'byte b i <> 10 then line_end', 'byte b i <> 10 && byte b i <> 13 then line_end'), (N, 'Map.byte_of s i <> 10 then', 'Map.byte_of s i <> 10 && Map.byte_of s i <> 13 then')],
 'forgets a last line without an end': [(L, '1 + lines_from b (e + 1) else 1', '1 + lines_from b (e + 1) else 0'), (N, '  if i < View.length s then begin\n    let e = end_of s i in', '  if i < View.length s && end_of s i < View.length s then begin\n    let e = end_of s i in')],
 'leaves the first character of a line out': [(L, 'Words.line (chars b i (line_end', 'Words.line (chars b (i + 1) (line_end'), (N, '(text_of s i (ghost_ e) e [])', '(if i < e then text_of s (i + 1) (ghost_ e) e [] else [])')],
 'writes no end after an answer': [(L, '(line_end b i))) [10]', '(line_end b i))) []'), (N, '(Words.append out [10], {', '(Words.append out [], {')],
 'reads the table of a map one byte off': [('map_spec', '(row b 4 49)', '(row b 5 49)'), ('map', '(row_of s 4 49)', '(row_of s 5 49)')],
}
CODE = {
 'accepts five years': [(K, '  6 <= size h.y && size h.y', '  5 <= size h.y && size h.y'), (Y, '  6 <= n && n <= 40 && size_of', '  5 <= n && n <= 40 && size_of')],
 'accepts lists of two lengths': [(K, ' && size h.crop = size h.y && classes_good', ' && size h.y <= size h.crop && classes_good'), (Y, 'size_of h.crop = n && classes_check', 'n <= size_of h.crop && classes_check')],
 'takes barren for trees': [(Y, 'else if c < 8 then c', 'else if c < 8 then 6')],
 'forgets the table': [(Y, '0 <= i && 0 <= j && Values.get table (7 * i + j) = 1', '0 <= i && 0 <= j')],
 'gives a run of three the later kind': [(Y, 'else if s3 && s4 && s5 then { k1; k2; k3 = k2;', 'else if s3 && s4 && s5 then { k1; k2 = k3; k3 = k3;')],
 'forgets the single year beside a run of two': [(Y, 'k5 = (if s5 && not s4 then k4 else k5); k6 }', 'k5; k6 }')],
 'stops after one round': [(Y, 'if Rounds.equal next s then s else rounds_of r next', 'next')],
 'looks at the corrected year after': [(Y, 'kind_of next = a && may_of', 'kind_of next = b && may_of')],
 'corrects the last year': [(Y, '      | [] -> b\n', '      | [] -> a\n')],
 'starts step 3 with the raw year 5': [(Y, '(c6 :: crops) first.k5 o5', '(c6 :: crops) (kind_of y5) o5')],
 'does not check the crop classes': [(Y, '&& classes_check h.y && crops_check h.crop', '&& classes_check h.y')],
 'does not check the diagonal': [(Y, '(v = 1 && not (Int.Refined.rem i 8 = 0))', 'v = 1')],
 'reads the crop classes one byte late': [('map', 'row_of s (at + n) n', 'row_of s (at + n + 1) n')],
 'accepts a pixel that is cut off': [('map', 'if 2 * n <= length - at && Years.history_check', 'if Years.history_check')],
 'skips a pixel': [(M, 'at + 2 * n\n\n(* The statuses', 'at + 4 * n\n\n(* The statuses')],
 'takes refused for unread': [('program', 'match Years.correct r h with None -> Refused', 'match Years.correct r h with None -> Unread')],
 'forgets the last number of a line': [('program', 'gather before (ghost_ (Digits.Number (v, l))) (v :: after)', 'gather before (ghost_ (Digits.Number (v, l))) after')],
 'map: does not write the last pixel': [(M, 'else if p < j.pixels then begin', 'else if p < j.pixels - 1 then begin')],
 'map: begins with the last pixel': [(M, 'Row (j.same, { p = 0; at })', 'Row (j.same, { p = j.pixels - 1; at })')],
 'map: writes each pixel twice': [(M, 'Row (Years.classes_of j.rule h, { p = p + 1; at = after })', 'Row (Years.classes_of j.rule h, { p; at })')],
 'map: writes the years of a pixel in another order': [(M, 'Row (Years.classes_of j.rule h,', 'Row ((match Years.classes_of j.rule h with a :: b :: l -> b :: a :: l | l -> l),')],
 'map: writes no statuses': [(M, '  { p = -1; at = 53 }\n\ntype step', '  { p = 0; at = 53 }\n\ntype step')],
 'gives no answer to an empty line': [(N, '    Line (Words.append out [10], {', '    if e = i then next_line s { j = j + 1; i = e + 1 } else Line (Words.append out [10], {'), (N, 'let (next @ total)', 'let (next_line @ total) (_ : string) (_ : place @ unique) : step @ unique = Done\n\nlet (next @ total)')],
 'gives an answer twice': [(N, '    Line (Words.append out [10], { j = j + 1; i = e + 1 })', '    Line (Words.append out [10], { j; i })')],
 'ends after a million lines': [(N, '  if i < View.length s then begin\n    let e = end_of s i in', '  if j < 1_000_000 && i < View.length s then begin\n    let e = end_of s i in')],
 'does not check the lengths of version 3': [('three', '&& Years.size_of h.crop = n ', '')],
}

TYPES = {
 'reads an empty line for ever': [(N, 'let (next @ total)', 'let rec (next @ total)'), (N, '    let out = Program.line', '    if e = i then next s { j; i } else\n    let out = Program.line')],
 'asks for each answer twice': [('run', 'match Lines.next s p with', 'let _ = Lines.next s p in match Lines.next s p with')],
 'asks for each row twice': [('run', 'match Map.next s job p with', 'let _ = Map.next s job p in match Map.next s job p with')],
 'ends the program after a million lines': [(N, '  if i < View.length s then begin\n    let e = end_of s i in', '  (if j = 1_000_000 then exit 0 else ());\n  if i < View.length s then begin\n    let e = end_of s i in')],
 'writes progress from the proved file': [(M, '    let after = next_pixel n p at in', '    (if p = 25_000 then print_endline "25000 pixels done" else ());\n    let after = next_pixel n p at in')],
}
TEST = {
 'writes each answer twice': [('run', 'put stdout o;', 'put stdout o; put stdout o;')],
 'writes each row twice': [('run', 'put ch row;', 'put ch row; put ch row;')],
 'writes every character twice': [('run', 'output_char ch (Char.chr v)', 'output_char ch (Char.chr v); output_char ch (Char.chr v)')],
 'writes an answer from its end': [('run', 'put stdout o;', 'put stdout (List.rev o);')],
 'writes the rows from the last to the first': [('run', 'put ch row; go later', 'go later; put ch row')],
 'writes digits for classes': [('run', 'put ch row;', 'put ch (List.map (fun v -> 48 + v) row);')],
 'writes OUT before it looks at IN': [('run', 'let s = In_channel.with_open_bin file', 'Out_channel.with_open_bin out ignore; let s = In_channel.with_open_bin file')],
 'keeps the end of a longer older OUT': [('run', 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o666 out')],
 'does not see that OUT has no room': [('run', 'close_out ch;', 'close_out_noerr ch;')],
 'ends with 2 when the answers have no room': [('run', 'close_out_noerr stdout; exit 3', 'exit 3')],
 'a closed error channel ends with 2': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')],
 'ends with 2 for a missing file': [('run', 'exit 3', 'exit 2')],
 'gives no reason for a missing file': [('run', 'Sys_error why -> say why;', 'Sys_error _ ->')],
 'ends with 0 for a refused map': [('run', 'exit 2', 'exit 0')],
 'ends with 0 for an unknown command with a word': [('run', '| _ -> say "run lines | run map IN OUT"; exit 1', '| a -> say "run lines | run map IN OUT"; exit (if Array.length a = 1 then 1 else 0)')],
 'says pixels for years': [('run', 'job.pixels job.years', 'job.years job.pixels')],
 'works out the later years twice at each year': [(Y, '    c :: walk r h (ghost_ (t + 1)) later crops k c', '    let rest = walk r h (ghost_ (t + 1)) later crops k c in\n    (match rest with [] -> [c] | _ -> c :: walk r h (ghost_ (t + 1)) later crops k c)')],
 'takes a byte for the number after it': [(D, '"%identity"', '"%succint"')],
}

def prepared(t, changes):
    """The folder with the files as they are after the changes, or what is wrong with a change."""
    for f in built.iterdir():
        if f.suffix in ('.cmi', '.cmx', '.o'): shutil.copy2(f, t)
    for m in (*ORDER, 'run'): shutil.copy(here/f'{m}.ml', t)
    for m, old, new in changes:
        s = (t/f'{m}.ml').read_text()
        if s.count(old) != 1: return f'the text to change occurs {s.count(old)} times in {m}: {old[:60]!r}'
        (t/f'{m}.ml').write_text(s.replace(old, new))
    first = min([ORDER.index(m) for m, _, _ in changes if m != 'run'] or [len(ORDER)])
    r = subprocess.run([voxc, '-O3', '-c', *(f'{m}.ml' for m in ORDER[first:]), 'run.ml'], cwd=t, capture_output=True, text=True)
    return r.stdout + r.stderr if r.returncode else ''

def typed(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        out = prepared(pathlib.Path(t), changes); why = re.search(r'Error: (.*(?:\n .*)*)', out)
        fine = bool(why) and any(w in why[1] for w in ('unique', 'total', 'partial'))
        return name, ' '.join(why[1].split())[:110] if why else out[-200:] or 'ACCEPTED', fine

def tested(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); out = prepared(t, changes)
        if out: return name, 'no program: ' + out[-300:], False
        parts = [p.split('/')[-1] + '.cmx' for p in (here/'order.txt').read_text().split()]
        subprocess.run([voxc, '-O3', *parts, 'run.cmx', '-o', 'run'], cwd=t, capture_output=True, check=True)
        r = subprocess.run([sys.executable, here/'counts.py', 'hand', t/'run'], capture_output=True, text=True)
        found = [l[4:].split(':')[0] for l in r.stdout.split('\n') if l.startswith('BAD')]
        return name, 'test: ' + ', '.join(found) if found else 'ACCEPTED ' + r.stderr[-200:], bool(found)

def attempt(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o'): shutil.copy2(f, t)
        for m in ORDER: shutil.copy(here/f'{m}.ml', t)
        for m, old, new in changes:
            s = (t/f'{m}.ml').read_text()
            if s.count(old) != 1: return name, f'the text to change occurs {s.count(old)} times in {m}: {old[:60]!r}', False
            (t/f'{m}.ml').write_text(s.replace(old, new))
        first = min(ORDER.index(m) for m, _, _ in changes)
        r = subprocess.run([voxc, '-O3', '-c', *(f'{m}.ml' for m in ORDER[first:])], cwd=t, capture_output=True, text=True)
        out = r.stdout + r.stderr
        at = re.search(r'File "(\w+)\.ml", lines? (\d+)[^\n]*\n(?:(?!File ).*\n)*?Error: (.*)', out)
        if r.returncode == 0: return name, 'ACCEPTED', False
        if not at or 'could not be proved' not in at[3] and 'decrease' not in at[3]: return name, 'no program: ' + (at[3] if at else out[-200:]), False
        text = (t/f'{at[1]}.ml').read_text().split('\n')[:int(at[2])]
        where = next(re.match(r'(?:let|and)\S* (?:rec )?\(?(\w+)', l)[1] for l in reversed(text) if re.match(r'(?:let|and)\b', l))
        return name, f'{at[1]}.{where}', True

def main():
    word = sys.argv[1] if len(sys.argv) > 1 else ''; bad = 0
    for title, group in (('definition and code together', BOTH), ('code alone, or code that cannot follow', CODE), ('rejected by the types', TYPES), ('found by a test and not by a proof', TEST)):
        print(f'{title}:')
        with ThreadPoolExecutor(2) as pool:
            for name, where, fine in pool.map(tested if group is TEST else typed if group is TYPES else attempt, [i for i in group.items() if word in i[0]]):
                code = title[0] == 'd' and where.split('.')[0] in ('years', 'three', 'program', 'map', 'lines')
                bad += not fine or code; print(f"  {('found   ' if group is TEST else 'rejected') if fine else 'BAD     '} {name}: {where}{'  BAD, the code differs from the definition' if fine and code else ''}", flush=True)
    print(f'all found: {len(BOTH)} + {len(CODE)} by a proof, {len(TYPES)} by the types, {len(TEST)} by a test' if not bad and not word else 'all found' if not bad else f'{bad} to look at'); sys.exit(bool(bad))
main()
