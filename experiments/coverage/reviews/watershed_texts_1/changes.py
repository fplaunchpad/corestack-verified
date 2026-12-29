"""60 changes, written before breaks.py, README, build.sh or the contract were opened.
changes.py FOLDER_COPY N applies change N to a copy of native/watershed_texts. `list` checks that all apply."""
import sys, pathlib, shutil
C = {}
def c(n, kind, where, what, *edits): C[n] = (kind, where, what, edits)
G='group_spec.ml'; GP='group_plain.ml'
# ---- (a) program and first statement; second left alone
c(1,'a',G,'edge swapped: at least means above',(G,'if edge = 0Z then c * k <= h * d else c * k < h * d','if edge = 1Z then c * k <= h * d else c * k < h * d'))
c(2,'a',G,'n counts only the known members',(G,'put (known (count l)) (put (known k)','put (known k) (put (known k)'))
c(3,'a','circle_spec.ml','search starts at 2^33, too small for a tiny area and a long perimeter',('circle_spec.ml','climb p a 0Z 17_179_869_184Z','climb p a 0Z 8_589_934_592Z'))
c(4,'a','side_spec.ml','longitudes wrap at the date line',('side_spec.ml','side x y px py\n','side x y (if 180_000_000_000Z < x - px then px + 360_000_000_000Z else px) py\n'))
c(5,'a','largest_spec.ml','cut is 1 also when the areas differ by one unit',('largest_spec.ml','g :: _ -> f.area = g.area)','g :: _ -> f.area - g.area <= 1Z)'))
c(6,'a','numbers_spec.ml','pi wrong from the 20th digit on',('numbers_spec.ml','pi_low (u : unit) = 314_159_265_358_979_323_846_264','pi_low (u : unit) = 314_159_265_358_979_323_946_264'),('numbers_spec.ml','pi_high (u : unit) = 314_159_265_358_979_323_846_264','pi_high (u : unit) = 314_159_265_358_979_323_946_264'))
c(7,'a','numbers_spec.ml','no doubt: the bound of the error is 0 (shared by both statements)',('numbers_spec.ml','weight * 10_000_000_000Z in','weight * 0Z in'))
c(8,'a','numbers_spec.ml','series cut after 10 terms (shared by both statements)',('numbers_spec.ml','let y1 = ten 21Z x y2 in','let y1 = 0Z in'))
c(9,'a','mix_spec.ml','of equal shares the last leads',('mix_spec.ml','later.share <= num c','later.share < num c'))
c(10,'a','parts_spec.ml','alert only from the rounded hectares on',('parts_spec.ml','one_if (holds op s limit)','one_if (holds op (if s < 1_000_000_000_000_000Z then s else limit) limit)'))
c(11,'a','parts_spec.ml','over also when the parts are just the whole',('parts_spec.ml','one_if (t < s)','one_if (t <= s)'))
c(12,'a','drought_spec.ml','ratio of years uses a year with a = -1',('drought_spec.ml','gap_in 3Z y = 0Z && 0Z < num y.a','gap_in 3Z y = 0Z && num y.a <> 0Z'))
c(13,'a','drought_spec.ml','first missing week: severe before moderate',('drought_spec.ml','if moderate.why <> 0Z then moderate.why else if severe.why <> 0Z then severe.why else missing_weeks rest','if severe.why <> 0Z then severe.why else if moderate.why <> 0Z then moderate.why else missing_weeks rest'))
c(14,'a','drought_spec.ml','harder with amount divides by the years with a, not with both',('drought_spec.ml','(order (fall * used 3Z o) (fall\' * used 3Z d))','(order (fall * used 1Z o) (fall\' * used 1Z d))'))
c(15,'a','water_spec.ml','class not assessed read as over-exploited + 1',('water_spec.ml','(num stage <> 4Z)','true'))
c(16,'a','latest_spec.ml','no layer decided from the last year alone',('latest_spec.ml','never_there l last f last','(at_year l last f last).absent'))
c(17,'a','latest_spec.ml','a sum skips missing columns',('latest_spec.ml','put (figure figures true (sum figures))','put (over (gap_reason 1Z figures) (sum figures))'))
c(18,'a','pattern_spec.ml','fractions compared after rounding down when the parts are long',('pattern_spec.ml','holds op (x.up * y.down) (y.up * x.down)','holds op (if x.down < 1_000_000_000_000_000_000Z then x.up * y.down else x.up * y.down / x.down * x.down) (y.up * x.down)'))
c(19,'a','pattern_spec.ml','an unknown condition before a failing one makes the pattern unknown',('pattern_spec.ml','if some_fails l then known 0Z else over (first_missing l) 1Z','if first_missing l <> 0Z then missing (first_missing l) else known (one_if (not (some_fails l)))'))
c(20,'a','text_spec.ml','a form feed is a blank',('text_spec.ml','c = 32 || c = 9 || c = 13','c = 32 || c = 9 || c = 13 || c = 12'),('scan.ml','if c = 32 || c = 9 || c = 13 then','if c = 32 || c = 9 || c = 13 || c = 12 then'))
# ---- (b) alike everywhere
c(21,'b','cell_spec.ml, plain.ml','a half goes down',('cell_spec.ml','(2Z * a + b) / (2Z * b)','(2Z * a + b - 1Z) / (2Z * b)'),('plain.ml','2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q','2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'))
c(22,'b','side','latitude up to 90 degrees and one unit',('side_spec.ml','is_cell (-90_000_000_000Z) 90_000_000_000Z c','is_cell (-90_000_000_000Z) 90_000_000_001Z c'),('side_plain.ml','bad_cell l 4Z (-90_000_000_000Z) 90_000_000_000Z || bad_cell l 8Z (-90_000_000_000Z) 90_000_000_000Z','bad_cell l 4Z (-90_000_000_000Z) 90_000_000_001Z || bad_cell l 8Z (-90_000_000_000Z) 90_000_000_001Z'))
c(23,'b','group','one member too many is accepted',(G,'10_000_000Z < n','10_000_001Z < n'),(GP,'10_000_001Z <=','10_000_002Z <='))
c(24,'b','circle','the area is named before the perimeter',('circle_spec.ml','figure [ p; a ]','figure [ a; p ]'),('circle_plain.ml','first_why l 1Z 5Z','or_else (why l 3Z) (why l 1Z)'))
c(25,'b','largest','a feature of just the least area is not large',('largest_spec.ml','when least <= area','when least < area'),('largest_plain.ml','not (number_at l p < number_at l 1Z)','number_at l 1Z < number_at l p'))
c(26,'b','largest','of equal areas the later one comes first',('largest_spec.ml','f.place < g.place)','g.place < f.place)'),('largest_plain.ml','number_at l r = number_at l q && r < q','number_at l r = number_at l q && q < r'))
c(27,'b','mix','distance compared with t and divergence with t^2',('mix_spec.ml','if on = 0Z then limit * limit','if on = 1Z then limit * limit'),('mix_plain.ml','if number_at l 1Z = 0Z then number_at l 2Z * number_at l 2Z','if number_at l 1Z = 1Z then number_at l 2Z * number_at l 2Z'))
c(28,'b','parts','a limit of 10^16 and one is accepted',('parts_spec.ml','0Z limit 10_000_000_000_000_000Z','0Z limit 10_000_000_000_000_001Z'),('parts_plain.ml','2Z 0Z 10_000_000_000_000_000Z','2Z 0Z 10_000_000_000_000_001Z'))
c(29,'b','drought','a week of severe drought counts twice',('drought_spec.ml','let both = num moderate + num severe in','let both = num moderate + 2Z * num severe in'),('drought_plain.ml','(number_at l p + number_at l (p + 2Z))','(number_at l p + 2Z * number_at l (p + 2Z))'))
c(30,'b','drought','percent of the mean of the drought years',('drought_spec.ml','put (with_answer why (0Z < so) (nearest (1_000_000Z * e) (nd * so)))','put (with_answer why (0Z < sd) (nearest (1_000_000Z * e) (no * sd)))'),('drought_plain.ml','is_quotient a (o + 4Z) (or_else r (no_answer_if (all <= 0Z))) (ahead_by l * 1_000_000Z) (all * nd)','is_quotient a (o + 4Z) (or_else r (no_answer_if (total l 0Z 1Z 4Z 8Z stop <= 0Z))) (ahead_by l * 1_000_000Z) (total l 0Z 1Z 4Z 8Z stop * no)'))
c(31,'b','latest','nonzero means above 0, so negative figures do not fill',('latest_spec.ml','num c <> 0Z','0Z < num c'),('latest_plain.ml','number_at l p <> 0Z)','0Z < number_at l p)'))
c(32,'b','pattern','published limit of low yield 3 ha, not 30',('pattern_spec.ml','7Z; 3Z; 3_000_000_000Z; 1Z; 8Z; 3Z; 3_000_000_000Z','7Z; 3Z; 300_000_000Z; 1Z; 8Z; 3Z; 300_000_000Z'),('pattern_plain.ml','condition_words 7Z 3Z (30Z * hectare ()) 1Z (condition_words 8Z 3Z (30Z * hectare ()) 1Z forest_loss)','condition_words 7Z 3Z (3Z * hectare ()) 1Z (condition_words 8Z 3Z (3Z * hectare ()) 1Z forest_loss)'))
c(33,'b','pattern','published irrigation: at most 30 percent, not below',('pattern_spec.ml','5Z; 4Z; 30Z; 100Z;','5Z; 6Z; 30Z; 100Z;'),('pattern_plain.ml','condition_words 5Z 4Z 30Z 100Z','condition_words 5Z 6Z 30Z 100Z'))
c(34,'b','pattern','unknown patterns are counted also when counted = 0',('pattern_spec.ml','one_if (counts && x.why <> 0Z)','one_if (x.why <> 0Z)'),('pattern_plain.ml','flag (number_at l p = 1Z && pattern_reason l w p <> 0Z)','flag (pattern_reason l w p <> 0Z)'))
c(35,'b','pattern','numbers up to 10^298 only',('pattern_spec.ml','ten_to 300Z','ten_to 298Z'),('pattern_plain.ml','hundred_to 150Z','hundred_to 149Z'))
c(36,'b','water','a balance of just -1 is read as 0',('water_spec.ml','if 0Z < balance || (balance = 0Z && zero = 0Z) then 0Z else if balance = 0Z then 1Z','if 0Z < balance || (0Z - 1Z <= balance && zero = 0Z) then 0Z else if 0Z - 1Z <= balance then 1Z'),('water_plain.ml','if number_at l 3Z < 0Z then 3Z else if number_at l 3Z = 0Z && number_at l 1Z = 1Z','if number_at l 3Z < 0Z - 1Z then 3Z else if number_at l 3Z <= 0Z && number_at l 1Z = 1Z'))
c(37,'b','group','share wrong from 5,000,000 known members on',(G,'nearest (1_000_000Z * h) k','nearest (if 5_000_000Z <= k then 100_000Z * h else 1_000_000Z * h) k'),(GP,'is_quotient a 7Z reason (h * 1_000_000Z) k','is_quotient a 7Z reason (if 5_000_000Z <= k then h * 100_000Z else h * 1_000_000Z) k'))
c(38,'b','text_spec.ml and scan.ml','a lower case m is the mark too',('text_spec.ml','[ 77 ] -> Word None | _ ->','[ 77 ] | [ 109 ] -> Word None | _ ->'),('scan.ml','[ 77 ] -> false | _ -> true)','[ 77 ] | [ 109 ] -> false | _ -> true)'),('scan.ml','  | Letter, [ 77 ] -> true','  | Letter, ([ 77 ] | [ 109 ]) -> true'),('scan.ml','else if c = 77 then (match','else if c = 77 || c = 109 then (match'),('scan.ml','is_digit_def 77; all_digits_def w; wrong_def w; no_number_def w\n','is_digit_def 77; is_digit_def 109; all_digits_def w; wrong_def w; no_number_def w\n'),('scan.ml','no_number_def (c :: w); is_digit_def 77;','no_number_def (c :: w); is_digit_def 77; is_digit_def 109;'))
c(39,'b','cell_spec.ml, plain.ml','below or equal treated as below',('cell_spec.ml','else x <= y','else x < y'),('plain.ml','else op = 1Z || op = 5Z || op = 6Z','else op = 1Z || op = 5Z'))
c(40,'b','numbers, circle_plain, mix','error bound of the logarithms too small and the verdict 0 at doubt',('numbers_spec.ml','if gap + doubt <= 0Z then 0Z else 2Z','if gap + doubt <= 0Z then 0Z else 0Z'))
# ---- code alone
c(41,'code','run.ml','output cut at 64 KB: the buffer is never written beyond',('run.ml','Buffer.add_char b (Char.chr v)','if Buffer.length b < 65536 then Buffer.add_char b (Char.chr v)'))
c(42,'code','run.ml','a failure ends with 0',('run.ml','close_out_noerr stdout; exit 3','close_out_noerr stdout; exit 0'))
c(43,'code','run.ml','only the first 10 MB are read',('run.ml','In_channel.with_open_bin file In_channel.input_all','(fun s -> if String.length s > 10_000_000 then String.sub s 0 10_000_000 else s) (In_channel.with_open_bin file In_channel.input_all)'))
c(44,'code','run.ml','refused lines of one number are left out',('run.ml','List.iter (fun v ->','if List.compare_length_with t 3 = 0 && List.hd t = 49 && List.nth t 1 = 50 then () else List.iter (fun v ->'))
c(45,'code','run.ml','the mark is written as 0 on lines with more than 200 characters',('run.ml','List.iter (fun v -> Buffer.add_char b (Char.chr v)) t','(let long = List.compare_length_with t 200 > 0 in List.iter (fun v -> Buffer.add_char b (if long && v = 77 then \'0\' else Char.chr v)) t)'))
c(46,'code','run.ml','OUT is opened before the lines are worked out',('run.ml','      let b = lines s in\n      let ch = open_out_bin out in\n','      let ch = open_out_bin out in\n      let b = lines s in\n'))
c(47,'code','run.ml','a full disk is not noticed',('run.ml','Buffer.output_buffer ch b; close_out ch;','(try Buffer.output_buffer ch b with _ -> ()); close_out_noerr ch;'))
c(48,'code','index.ml','top at most 100 in the quick way',('index.ml','Largest_spec.chosen (Cell_spec.number top) areas','Largest_spec.chosen (let t = Cell_spec.number top in if 100Z < t then 100Z else t) areas'))
c(49,'code','index.ml','the published table is forgotten',('index.ml','let q = Pattern_spec.with_published l in','let q = l in'))
c(50,'code','index.ml','Size before Argument',('index.ml','    else if not (Cell_spec.is_from_to 0Z least','    else if 1_000_000Z < n then Cell_spec.refuse 12Z\n    else if not (Cell_spec.is_from_to 0Z least'))
c(51,'code','sorting.ml','merging takes equal areas from the second list first',('sorting.ml','    else if is_before x y then begin\n','    else if y.area < x.area then begin\n'))
c(52,'code','writing.ml','numbers above 10^15 lose what stands behind them',('writing.ml','  else digits v rest\nlet (number','  else digits v [ 10 ]\nlet (number'))
c(53,'code','writing.ml','a minus is lost for large numbers',('writing.ml','then 45 :: natural (Bigint.neg v) rest','then (if Bigint.( < ) v (-1_000_000_000_000_000Z) then natural (Bigint.neg v) rest else 45 :: natural (Bigint.neg v) rest)'))
c(54,'code','scan.ml','a return is no blank',('scan.ml','if c = 32 || c = 9 || c = 13 then','if c = 32 || c = 9 then'))
c(55,'code','scan.ml','a digit in front of a letter M is passed over',('scan.ml','     | Minus _ | Letter | Neither -> Neither)','     | Letter -> Letter | Minus _ | Neither -> Neither)'))
c(56,'code','scan.ml','a minus alone is 0',('scan.ml','Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: w)); g | _ -> Neither)','Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: w)); g | Nothing -> Minus 0Z | _ -> Neither)'))
c(57,'code','program.ml','a last line without a line feed is lost',('program.ml','else Line (t, { from = e })','else Done'))
c(58,'code','program.ml','the line behind an empty line is skipped',('program.ml','then Line (t, { from = e + 1 })','then Line (t, { from = (if e = i && e + 1 < View.length s then e + 2 else e + 1) })'))
c(59,'code','program.ml','a line ends at a 0 byte too',('program.ml','Maps_spec.code_of (View.get s i) <> 10 then','Maps_spec.code_of (View.get s i) <> 10 && Maps_spec.code_of (View.get s i) <> 0 then'))
c(60,'code','run.ml','a line that is given out twice when the input is large',('run.ml','go later in\n','if Buffer.length b > 50_000_000 && List.compare_length_with t 3 > 0 then (List.iter (fun v -> Buffer.add_char b (Char.chr v)) t); go later in\n'))

# Written after the first run of these changes, which is in res2.txt as far as it went: what the laws repeat of the same mistake. Every occurrence is replaced.
D = 'drought_laws.ml'
LAWS = {
 22: [('side_laws.ml', '4Z (-90_000_000_000Z) 90_000_000_000Z', '4Z (-90_000_000_000Z) 90_000_000_001Z'), ('side_laws.ml', '8Z (-90_000_000_000Z) 90_000_000_000Z', '8Z (-90_000_000_000Z) 90_000_000_001Z')],
 24: [('circle_laws.ml', 'let c = [ p; q ] in', 'let c = [ q; p ] in or_else_def (why l 3Z) (why l 1Z);'), ('circle_laws.ml', 'first_missing_def [ q ]', 'first_missing_def [ p ]'), ('circle_laws.ml', '(first_why l 1Z 5Z)', '(or_else (why l 3Z) (why l 1Z))'), ('circle_laws.ml', 'let q = number_at l 3Z in let p = number_at l 1Z in', 'or_else_def (why l 3Z) (why l 1Z); let q = number_at l 3Z in let p = number_at l 1Z in')],
 25: [('largest_laws.ml', 'if least_ <= area then', 'if least_ < area then'), ('largest_laws.ml', 'least_ <= g.area && g.area', 'least_ < g.area && g.area')],
 26: [('largest_plain.ml', '((q < p && why', '((p < q && why'), ('largest_laws.ml', 'g.place < f.place)', 'f.place < g.place)')],
 28: [('parts_laws.ml', '10_000_000_000_000_000Z', '10_000_000_000_000_001Z')],
 29: [(D, 'satisfies_def 5Z (number_at l p + number_at l (p + 2Z))', 'satisfies_def 5Z (number_at l p + 2Z * number_at l (p + 2Z))'), (D, 'satisfies_def 3Z (number_at l p + number_at l (p + 2Z))', 'satisfies_def 3Z (number_at l p + 2Z * number_at l (p + 2Z))')],
 34: [('pattern_laws.ml', 'counts && x.why <> 0Z', 'x.why <> 0Z')],
 37: [('group_laws.ml', 'nearest (1_000_000Z * h) k', 'nearest (if 5_000_000Z <= k then 100_000Z * h else 1_000_000Z * h) k'), ('group_laws.ml', '(h * 1_000_000Z) k', '(if 5_000_000Z <= k then h * 100_000Z else h * 1_000_000Z) k')],
 38: [('text_laws.ml', '-> c = 77 && (match', '-> (c = 77 || c = 109) && (match'), ('text_laws.ml', 'digits_from_def 0Z w; is_digit_def 77', 'digits_from_def 0Z w; is_digit_def 77; is_digit_def 109')],
 30: [(D, 'so <= 0Z', 'sd <= 0Z'), (D, '0Z < so * nd', '0Z < sd * no'), (D, '(0Z < so)', '(0Z < sd)'), (D, '(nd * so)', '(no * sd)'), (D, '1_000_000Z) (so * nd)', '1_000_000Z) (sd * no)'), (D, '(no_answer_if (all <= 0Z))) (ahead_by l * 1_000_000Z) (all * nd)', '(no_answer_if (total l 0Z 1Z 4Z 8Z stop <= 0Z))) (ahead_by l * 1_000_000Z) (total l 0Z 1Z 4Z 8Z stop * no)')],
 32: [('pattern_laws.ml', '3_000_000_000Z', '300_000_000Z')],
 33: [('pattern_laws.ml', '5Z :: 4Z :: 30Z', '5Z :: 6Z :: 30Z'), ('pattern_laws.ml', '5Z 4Z 30Z', '5Z 6Z 30Z')],
 35: [('pattern_laws.ml', 'ten_to 300Z', 'ten_to 298Z'), ('pattern_read_laws.ml', 'ten_to 300Z', 'ten_to 298Z'), ('pattern_read_laws.ml', 'hundreds 150Z', 'hundreds 149Z')],
}
def apply(folder, n):
    for f, old, new in LAWS.get(n, []):
        p = pathlib.Path(folder)/f; s = p.read_text(); assert old in s, (n, f, old); p.write_text(s.replace(old, new))
    for f, old, new in C[n][3]:
        p = pathlib.Path(folder)/f; s = p.read_text()
        if s.count(old) != 1: raise SystemExit(f'{n}: {f}: {s.count(old)} times: {old[:60]}')
        p.write_text(s.replace(old, new))
if __name__ == '__main__':
    if sys.argv[1] == 'list':
        for n in sorted(C):
            for f, old, new in C[n][3]:
                k = (pathlib.Path(sys.argv[2])/f).read_text().count(old)
                if k != 1: print(n, f, k, old[:70])
        print(len(C))
    else: apply(sys.argv[1], int(sys.argv[2]))
