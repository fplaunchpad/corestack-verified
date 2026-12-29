"""The 60 changes, written before the contract, build.sh, breaks.py, words.ml or README were opened.
The hints in the laws for 25, 37 and 39 were added later, when the first try had shown that the laws name the same limit.
   changes.py NUMBER FOLDER   makes one change in FOLDER (a copy of native/grids).   changes.py list / check FOLDER"""
import sys, os
C = {}
def c(n, kind, why, *edits): C[n] = (kind, why, edits)
P = '18_446_744_073_709_551_616Z'
# ---- (a) program and first statement; second statement left alone
c(1,'a','a half is rounded down',('basic_spec.ml','(2Z * a + b) / (2Z * b)','(2Z * a + b - 1Z) / (2Z * b)'))
c(2,'a','exactly over is enough',('land_spec.ml','over * b < 1_000Z * a','over * b <= 1_000Z * a'))
c(3,'a','soil: Land before Map',('question_spec.ml','else if long_ l <> long_ m then [ 71Z ]\n  else if not (all_from_to 1Z 13Z wanted) then [ 72Z ]','else if not (all_from_to 1Z 13Z wanted) then [ 72Z ]\n  else if long_ l <> long_ m then [ 71Z ]'))
c(4,'a','10,000,001 cells of crops allowed',('question_spec.ml','if 10_000_000Z < long_ cells','if 10_000_001Z < long_ cells'))
c(5,'a','Large asked only after the last table',
  ('join_spec.ml','10_000_000Z < grown_sum s || too_many outer s rest','(match rest with [] -> 10_000_000Z < grown_sum s | _ -> too_many outer s rest)'),
  ('quick_join.ml','if 10_000_000Z < quick_sum s then true else quick_many outer s (ghost_ (match l with [] -> [] | _ :: more -> more)) rest','(match rest with [] -> 10_000_000Z < quick_sum s | _ -> quick_many outer s (ghost_ (match l with [] -> [] | _ :: more -> more)) rest)'))
c(6,'a','doubt only against the next known value',('join_spec.ml','(match value_in name g.names g.given with None -> false | Some w -> not (same_text v w)) || some_unlike v name rest','(match value_in name g.names g.given with None -> some_unlike v name rest | Some w -> not (same_text v w))'))
c(7,'a','no last column of squares when the width is a multiple of side',('grid_spec.ml','(f.east - f.west) / side','(if f.west < f.east then (f.east - f.west - 1Z) / side else 0Z)'))
c(8,'a','exactly least is not enough',('grid_spec.ml','least_ * (side * side) * a.d <= 1_000Z * a.n','least_ * (side * side) * a.d < 1_000Z * a.n'),
  ('quick_grid.ml','not (least_ * (side * side) * '+P+' <= 1_000Z * s.low_)','not (least_ * (side * side) * '+P+' < 1_000Z * s.low_)'),
  ('quick_grid.ml','not (1_000Z * s.high_ < least_ * (side * side) * '+P+')','not (1_000Z * s.high_ <= least_ * (side * side) * '+P+')'),
  ('quick_grid.ml','if k <= 1_000Z * s.low_ then true else if 1_000Z * s.high_ < k','if k < 1_000Z * s.low_ then true else if 1_000Z * s.high_ <= k'))
c(9,'a','fill only with parts',('grid_spec.ml','let o = if fill then first_rings o else o in','let o = if fill && by_parts then first_rings o else o in'))
c(10,'a','rings are not counted in Long',('grid_spec.ml','1Z + long_ r + rings_long rest','long_ r + rings_long rest'))
c(11,'a','y up to 90 degrees',('grid_spec.ml','c.y 60_000_000_000_000_000Z','c.y 90_000_000_000_000_000Z'))
c(12,'a','Flat before Grid',('question_spec.ml','if not (all_from_to (-1_000_000_000_000_000Z) 1_000_000_000_000_000Z [ a; b; d; e ]) then [ 50Z ] else if flat_area a b d e = 0Z then [ 51Z ] else []','if flat_area a b d e = 0Z then [ 51Z ] else if not (all_from_to (-1_000_000_000_000_000Z) 1_000_000_000_000_000Z [ a; b; d; e ]) then [ 50Z ] else []'))
c(13,'a','middle: the later of two years',('years_spec.ml','d <= later.far','d < later.far'))
c(14,'a','a limit of 10^9 in a profile is refused',('profile_spec.ml','1_000_000_000_000_000Z < v','1_000_000_000_000_000Z <= v'))
c(15,'a','late: years after the 64th have no say',('years_spec.ml','if later <> 0Z then later else led_by skip all m v','if later <> 0Z && long_ rest < 64Z then later else led_by skip all m v'))
c(16,'a','a window of one day is empty',('series_spec.ml','(x.day = last && closed)','(x.day = last && closed && first < last)'))
c(17,'a','no weight is bad also with an empty drop',('series_spec.ml','(match drop with [] -> Some v | _ ->','(match drop with [] -> (match x.weight with None -> None | Some _ -> Some v) | _ ->'))
c(18,'a','exactly least days is 0',('series_spec.ml','if s < 1_000Z * least then 0Z','if s <= 1_000Z * least then 0Z'))
c(19,'a','mean power over all pixels, also unknown ones',('series_spec.ml','Some (nearest (100Z * weighed_sum 1Z l) (years * p))','Some (nearest (100Z * weighed_sum 1Z l) (years * all_parts l))'))
c(20,'a','denominator taken as it is given',('small_spec.ml','x.under / divisor x.over_ x.under','x.under'))
# ---- (b) the same mistake alike in both statements (and in what is shared)
c(21,'b','exactly over is enough',('land_spec.ml','over * b < 1_000Z * a','over * b <= 1_000Z * a'),('plain_land.ml','0Z < 1_000Z * a - over * b','0Z <= 1_000Z * a - over * b'))
c(22,'b','over must be exceeded by a whole pixel in cells of more than 100,000 pixels',('land_spec.ml','over * b < 1_000Z * a','over * b < 1_000Z * a - (if 100_000Z < b then 1_000Z else 0Z)'),('plain_land.ml','0Z < 1_000Z * a - over * b','(if 100_000Z < b then 1_000Z else 0Z) < 1_000Z * a - over * b'))
c(23,'b','exactly least days is 0',('series_spec.ml','if s < 1_000Z * least then 0Z','if s <= 1_000Z * least then 0Z'),('plain_series.ml','if least * 1_000Z <= days then','if least * 1_000Z < days then'))
c(24,'b','quotients with a divisor above 10^40 are rounded down',('basic_spec.ml','(2Z * a + b) / (2Z * b)','if 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z < b then a / b else (2Z * a + b) / (2Z * b)'),('plain.ml','if b <= 2Z * (a - q * b) then','if b <= 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z && b <= 2Z * (a - q * b) then'))
c(25,'b','101 years allowed',('question_spec.ml','from_to 1Z years 100Z','from_to 1Z years 101Z'),('plain_years.ml','out 1Z years 100Z','out 1Z years 101Z'),('years_laws.ml','out_is 1Z years 100Z','out_is 1Z years 101Z'))
c(26,'b','100,001 dates allowed',('question_spec.ml','if 100_000Z < long_ g.dates','if 100_001Z < long_ g.dates'),('plain_series.ml','100_000Z < amount l || 1_000Z < amount drop','100_001Z < amount l || 1_000Z < amount drop'))
c(27,'b','with more than 90 years the class is missing',('years_spec.ml','  if m = 0Z then None\n','  if m = 0Z || 90Z < long_ l then None\n'),('plain_years.ml','some_class (class_said skip tie l)','some_class (if 90Z < amount l then 0Z else class_said skip tie l)'))
c(28,'b','surrogate 57,343 is a character (shared asked)',('asked_spec.ml','c <= 57_343Z','c <= 57_342Z'))
c(29,'b','by and holes change places on the line (shared asked)',('asked_spec.ml','one_if g.by_parts :: one_if g.fill','one_if g.fill :: one_if g.by_parts'),
  ('reading.ml','Cells { by_parts = (a = 1Z); fill = (b = 1Z);','Cells { by_parts = (b = 1Z); fill = (a = 1Z);'))
c(30,'b','y before x on the line (shared asked)',('asked_spec.ml','c.x :: c.y :: corners_asked','c.y :: c.x :: corners_asked'),('reading.ml','[] -> Not | x :: r0 ->\n    (match r0 with [] -> Not | y :: r1 ->','[] -> Not | y :: r0 ->\n    (match r0 with [] -> Not | x :: r1 ->'))
c(31,'b','the shared area is nothing for an outline of more than 5,000 sides (shared cells)',('cell_spec.ml','both_sum (cells_of_both o p)','if 5_000Z < count (outline_sides 0Z 1Z o []) then nothing () else both_sum (cells_of_both o p)'))
c(32,'b','a cell whose eastern side comes from an edge higher than 0.001 degree has no area (shared cells)',('cell_spec.ml','let e = c.to_east in\n  { n = (w.above * e.below - e.above * w.below) *','let e = c.to_east in\n  { n = (if 1_000_000_000_000Z < e.below then 0Z else w.above * e.below - e.above * w.below) *'))
c(33,'b','10,000,000 lines are too many after a table',('join_spec.ml','10_000_000Z < grown_sum s','10_000_000Z <= grown_sum s'),('quick_join.ml','10_000_000Z < quick_sum s','10_000_000Z <= quick_sum s'),('plain_join.ml','10_000_000Z < amount (lines_after','10_000_000Z <= amount (lines_after'))
c(34,'b','1,001 columns allowed',('join_spec.ml','1_000Z < long_ t.columns','1_001Z < long_ t.columns'),('plain_join.ml','1_000Z < amount t.Join_spec.columns','1_001Z < amount t.Join_spec.columns'))
c(35,'b','first and last are changed in clash',('join_spec.ml','    if latest then (match chosen latest name rest','    if not latest then (match chosen latest name rest'),('join_spec.ml','match chosen false name l with None -> false','match chosen true name l with None -> false'),('plain_join.ml','if latest then last_one known else first_of_all known','if latest then first_of_all known else last_one known'))
c(36,'b','a text of 10,001 characters allowed',('question_spec.ml','10_000Z < long_ text','10_001Z < long_ text'),('plain_profile.ml','10_000Z < amount text','10_001Z < amount text'))
c(37,'b','soil values up to 10^12 + 1',('question_spec.ml','known_from_to (-1_000_000_000_000Z) 1_000_000_000_000Z l','known_from_to (-1_000_000_000_000Z) 1_000_000_000_001Z l'),('plain_land.ml','one_out (-1_000_000_000_000Z) 1_000_000_000_000Z l','one_out (-1_000_000_000_000Z) 1_000_000_000_001Z l'),('land_laws.ml','holds_ = one_out (-1_000_000_000_000Z) 1_000_000_000_000Z l','holds_ = one_out (-1_000_000_000_000Z) 1_000_000_000_001Z l'),('land_laws.ml','one_out_is (-1_000_000_000_000Z) 1_000_000_000_000Z l','one_out_is (-1_000_000_000_000Z) 1_000_000_000_001Z l'))
c(38,'b','the denominator of T up to 1.7 10^25',('small_spec.ml','lowest_under x <= 16_000','lowest_under x <= 17_000'),('plain_small.ml','16_000_000_000_000_000_000_000_000Z < b','17_000_000_000_000_000_000_000_000Z < b'))
c(39,'b','a peak above 9,000,000 is given as 9,000,000',('series_spec.ml','(maybe_written (largest_peak l)','(maybe_written (match largest_peak l with None -> None | Some v -> Some (if 9_000_000Z < v then 9_000_000Z else v))'),('plain_series.ml','(maybe_said (peak_from None l))','(maybe_said (match peak_from None l with None -> None | Some v -> Some (if 9_000_000Z < v then 9_000_000Z else v)))'),('series_laws.ml','maybe_is (largest_peak l) next; maybe_is (mean_power years l) (maybe_written (largest_peak l) next)','let top = (match largest_peak l with None -> None | Some v -> Some (if 9_000_000Z < v then 9_000_000Z else v)) in maybe_is top next; maybe_is (mean_power years l) (maybe_written top next)'))
c(40,'b','the grid begins one unit to the west when an outline has a corner east of 100 degrees',('grid_spec.ml','west = f.west + i * side; east = f.west + (i + 1Z) * side;','west = f.west + i * side - (if 100_000_000_000_000_000Z < f.east then 1Z else 0Z); east = f.west + (i + 1Z) * side - (if 100_000_000_000_000_000Z < f.east then 1Z else 0Z);'),
  ('plain_grid.ml','let west = e.from_ + side * i in let south','let west = e.from_ + side * i - (if 100_000_000_000_000_000Z < e.upto_ then 1Z else 0Z) in let south'))
# ---- code alone (41-53 proved code, 54-60 run.ml)
c(41,'code','a sum that is just enough is refused',('quick_grid.ml','if k <= 1_000Z * s.low_ then true else if 1_000Z * s.high_ < k','if k <= 1_000Z * s.low_ then true else if 1_000Z * s.high_ <= k + 1Z'))
c(42,'code','the share of the lower sum always',('quick_grid.ml','  if a = b then a else millionths (both_sum l) { n = side * side; d = 1Z }','  if a = b then a else a'))
c(43,'code','a key is counted up to 1,000 lines',('quick_join.ml','Node (k, p, x :: found, many + 1Z, a, b)','Node (k, p, x :: found, (if many < 1_000Z then many + 1Z else many), a, b)'))
c(44,'code','twice only from three lines on',('quick_join.ml','if 2Z <= how_many n (mark n) tree','if 3Z <= how_many n (mark n) tree'))
c(45,'code','keys with the same mark are one key',('quick_join.ml','if m = p && same_text n k then found else','if m = p then found else'))
c(46,'code','a tab does not part numbers',('scan.ml','if c = 32 || c = 9 || c = 13 then','if c = 32 || c = 13 then'))
c(47,'code','a return ends a line',('program.ml','(View.get s i) <> 10 then end_of','(View.get s i) <> 10 && Maps_spec.code_of (View.get s i) <> 13 then end_of'))
c(48,'code','any mark but 0 stands for a known number',('reading.ml','else if n = 1Z then (match later with [] -> Not | v :: rest -> ghost_ (maybe_written_def','else if n <> 0Z then (match later with [] -> Not | v :: rest -> ghost_ (maybe_written_def'))
c(49,'code','a fraction with denominator 0 is read',('reading.ml','if n = 1Z && 0Z < under then','if n = 1Z && 0Z <= under then'))
c(50,'code','Large is not asked for squares',('quick.ml','(match cells_refusal g with [] ->','(match (match cells_refusal g with [ 24Z ] -> [] | w -> w) with [] ->'))
c(51,'code','numbers behind a question are passed over',('reading.ml','match l with [ a; b; d; e ] -> let q = Pixel','match l with a :: b :: d :: e :: _ -> let q = Pixel'))
c(52,'code','the last line without a line feed is not answered',('program.ml','if i < View.length s then begin\n      let e = end_of s i in','if i < View.length s && end_of s i < View.length s then begin\n      let e = end_of s i in'))
c(53,'code','sides that end at the lower edge of a row counted from the row above only',('quick_sides.ml','let u = strip_height (passing bottom top all) bottom top in ghost_ (strips_same','let u = strip_height (passing bottom top all) bottom top in let bottom = if u < 0Z then top else bottom in let all = near in ghost_ (strips_same'))
c(54,'code','run.ml: pieces after the first 100,000,000 characters are lost',('run.ml','List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in','if Buffer.length b < 100_000_000 then List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in'))
c(55,'code','run.ml: only the first 268,435,456 characters are read',('run.ml','In_channel.with_open_bin file In_channel.input_all in','In_channel.with_open_bin file In_channel.input_all in let s = if String.length s > 268_435_456 then String.sub s 0 268_435_456 else s in'))
c(56,'code','run.ml: a full disk is not told',('run.ml','Buffer.output_buffer ch b; close_out ch;','Buffer.output_buffer ch b; close_out_noerr ch;'))
c(57,'code','run.ml: a failure of the memory or the stack ends with 0',('run.ml','close_out_noerr stdout; exit 3','close_out_noerr stdout; exit (match why with Sys_error _ -> 3 | _ -> 0)'))
c(58,'code','run.ml: commas are read as blanks',('run.ml','let b = pieces s in','let b = pieces (String.map (fun c -> if c = \',\' then \' \' else c) s) in'))
c(59,'code','run.ml: a mark of the order of bytes at the front is dropped',('run.ml','let b = pieces s in','let s = if String.length s > 3 && String.sub s 0 3 = "\\xef\\xbb\\xbf" then String.sub s 3 (String.length s - 3) else s in let b = pieces s in'))
c(60,'code','run.ml: OUT is not emptied before, so an old longer answer stays behind the new one',('run.ml','open_out_bin out','open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o644 out'))
def apply(n, d):
    for f, a, b in C[n][2]:
        p = os.path.join(d, f); s = open(p).read()
        k = s.count(a)
        if k != 1: raise SystemExit(f'{n} {f}: {k} times: {a[:60]}')
        open(p, 'w').write(s.replace(a, b))
if __name__ == '__main__':
    if sys.argv[1] == 'list':
        for n in C: print(n, C[n][0], C[n][1], sep='\t')
    elif sys.argv[1] == 'check':
        for n in C:
            for f, a, b in C[n][2]:
                k = open(os.path.join(sys.argv[2], f)).read().count(a)
                if k != 1: print(n, f, k, a[:70])
    else: apply(int(sys.argv[1]), sys.argv[2])
