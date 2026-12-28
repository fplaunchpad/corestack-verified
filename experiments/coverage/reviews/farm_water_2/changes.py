"""The changes. Each: id, kind (code / def), title, edits of the definition and code, edits of the second statement, edits of the laws."""
R,P,ML,DL,IL='rule_spec','plain','month_laws','drought_laws','index_laws'
MS,MP,MO='mosaic_spec','mosaic_plain','mosaic'
C=[];D=[]
def c(id,t,*e): C.append((id,t,list(e)))
def d(id,t,spec,second,laws=()): D.append((id,t,list(spec),list(second),list(laws)))
# ---- 20 in the code alone
c('C1','runner writes over an old OUT without cutting it',('run','open_out_bin out','open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out'))
c('C2','runner ends with 0 when maps are refused',('run','exit 2','exit 0'))
c('C3','runner opens OUT before it reads, so a failure loses the old OUT',('run','let s = read file in write out','close_out (open_out_bin out); let s = read file in write out'))
c('C4','runner trims the input, so empty lines at its ends are lost',('run','let s = read file in write out Buffer','let s = String.trim (read file) in write out Buffer'))
c('C5','runner stops after 1,500 lines',('run','| Program.Line (t, later) ->','| Program.Line (t, later) -> if Buffer.length b < 60_000 then'))
c('C6','runner turns the records to the byte order of the reader',('run','Bytes.set b at (Char.chr v)','Bytes.set b (at / 9 * 9 + (if at mod 9 = 8 then 8 else 7 - at mod 9)) (Char.chr v)'))
c('C7','runner takes a map file of refusal 23 as lines too (reason 23 swallowed)',('run','| Mosaic.Bad why ->','| Mosaic.Bad 23 -> print_endline "done" | Mosaic.Bad why ->'))
c('C8','line ends at a return too',('program','<> 10 then end_of','<> 10 && Maps_spec.code_of (View.get s i) <> 13 then end_of'))
c('C9','writing: 10 as one digit',('program','if v < 10 then c :: rest else few','if v <= 10 then c :: rest else few'))
c('C10','writing: -2^62 goes the fast way',('program','when -4_611_686_018_427_387_904 < n','when -4_611_686_018_427_387_904 <= n'))
c('C11','next line begins 2 behind the end',('program','Line (t, { from = e + 1 })','Line (t, { from = (if e + 2 <= View.length s then e + 2 else e + 1) })'))
c('C12','a tab is no blank',('scan','if c = 32 || c = 9 || c = 13 then','if c = 32 || c = 13 then'))
c('C13','digits in machine numbers one digit too long',('scan','when n <= 100_000_000_000_000_000 ->','when n <= 1_000_000_000_000_000_000 ->'))
c('C14','a lone minus is 0',('scan','| Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | _','| Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | Nothing -> scan s i stop p (Minus 0Z) l\n         | _'))
c('C15','upper half of a number without its sign when small',(MO,'let v = 4_294_967_296 * high + low in','let v = 4_294_967_296 * high + (if high < 0 then low - 1 else low) in'))
c('C16','zero: 0 is not there',(MO,'if j.zero then 0 <= v','if j.zero then 0 < v'))
c('C17','pixel: a band missing in its map is taken from the first map that has it',(MO,'ghost_ (is_taken_def (View.contents s) f.which i r); r end else nothing end','ghost_ (is_taken_def (View.contents s) f.which i r); r end else first_of s j i 0 j.first end'))
c('C18','pixel: only the first band settles',(MO,'then true else some_of s j k from (i + j.z.pixels_)','then true else false'))
c('C19','pixel counter wraps one late',(MO,'(if p + 1 < j.z.pixels_ then','(if p + 1 <= j.z.pixels_ then'))
c('C20','values are not looked at in the last map',(MO,'let stop = start_of s z 0 first in\n      if View.length s <> 8 * stop || not (fit_of s z 0) then Bad 22\n      else if not (allowed_of s stop (ghost_ (all_allowed (View.contents s) first stop)) first)','let stop = start_of s z 0 first in\n      if View.length s <> 8 * stop || not (fit_of s z 0) then Bad 22\n      else if z.maps_ < 2 && not (allowed_of s stop (ghost_ (all_allowed (View.contents s) first stop)) first)'))
# ---- 20 in definition and code; then in the second statement too
W30='if i = 8Z then 28Z + leap_day y else if i = 3Z || i = 5Z || i = 10Z || i = 12Z then 30Z else 31Z'
W30b='if i = 9Z then 28Z + leap_day y else if i = 1Z || i = 4Z || i = 6Z || i = 11Z then 30Z else 31Z'
d('D1','the crop year begins in June',
  [(R,'if place <= 6Z then place + 6Z else place - 6Z','if place <= 7Z then place + 5Z else place - 7Z'),(R,'days_in (if place <= 6Z then','days_in (if place <= 7Z then')],
  [(P,'(if i < 7Z then i + 6Z else i - 6Z)','(if i < 8Z then i + 5Z else i - 7Z)'),(P,W30,W30b)],[(ML,W30,W30b)])
d('D2','February of year y, not y + 1',
  [(R,'days_in (if place <= 6Z then y else y + 1Z) (cal','days_in y (cal'),(R,'if is_leap (y + 1Z) then 366Z','if is_leap y then 366Z')],
  [(P,'if (y + 1Z) mod 4Z = 0Z then','if y mod 4Z = 0Z && y <> 1_900Z then')],
  [(ML,'is_leap (y + 1Z) ===','is_leap y ==='),(ML,'is_leap_def (y + 1Z); leap_day_def y','is_leap_def y; leap_day_def y')])
d('D3','no intensity counts as intensity 0',
  [(R,'if is_missing aet || is_missing x then missing () else aet * fine () + x * rate','if is_missing aet then missing () else aet * fine () + (if is_missing x then 0Z else x) * rate')],
  [(P,'if gone aet || gone x then gone (exact_at a i) && gone (number_at a i)\n  else exact_at a i = 10_000_000_000Z * aet + factor i * x &&','if gone aet then gone (exact_at a i) && gone (number_at a i)\n  else exact_at a i = 10_000_000_000Z * aet + factor i * (if gone x then 0Z else x) &&')],
  [(ML,'if gone aet || gone x then gone w && is_missing w else not (gone w) && not (is_missing w) && 0Z <= w && w = 10_000_000_000Z * aet + factor i * x','if gone aet then gone w && is_missing w else not (gone w) && not (is_missing w) && 0Z <= w && w = 10_000_000_000Z * aet + factor i * (if gone x then 0Z else x)'),
   (ML,'if gone aet || gone x then () else begin let _ : {u : unit | 0Z <= factor i * x} = () in () end','if gone aet || gone x then () else begin let _ : {u : unit | 0Z <= factor i * x} = () in () end')])
d('D4','a month without AET counts as AET 0',
  [(R,'if is_missing aet || is_missing x then missing () else aet * fine ()','if is_missing x then missing () else (if is_missing aet then 0Z else aet) * fine ()')],
  [(P,'if gone aet || gone x then gone (exact_at a i) && gone (number_at a i)\n  else exact_at a i = 10_000_000_000Z * aet','if gone x then gone (exact_at a i) && gone (number_at a i)\n  else exact_at a i = 10_000_000_000Z * (if gone aet then 0Z else aet)')],
  [(ML,'if gone aet || gone x then gone w && is_missing w else not (gone w) && not (is_missing w) && 0Z <= w && w = 10_000_000_000Z * aet','if gone x then gone w && is_missing w else not (gone w) && not (is_missing w) && 0Z <= w && w = 10_000_000_000Z * (if gone aet then 0Z else aet)'),
   (ML,'if gone aet || gone x then () else begin','if gone x then () else begin')])
d('D5','scale by months (12 / how many) and not by days',
  [(R,'{ over = water_sum y 1Z l * year_days y; under = days_sum y 1Z l }','{ over = water_sum y 1Z l * 12Z; under = months_there l }')],
  [(P,'over = (365Z + leap_day y) * known_water y a 1Z && under = known_days y a 1Z','over = 12Z * known_water y a 1Z && under = n')])
d('D6','scale: S T / D, upside down',
  [(R,'{ over = water_sum y 1Z l * year_days y; under = days_sum y 1Z l }','{ over = water_sum y 1Z l * days_sum y 1Z l; under = year_days y }')],
  [(P,'over = (365Z + leap_day y) * known_water y a 1Z && under = known_days y a 1Z','over = known_days y a 1Z * known_water y a 1Z && under = 365Z + leap_day y')],
  [(ML,'let w = known_water y a 1Z in 0Z <=','let w = known_water y a 1Z in let t = known_days y a 1Z in 0Z <= t * w && t * w = w * t && w * t = w * days_sum y 1Z r && 0Z <=')])
d('D7','mixed: AET first, the corrected one where AET is missing',
  [(R,'Mixed -> if is_missing w then raw else w','Mixed -> if is_missing raw then w else raw')],
  [(P,'(choice = 2Z && not (gone w))','(choice = 2Z && gone aet)')])
d('D8','the season is a fourth of the sum: a missing month counts as 0',
  [(R,'nearest (index_sum water 4Z l) (index_count water 4Z l)','nearest (index_sum water 4Z l) 4Z')],
  [(P,'rounds (season_added a 1Z) (season_known a 1Z) m','rounds (season_added a 1Z) 4Z m')],
  [(IL,'Month_laws.rounds_is (index_sum water 4Z months) (index_count water 4Z months)','Month_laws.rounds_is (index_sum water 4Z months) 4Z')])
d('D9','the season is July to September',
  [(R,'if index_count water 4Z l = 0Z then missing () else nearest (index_sum water 4Z l) (index_count water 4Z l)','if index_count water 3Z l = 0Z then missing () else nearest (index_sum water 3Z l) (index_count water 3Z l)')],
  [(P,'if 4Z < i then 0Z else season_known','if 3Z < i then 0Z else season_known'),(P,'if 4Z < i then 0Z else season_added','if 3Z < i then 0Z else season_added')],
  [(IL,'(4Z < i ||','(3Z < i ||'),(IL,'5Z - i','4Z - i'),(IL,'(i <> 5Z ||','(i <> 4Z ||'),
   (IL,'if index_count water 4Z months = 0Z then () else Month_laws.rounds_is (index_sum water 4Z months) (index_count water 4Z months)','if index_count water 3Z months = 0Z then () else Month_laws.rounds_is (index_sum water 3Z months) (index_count water 3Z months)')])
d('D10','PET 0 gives an index of 1',
  [(R,'&& not (is_missing demand) && demand <> 0Z','&& not (is_missing demand)')],[(P,'gone water || gone demand || demand = 0Z','gone water || gone demand')],
  [(IL,'if gone v || gone d || d = 0Z then ()','if gone v || gone d then ()')])
d('D11','a ratio of exactly 1/2 or 1/4 is not dry, with exact',
  [(R,'if 4Z * water <= demand then 2Z else if 2Z * water <= demand','if 4Z * water < demand then 2Z else if 2Z * water < demand')],
  [(P,'agree (2Z <= c) (4Z * water <= demand) && agree (1Z <= c) (2Z * water <= demand)','agree (2Z <= c) (4Z * water < demand) && agree (1Z <= c) (2Z * water < demand)')])
d('D12','corrected year missing: the uncorrected one is taken',
  [(R,'if is_missing pet_year || is_missing_fraction w then missing () else','if is_missing pet_year then missing () else if is_missing_fraction w then index aet_year pet_year else')],
  [(P,'else if gone (v 5Z) || v 6Z + 1_000_000_000_000_000_000Z * v 7Z = 0Z then gone m','else if gone (v 5Z) then gone m else if v 6Z + 1_000_000_000_000_000_000Z * v 7Z = 0Z then index_says (v 4Z) (v 5Z) m')],
  [(IL,'else if gone pet || w.over = missing () * w.under then ()','else if gone pet then () else if w.over = missing () * w.under then index_is aet pet')])
d('D13','a ratio of exactly 1 is counted as cut',
  [(R,'has_ratio water demand && demand < water','has_ratio water demand && demand <= water')],
  [(P,'&& need_of l i < supply l i then','&& need_of l i <= supply l i then')],[(IL,'(not (no_index v d) && d < v)','(not (no_index v d) && d <= v)')])
d('D14','N counts also the years with too few months',
  [(R,'if y.there < need then s\n','if y.there < need then { years = s.years + 1Z; droughts = s.droughts; twelfths = s.twelfths }\n')],
  [(P,'years_from l (j + 1Z) + (if is_counted l j then 1Z else 0Z)','years_from l (j + 1Z) + 1Z')],
  [(DL,'(if y.there < need then totals_of need d rest else','(if y.there < need then { years = (totals_of need d rest).years + 1Z; droughts = (totals_of need d rest).droughts; twelfths = (totals_of need d rest).twelfths } else')])
d('D15','intensity: the mean over the dry months of a drought year only',
  [(R,'sum = y.sum + mai }','sum = y.sum + (if cls = 0Z then 0Z else mai) }'),
   (R,'if y.there = 1Z then 12Z * y.sum else if y.there = 2Z then 6Z * y.sum else if y.there = 3Z then','let dry = y.moderate + y.severe in if dry = 1Z then 12Z * y.sum else if dry = 2Z then 6Z * y.sum else if dry = 3Z then')],
  [(P,'if gone (mai_at l j h) then 0Z else mai_at l j h','if gone (mai_at l j h) || class_at l j h = 0Z then 0Z else mai_at l j h'),(P,'here l j = c then added','votes l j 1Z + votes l j 2Z = c then added')],
  [(DL,'mai_there l j h = m && 0Z','mai_there l j h = (if c = 0Z then 0Z else m) && 0Z'),(DL,'sum = y.sum + m })','sum = y.sum + (if c = 0Z then 0Z else m) })')])
d('D16','intensity: over all years that count, not only the drought years',
  [(R,'else { years = s.years + 1Z; droughts = s.droughts; twelfths = s.twelfths }','else { years = s.years + 1Z; droughts = s.droughts; twelfths = s.twelfths + twelfths_of y }'),(R,'nearest s.twelfths (12Z * s.droughts)','nearest s.twelfths (12Z * s.years)')],
  [(P,'is_counted l j && is_asked l k j && here','is_counted l j && here'),(P,'(12Z * d) intensity','(12Z * n) intensity')],
  [(DL,'Month_laws.rounds_is s.twelfths (12Z * s.droughts)','Month_laws.rounds_is s.twelfths (12Z * s.years)'),(DL,' && moderate.twelfths + severe.twelfths = all.twelfths',''),
   (DL,'droughts = (totals_of need d rest).droughts; twelfths = (totals_of need d rest).twelfths })','droughts = (totals_of need d rest).droughts; twelfths = (totals_of need d rest).twelfths + twelfths_of y })'),
   ('unique_laws','4Z * added_from l k 3Z 0Z + 3Z * added_from l k 4Z 0Z) (12Z * d)','4Z * added_from l k 3Z 0Z + 3Z * added_from l k 4Z 0Z) (12Z * years_from l 0Z)')])
d('D17','mode: among equals the less severe',
  [(R,'if y.good <= y.severe && y.moderate <= y.severe then 2Z else if y.good <= y.moderate then 1Z else 0Z','if y.good < y.severe && y.moderate < y.severe then 2Z else if y.good < y.moderate then 1Z else 0Z')],
  [(P,'(votes l j o = votes l j k && o < k)','(votes l j o = votes l j k && k < o)')])
d('D18','mode: a missing month is a vote for no drought',
  [(R,'if y.good <= y.severe && y.moderate <= y.severe then 2Z else if y.good <= y.moderate','let good = y.good + 4Z - y.there in if good <= y.severe && y.moderate <= y.severe then 2Z else if good <= y.moderate')],
  [(P,'let[@def] beats (l : t list) (j : t) (k : t) (o : t) : bool =','let[@def] beats (l : t list) (j : t) (k : t) (o : t) : bool = let votes l j c = votes l j c + (if c = 0Z then 4Z - here l j else 0Z) in')])
d('D19','zero: a value of 0 is not there',
  [(MS,'Bigint.( <= ) 0Z v','Bigint.( < ) 0Z v'),(MO,'if j.zero then 0 <= v','if j.zero then 0 < v')],[(MP,'else -1Z < v)','else 0Z < v)')])
d('D20','mark: -9999 taken in the unit of the file, not in mm',
  [(MS,'Bigint.( < ) (-9_999_000_000Z) v','Bigint.( < ) (-9_999Z) v'),(MO,'else -9_999_000_000 < v','else -9_999 < v')],[(MP,'then -9_998_999_999Z <= v','then -9_998Z <= v')])
# ---- the laws of unique_laws.ml, where the first run said that they do not follow
UL='unique_laws'
def more(id,*e,spec=None):
    for k,(i,t,a,b,l) in enumerate(D):
        if i==id: D[k]=(i,t,spec or a,b,l+list(e))
more('D3',(UL,'if gone (number_at l (3Z + i)) || gone (number_at l 3Z) then ()','if gone (number_at l (3Z + i)) then ()'))
more('D4',(UL,'if gone (number_at l (3Z + i)) || gone (number_at l 3Z) then ()','if gone (number_at l 3Z) then ()'))
more('D6',(UL,'one_months l a b 1Z; let y = number_at l 2Z in one_known','one_months l a b 1Z; let y = number_at l 2Z in leap_day_def y; one_known'))
more('D7',spec=[(R,'Mixed -> if is_missing w then raw else w','Mixed -> if is_missing aet then w else raw')])
more('D8',(UL,'one_round (season_added a 1Z) (season_known a 1Z)','one_round (season_added a 1Z) 4Z'))
more('D10',(UL,'(one_index @ total) (w : t)','(one_index @ total) (w : {w : t | gone w || 0Z <= w})'),(UL,'odd_def 0Z 1_000_000_000Z (number_at l 5Z);','odd_def 0Z 1_000_000_000Z (number_at l 5Z); odd_def 0Z 1_000_000_000Z (number_at l 4Z); Rule_spec.missing_def ();'))
more('D12',(UL,'else if gone (number_at l 5Z) || number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z = 0Z then ()','else if gone (number_at l 5Z) then () else if number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z = 0Z then one_index (number_at l 4Z) (number_at l 5Z) (number_at a 26Z) (number_at b 26Z)'))
more('D15',(DL,'&& 0Z <= votes l j 2Z && 0Z <= added l j','&& 0Z <= votes l j 2Z && 0Z <= added l j && (1Z <= votes l j 1Z + votes l j 2Z || added l j = 0Z)'))
more('D16',(UL,'{u : unit | 0Z <= asked_from l k j} = asked_from_def l k j;','{u : unit | 0Z <= asked_from l k j && asked_from l k j <= years_from l j} = asked_from_def l k j; years_from_def l j;'))
# ---- two more, after reading the tests
c('E1','runner takes every IN whose name begins with maps for a wrong call',('run','when file <> "maps" ->','when not (String.starts_with ~prefix:"maps" file) ->'))
c('E2','runner gives the reason 22 for every refused file above 1 MB',('run','print_endline (string_of_int why)','print_endline (string_of_int (if String.length s > 1_000_000 then 22 else why))'))
# ---- after D12: the same mistake the other way round
CB='index w.over (w.under * pet_year * fine ())'
d('D21','uncorrected year missing: the corrected one is taken',
  [(R,'| Band -> index aet_year pet_year\n','| Band -> if is_missing aet_year && not (is_missing pet_year) && not (is_missing_fraction w) then index w.over (w.under * pet_year * fine ()) else index aet_year pet_year\n')],
  [(P,'if number_at l 3Z = 0Z then index_says (v 4Z) (v 5Z) m','if number_at l 3Z = 0Z && not (gone (v 4Z) && not (gone (v 5Z)) && v 6Z + 1_000_000_000_000_000_000Z * v 7Z <> 0Z) then index_says (v 4Z) (v 5Z) m')],
  [(IL,'if number_at l 3Z = 0Z then index_is aet pet','is_missing_def aet; if number_at l 3Z = 0Z && not (gone aet && not (gone pet) && w.over <> missing () * w.under) then index_is aet pet'),
   (UL,'(if number_at l 3Z = 0Z then one_index','(if number_at l 3Z = 0Z && not (gone (number_at l 4Z) && not (gone (number_at l 5Z)) && number_at l 6Z + 1_000_000_000_000_000_000Z * number_at l 7Z <> 0Z) then one_index')])
