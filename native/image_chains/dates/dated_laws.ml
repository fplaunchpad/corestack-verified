(* A series with dates: both statements name the same map for a day, put together the same row, refuse for the same reason, and allow one answer. *)
open File_spec
open Asked_spec
open Made_spec
open Plain
open Dated_spec
open Plain_dated

(* {1 Days and years} *)

let (year_longer @ total) (y : Bigint.t) : {u : unit | Window_spec.year_start (Bigint.add y 1Z) = Bigint.add (Window_spec.year_start y) (if is_long y then 366Z else 365Z)} =
  Window_spec.year_start_def y; Window_spec.year_start_def (Bigint.add y 1Z); is_long_def y;
  let (step @ total) (d : {d : Bigint.t | d = 4Z || d = 100Z || d = 400Z}) : {u : unit | Bigint.div y d = Bigint.add (Bigint.div (Bigint.sub y 1Z) d) (if Bigint.modulo y d = 0Z then 1Z else 0Z)} = () in
  step 4Z; step 100Z; step 400Z
let (ends @ total) (u : unit) : {u : unit | Window_spec.year_start 1_970Z = 0Z && Window_spec.year_start 2_199Z = 83_641Z && Window_spec.year_start 2_200Z = 84_006Z} =
  Window_spec.year_start_def 1_970Z; Window_spec.year_start_def 2_199Z; Window_spec.year_start_def 2_200Z
let rec (years_rise @ total) (y : Bigint.t) (z : {z : Bigint.t | Bigint.( <= ) y z}) : {u : unit | Bigint.( <= ) (Window_spec.year_start y) (Window_spec.year_start z)} =
  if Bigint.( < ) y z then begin years_rise y (Bigint.sub z 1Z); year_longer (Bigint.sub z 1Z) end else ()
[@@decreases if Bigint.( < ) y z then Bigint.sub z y else 0Z]
let rec (year_found @ total) (y : {y : Bigint.t | Bigint.( <= ) 1_970Z y && Bigint.( <= ) y 2_199Z}) (first : {f : Bigint.t | f = Window_spec.year_start y}) (d : {d : Bigint.t | Bigint.( <= ) first d && Bigint.( <= ) d 84_005Z}) :
    {u : unit | let z = year_with y first d in is_of_year z d && Bigint.( <= ) 1_970Z z && Bigint.( <= ) z 2_199Z} =
  year_with_def y first d; year_longer y; ends (); is_of_year_def (year_with y first d) d; let next = Bigint.add first (if is_long y then 366Z else 365Z) in
  if Bigint.( < ) d next || Bigint.( <= ) 2_199Z y then () else year_found (Bigint.add y 1Z) next d
[@@decreases if Bigint.( <= ) 2_199Z y then 0Z else Bigint.sub 2_199Z y]
let (one_year @ total) (y : Bigint.t) (z : Bigint.t) (d : {d : Bigint.t | is_of_year y d && is_of_year z d}) : {u : unit | y = z} =
  is_of_year_def y d; is_of_year_def z d; if Bigint.( < ) y z then years_rise (Bigint.add y 1Z) z else if Bigint.( < ) z y then years_rise (Bigint.add z 1Z) y else ()
let (year_is @ total) (y : Bigint.t) (d : {d : Bigint.t | Bigint.( <= ) 0Z d && Bigint.( <= ) d 84_005Z}) : {u : unit | is_of_year y d = Bigint.equal y (year_with 1_970Z 0Z d)} =
  ends (); year_found 1_970Z 0Z d; if is_of_year y d then one_year y (year_with 1_970Z 0Z d) d else ()

(* {1 Windows} *)

let (one_less @ total) (v : Bigint.t) (l : {l : Bigint.t | Bigint.( < ) 0Z l}) : {u : unit | Bigint.div v l = Bigint.add (Bigint.div (Bigint.sub v l) l) 1Z} =
  let q = Bigint.div v l in let r = Bigint.modulo v l in let _ : {u : unit | Bigint.sub v l = Bigint.add (Bigint.mul l (Bigint.sub q 1Z)) r} = () in ()
let rec (window_is @ total) (a : Bigint.t) (l : {l : Bigint.t | Bigint.( < ) 0Z l}) (d : {d : Bigint.t | Bigint.( <= ) a d}) : {u : unit | window_with a l d = begun a l d && Bigint.( <= ) a (begun a l d) && Bigint.( <= ) (begun a l d) d} =
  window_with_def a l d; begun_def a l d;
  if Bigint.( <= ) d (Bigint.add a l) then begin if Bigint.( <= ) d a then () else begin let v = Bigint.sub (Bigint.sub d a) 1Z in let _ : {u : unit | Bigint.div v l = 0Z} = () in () end end
  else begin
    let b = Bigint.add a l in window_is b l d; begun_def b l d; one_less (Bigint.sub (Bigint.sub d a) 1Z) l;
    let k = Bigint.div (Bigint.sub (Bigint.sub d b) 1Z) l in let _ : {u : unit | Bigint.mul l (Bigint.add k 1Z) = Bigint.add (Bigint.mul l k) l} = () in () end
[@@decreases if Bigint.( <= ) d a then 0Z else Bigint.sub d a]

(* {1 Places} *)

let[@def] placed (b : file) : bool = Series_laws.sized (body b) && extent b = 8 * (3 + front b + maps (body b) + dates b)
let (left_told @ total) (b : file) (k : int) : {u : unit | left_over b === body b && kinds_ b = Plain_made.kinds (body b) && count (body b) = (if 3 <= count b then count b - 3 else 0) && (not (0 <= k && k < count b - 3) || number (body b) k = number b (3 + k))} =
  File_laws.count_told b; left_over_def b; body_def b; kinds__def b; let n = count b - 3 in count_def (Cut (b, 3, n)); bounded_def n; number_def (Cut (b, 3, n)) k
let (places_told @ total) (b : {b : file | placed b}) :
    {u : unit | let c = maps (body b) in let n = dates b in kinds_ b = c && shots b = n && 1 <= c && c <= 1_000 && 0 <= n && n <= 1_000 && 14 <= front b && front b <= 3_000_000_000
      && count b = 3 + front b + c + n && first_year b = 3 + front b && first_shot b = 3 + front b + c && first_year b - 3 = front b && whole (left_over b) 1 = big c} =
  placed_def b; left_told b 0; let q = body b in Series_laws.sized_told q; File_laws.extent_told b; front_def b; dates_def b; shots_def b; first_shot_def b; first_year_def b; big_def (maps q)
let rec (names_long @ total) (b : {b : file | placed b}) (fine : bool) (t : {t : int | 0 <= t}) : {u : unit | long (names b fine t) = (if t < dates b then dates b - t else 0)} =
  places_told b; names_def b fine t; long_def (names b fine t); if t < dates b then names_long b fine (t + 1) else ()
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let rec (names_nth @ total) (b : {b : file | placed b}) (fine : bool) (t : {t : int | 0 <= t}) (k : {k : int | 0 <= k && k < dates b - t}) : {u : unit | nth (names b fine t) k = name_of b fine (t + k)} =
  places_told b; names_def b fine t; nth_def (names b fine t) k; if k = 0 then () else names_nth b fine (t + 1) (k - 1)
[@@decreases let k : int = k in if 0 < k then k else 0]
let (row_numbers @ total) (b : {b : file | placed b}) (k : int) :
    {u : unit | let f = front b in let n = dates b in let r = row b in count r = f + n && extent r = 8 * (f + n) && number r k = (if k < 0 || f + n <= k then 0 else if k < f then number b (3 + k) else name_of b (dates_fine b) (k - f))} =
  places_told b; row_def b; let fine = dates_fine b in names_long b fine 0; let l = names b fine 0 in let r = row b in count_def r; count_def (Given l); extent_def r; Row_laws.cut_told b 3 (front b) k; bounded_def (front b + dates b); number_def r k;
  if front b <= k && k < front b + dates b then begin number_def (Given l) (k - front b); names_nth b fine 0 (k - front b) end else ()

(* {1 The map of a day} *)

let rec (map_is @ total) (b : {b : file | placed b}) (d : {d : Bigint.t | Bigint.( <= ) 0Z d && Bigint.( <= ) d 84_005Z}) (y : {y : Bigint.t | y = year_with 1_970Z 0Z d}) (c : {c : int | 0 <= c}) :
    {u : unit | let k = first_of_year b y c in map_with b d c = (if k = kinds_ b then 0 else k + 1) && 0 <= k && k <= kinds_ b && (k = kinds_ b || Bigint.equal (big (year_of b k)) y)} =
  places_told b; map_with_def b d c; first_of_year_def b y c; ends (); year_found 1_970Z 0Z d;
  if c < maps (body b) then begin
    let k = 3 + front b + c in year_of_def b c; big_def (number b k); File_laws.number_is b k; year_is (big (year_of b c)) d; if is_of_year (big (year_of b c)) d then () else map_is b d y (c + 1) end else ()
[@@decreases let c : int = c in let n : int = maps (body b) in if 0 <= c && c < n then n - c else 0]
let[@def] dates_right (b : file) : bool = placed b && dates_fine b
let (day_told @ total) (b : {b : file | dates_right b}) (t : {t : int | 0 <= t && t < dates b}) :
    {u : unit | let a = whole b 1 in let l = whole b 2 in let d = whole b (first_shot b + t) in a = big (number b 1) && l = big (number b 2) && d = big (day_of b t) && Bigint.( <= ) 0Z a && Bigint.( <= ) a d && Bigint.( <= ) d 84_005Z && Bigint.( < ) 0Z l} =
  dates_right_def b; places_told b; dates_fine_def b; day_of_def b t; let s = 3 + front b + maps (body b) in Layout_laws.fit_at b s (dates b) (number b 1) 84_005 false t; fits_def (number b 1) 0 84_005 false; fits_def (number b 2) 1 366 false;
  fits_def (number b (s + t)) (number b 1) 84_005 false; big_def (number b 1); big_def (number b 2); big_def (day_of b t); File_laws.number_is b 1; File_laws.number_is b 2; File_laws.number_is b (s + t)
(* The window, the year and the map of image [t]. *)
let (crop_told @ total) (b : {b : file | dates_right b}) (t : {t : int | 0 <= t && t < dates b}) :
    {u : unit | let y = crop_year b t in let k = first_of_year b y 0 in map_for b t = (if k = kinds_ b then 0 else k + 1) && no_map b t = (map_for b t = 0) && 0 <= map_for b t && map_for b t <= maps (body b)
      && (map_for b t = 0 || (Bigint.equal (big (year_of b (map_for b t - 1))) y && is_of_year (big (year_of b (map_for b t - 1))) (begun (big (number b 1)) (big (number b 2)) (big (day_of b t)))))} =
  dates_right_def b; places_told b; day_told b t; let a = whole b 1 in let l = whole b 2 in let d = whole b (first_shot b + t) in window_is a l d; crop_year_def b t; map_for_def b t; no_map_def b t; let s = begun a l d in let y = crop_year b t in
  map_is b s y 0; if map_for b t = 0 then () else year_is (big (year_of b (map_for b t - 1))) s

(* {1 The same row, and the same reason} *)

let rec (names_are @ total) (b : {b : file | placed b}) (fine : {f : bool | f = dates_fine b}) (wrong : {w : bool | w = not fine}) (t : {t : int | 0 <= t}) : {u : unit | names b fine t === map_numbers b wrong t} =
  places_told b; names_def b fine t; map_numbers_def b wrong t; dates_right_def b;
  if t < dates b then begin name_of_def b fine t; if fine then crop_told b t else (); names_are b fine wrong (t + 1) end else ()
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let rec (year_before @ total) (b : {b : file | placed b}) (y : {y : int | 1_970 <= y && y <= 2_199}) (c : {c : int | 0 <= c}) (n : {n : int | c <= n && n < maps (body b) && year_of b n = y}) :
    {u : unit | let k = first_of_year b (big y) c in c <= k && k <= n && year_of b k = y} =
  places_told b; first_of_year_def b (big y) c; big_def y; year_of_def b c; File_laws.number_is b (3 + front b + c); if year_of b c = y then () else year_before b y (c + 1) n
[@@decreases let c : int = c in let n : int = n in if c < n then n - c else 0]
let rec (has_told @ total) (b : file) (y : int) (c : int) (k : {k : int | 0 <= k && k < c && year_of b k = y}) : {u : unit | has_year b y c} =
  has_year_def b y c; if k = c - 1 then () else has_told b y (c - 1) k
[@@decreases let c : int = c in if 0 < c then c else 0]
let rec (before_all @ total) (b : {b : file | placed b}) (y : {y : int | 1_970 <= y && y <= 2_199}) (n : {n : int | 0 <= n && n < maps (body b) && first_of_year b (big y) 0 = n}) (c : {c : int | c <= n}) : {u : unit | not (has_year b y c)} =
  has_year_def b y c; if 0 < c then begin if year_of b (c - 1) = y then year_before b y 0 (c - 1) else (); before_all b y n (c - 1) end else ()
[@@decreases let c : int = c in if 0 < c then c else 0]
let rec (years_are @ total) (b : {b : file | placed b}) (n : {n : int | n <= maps (body b)}) : {u : unit | wrong_year b n = not (years_fine b n)} =
  places_told b; wrong_year_def b n; years_fine_def b n;
  if 0 < n then begin
    let c = n - 1 in let y = year_of b c in let k = 3 + front b + c in years_are b c; year_of_def b c; fits_def y 1_970 2_199 false; Figure_laws.near_def 1_970; Figure_laws.near_def 2_199; Figure_laws.outside_told b k 1_970 2_199; big_def y;
    if fits y 1_970 2_199 false then begin year_before b y 0 c; let j = first_of_year b (big y) 0 in if j = c then before_all b y c c else has_told b y c j end else () end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (dates_are @ total) (b : {b : file | placed b}) : {u : unit | wrong_date b = not (dates_fine b)} =
  places_told b; wrong_date_def b; dates_fine_def b; Figure_laws.near_def 0; Figure_laws.near_def 1; Figure_laws.near_def 366; Figure_laws.near_def 84_005; Figure_laws.outside_told b 1 0 84_005; Figure_laws.outside_told b 2 1 366; years_are b (maps (body b));
  fits_def (number b 1) 0 84_005 false; fits_def (number b 2) 1 366 false; let a = number b 1 in Figure_laws.near_def a; if fits a 0 84_005 false then Figure_laws.some_told b (first_shot b) (dates b) a 84_005 else ()
let (row_is @ total) (b : {b : file | placed b}) : {u : unit | asked b === row b} = places_told b; dates_are b; row_def b; asked_def b; names_are b (dates_fine b) (wrong_date b) 0
let rec (mapped_are @ total) (b : {b : file | dates_right b}) (n : {n : int | n <= dates b}) : {u : unit | some_unmapped b n = not (all_mapped b n)} =
  some_unmapped_def b n; all_mapped_def b n; if 0 < n then begin crop_told b (n - 1); mapped_are b (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (reason_told @ total) (b : file) : {u : unit | Bigint.equal (why b) (Bigint.of_int (dated_refusal b))} =
  why_def b; dated_refusal_def b; left_told b 0; left_told b 4; let r = body b in File_laws.number_is b 0; File_laws.number_is r 0; File_laws.number_is r 4;
  if 13 <= count r then begin
    Series_laws.size_reason r; Series_laws.sized_def r; Series_laws.reason_told r; Plain_made.series_reason_def r; placed_def b;
    if Series_laws.sized r then begin
      Series_laws.needs_told r; Series_laws.sized_told r; front_def b; dates_def b; Series_laws.inner_told r 0; File_laws.extent_told b;
      if placed b then begin
        places_told b; row_is b; row_numbers b 0; Series_laws.reason_told (row b); dates_are b; dates_right_def b; if dates_fine b then mapped_are b (dates b) else () end else () end else () end else ()

(* {1 The answer} *)

let[@def] accepted (b : file) : bool = dated_refusal b = 0
let (sized_or_refused @ total) (q : {q : file | 13 <= count q}) : {u : unit | Series_laws.sized q || series_refusal q = 11 || series_refusal q = 2} = Series_laws.sized_def q; series_refusal_def q
let (accepted_told @ total) (b : {b : file | accepted b}) : {u : unit | dates_right b && placed b && dates_fine b && all_mapped b (dates b) && Series_laws.accepted_series (row b)} =
  accepted_def b; dated_refusal_def b; placed_def b; dates_right_def b; sized_or_refused (body b); places_told b; row_numbers b 4; left_told b 4; Series_laws.accepted_series_def (row b); if dates_fine b then () else ()
let rec (mapped_told @ total) (b : file) (n : {n : int | all_mapped b n}) (t : {t : int | 0 <= t && t < n}) : {u : unit | map_for b t <> 0} =
  all_mapped_def b n; if t = n - 1 then () else mapped_told b (n - 1) t
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (years_right @ total) (b : {b : file | accepted b}) (t : {t : int | 0 <= t}) (rest : Pixel_spec.field list) : {u : unit | years_told b t (years_from b t rest) === Some rest} =
  accepted_told b; places_told b; let a = years_from b t rest in years_from_def b t rest; years_told_def b t a;
  if t < dates b then begin mapped_told b (dates b) t; crop_told b t; is_number_def (Pixel_spec.Number (big (year_of b (map_for b t - 1)))) (crop_year b t); years_right b (t + 1) rest end else ()
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let rec (one_years @ total) (b : {b : file | accepted b}) (t : {t : int | 0 <= t}) (a : Pixel_spec.field list) : {u : unit | match years_told b t a with None -> true | Some rest -> a === years_from b t rest} =
  accepted_told b; places_told b; years_told_def b t a; (match years_told b t a with None -> () | Some rest -> years_from_def b t rest);
  if t < dates b then (match a with [] -> () | f :: later -> if is_number f (crop_year b t) then begin mapped_told b (dates b) t; crop_told b t; Figure_laws.one_number (crop_year b t) f; one_years b (t + 1) later end else ()) else ()
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let (fields_told @ total) (b : file) : {u : unit | answer_says b (dated_fields b)} =
  let a = dated_fields b in dated_fields_def b; answer_says_def b a; reason_told b; let r = Bigint.of_int (dated_refusal b) in is_number_def (Pixel_spec.Number r) (why b); is_number_def (Pixel_spec.Number 0Z) (why b); accepted_def b;
  if dated_refusal b <> 0 then () else begin accepted_told b; row_is b; let s = series_fields (row b) in years_right b 0 s; Series_laws.series_told (row b) end
let (one_fields @ total) (b : file) (a : {a : Pixel_spec.field list | answer_says b a}) : {u : unit | a === dated_fields b} =
  dated_fields_def b; answer_says_def b a; reason_told b; accepted_def b;
  match a with
  | [] -> ()
  | f :: rest ->
    Figure_laws.one_number (why b) f;
    if dated_refusal b <> 0 then () else begin accepted_told b; row_is b; one_years b 0 rest; (match years_told b 0 rest with None -> () | Some series -> Series_laws.one_series (row b) series) end
let (everything @ total) (b : Number_spec.bytes) : {u : unit | right b (dated_fields (Stored b)) (output b)} =
  let f = Stored b in output_def b; right_def b (dated_fields f) (output b); fields_told f; Text_laws.lines_told (dated_fields f)
(* Two texts that are right for a file are the same, character by character, refusals included. *)
let (only_one @ total) (b : Number_spec.bytes) (a : Pixel_spec.field list) (o : {o : int list | right b a o}) (c : Pixel_spec.field list) (z : {z : int list | right b c z}) : {u : unit | o === z && a === c} =
  right_def b a o; right_def b c z; let f = Stored b in one_fields f a; one_fields f c; Text_laws.one_lines a o; Text_laws.one_lines c z

(* {1 The hand-over}  The row has the numbers of the file, and image [t] names the map whose year has the first day of its window. That year is given out. *)

let (map_handed_over @ total) (b : {b : file | accepted b}) (t : {t : int | 0 <= t && t < dates b}) :
    {u : unit | let r = row b in let c = map_of r t in let q = body b in names_start r = names_start q && maps r = maps q && images (inner r) = dates b && c = map_for b t - 1 && 0 <= c && c < maps q
      && is_of_year (big (year_of b c)) (begun (big (number b 1)) (big (number b 2)) (big (day_of b t)))} =
  accepted_told b; places_told b; crop_told b t; mapped_told b (dates b) t; let r = row b in let q = body b in Series_laws.series_accepted r; Series_laws.shape_told r; Series_laws.sized_told r; placed_def b; Series_laws.sized_told q; front_def b; dates_def b;
  let i = inner r in let j = inner q in
  let (same @ total) (k : {k : int | 0 <= k && k < names_start q}) : {u : unit | number i k = number j k} = row_numbers b (4 + k); Series_laws.inner_told r k; Series_laws.inner_told q k; left_told b (4 + k) in
  Series_laws.sized_def q; Series_laws.sized_def r; same 1; same 2; same 3; pixels_def i; pixels_def j; groups_def i; groups_def j; images_def i; images_def j; row_numbers b 1; left_told b 1; maps_def r; maps_def q;
  Row_laws.lists_same i j (groups j) (fun k -> same k); weights_start_def i; weights_start_def j; maps_start_def r; maps_start_def q; names_start_def r; names_start_def q; map_of_def r t; Series_laws.inner_told r (names_start r + t); row_numbers b (4 + names_start r + t);
  name_of_def b (dates_fine b) t
