(* Entry 58, kharif-area-sown-percent: the land with a crop in kharif, in percent of the usual one.

   The usual land is the mean of the first eight maps, those of 2017 to 2024. Both are areas of the same pixels, the common
   land of the season: those with data in each of the eight years and in the year of the season. The areas are added up by
   [Two_codes.both], which calls [Areas.Kernel], and the class of drought is that of [Drought_kernel.sown_land]. *)
open Values
open Two_codes

(* {1 What is accepted} *)

(* One map for each year from 2017 on, the area of a pixel of each row, and the place of the season in the maps. *)
type input = { maps : int iarray iarray iarray; ground : int iarray; season : int }

(* The pixel outside in one map is outside in the other. *)
let[@def] like (a : int iarray) (i : int) (v : int) = (v < 0) = (item a i < 0)
let[@def] row_like (m : int iarray iarray) (r : int) (row : int iarray) =
  if 0 <= r && r < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = r in
    let a : int iarray = Iarray.Refined.get m j in
    Iarray.length row = Iarray.length a && Fill.every (like a) row 0 (Iarray.length row)
  else false

(* A map that [Two_codes] accepts, of the same land as [first]. *)
let[@def] map_fits (first : int iarray iarray) (ground : int iarray) (_ : int) (m : int iarray iarray) =
  good { values = m; ground } && Iarray.length m = Iarray.length first && Fill.every (row_like first) m 0 (Iarray.length m)

(* At least eight maps of the same land, and a season among them. *)
let[@def] accepted (i : input) =
  let n : int = Iarray.length i.maps in
  8 <= n && 0 <= i.season && i.season < n
  && (if 0 < n then
        let j : {k : int | 0 <= k && k < Iarray.length i.maps} = 0 in
        let first : int iarray iarray = Iarray.Refined.get i.maps j in
        Fill.every (map_fits first i.ground) i.maps 0 n
      else false)

(* {1 Definition} *)

(* What the maps have at year [j], row [r] and place [k]. *)
let[@def] rows_at (i : input) (j : int) = match Vox_iarray.at i.maps j with Some m -> Iarray.length m | None -> 0
let[@def] length_at (i : input) (j : int) (r : int) = match Vox_iarray.at i.maps j with Some m -> length_of m r | None -> 0
let[@def] value_at (i : input) (j : int) (r : int) (k : int) = match Vox_iarray.at i.maps j with Some m -> value_of m r k | None -> -1

let[@def] has_data (v : int) = 1 <= v && v <= 13
(* One crop in kharif, two crops or three: they have a crop in kharif. *)
let[@def] is_kharif (v : int) = v = 8 || v = 10 || v = 11

(* The pixel has data in each of the first [n] years. *)
let[@def] rec data_before (i : input) (r : int) (k : int) (n : int) =
  if 0 < n then data_before i r k (n - 1) && has_data (value_at i (n - 1) r k) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_common (i : input) (r : int) (k : int) = data_before i r k 8 && has_data (value_at i i.season r k)

(* Which pixels are counted: all inside in the year of the season, with data or without; the common land of the season;
   or the common land with a crop in kharif in year [j]. *)
type part = All | Common | Sown of int

let[@def] in_part (i : input) (p : part) (r : int) (k : int) =
  match p with
  | All -> 0 <= value_at i i.season r k
  | Common -> is_common i r k
  | Sown j -> is_common i r k && is_kharif (value_at i j r k)

(* The area of the pixels that count among the first [n] of row [r], and over the first [n] rows. *)
let[@def] rec row_part (i : input) (p : part) (r : int) (n : int) =
  if 0 < n then row_part i p r (n - 1) + (if in_part i p r (n - 1) then item i.ground r else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec rows_part (i : input) (p : part) (n : int) =
  if 0 < n then rows_part i p (n - 1) + row_part i p (n - 1) (length_at i 0 (n - 1)) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] part_area (i : input) (p : part) = rows_part i p (rows_at i 0)

let[@def] sown (i : input) (j : int) = part_area i (Sown j)

let[@def] rec sown_in (i : input) (n : int) = if 0 < n then sown_in i (n - 1) + sown i (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* 5,000 square kilometres. A percent of more can be too large for a machine number. *)
let[@def] fits (i : input) (j : int) = sown i j <= 50_000_000_000_000

let[@def] rec all_fit (i : input) (n : int) = if 0 < n then all_fit i (n - 1) && fits i (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

module Exact = struct
  open Bigint
  (* [q] is the part [s] of the eighth of [all], in hundredths of a percent, rounded down. *)
  let[@def] is_percent (s : int) (all : int) (q : int) =
    of_int q * of_int all <= 80_000Z * of_int s && 80_000Z * of_int s < (of_int q + 1Z) * of_int all
end

(* [now] is the land sown in the season and [eight] that of the eight years together, in square centimetres, both on the
   common land. [level] is the drought class of the area sown: 0 none, 1 moderate, 2 severe. *)
type figure = { now : int; eight : int; percent : int; level : int }

(* The years are looked at in turn: the eight from 2017 on, and then the season when it is a later one. It is the turn of
   year [j] when the areas of all before it fit. *)
let[@def] turn (i : input) (j : int) = (0 <= j && j < 8 && all_fit i j) || (8 <= j && j = i.season && all_fit i 8)

(* The area of the common land of the season, and that of all land in the year of the season. *)
type extent = { common : int; all : int }

type found =
  | No_common        (* the common land has no area, so there is nothing to compare *)
  | Large of int     (* the first year with more than 5,000 square kilometres sown on the common land *)
  | Never            (* nothing is sown on the common land in any of the eight years, so the usual area is 0 *)
  | Percent of figure

type answer =
  | Refused          (* the maps, the areas or the season are not as in [accepted] *)
  | Found of extent * found

let[@def] is_found (i : input) (f : found) =
  match f with
  | No_common -> part_area i Common = 0
  | Large j -> 0 < part_area i Common && turn i j && not (fits i j)
  | Never -> 0 < part_area i Common && all_fit i 8 && fits i i.season && sown_in i 8 = 0
  | Percent f ->
    0 < part_area i Common && all_fit i 8 && fits i i.season
    && f.now = sown i i.season && f.eight = sown_in i 8 && 0 < f.eight && 0 <= f.percent
    && Exact.is_percent f.now f.eight f.percent && f.level = Drought_spec.sown_level (8 * f.now) f.eight

let[@def] defined (i : input) (a : answer) =
  match a with
  | Refused -> not (accepted i)
  | Found (l, f) -> accepted i && l.common = part_area i Common && l.all = part_area i All && is_found i f

(* {1 Checks} *)

let (is_like @ total) (a : int iarray) (row : int iarray) : {b : bool | b = Fill.every (like a) row 0 (Iarray.length row)} =
  Helpers.check (like a) row (fun k -> let v = Iarray.Refined.get row k in ghost_ (like_def a k v); (v < 0) = (get a k < 0)) 0

let (check_map @ total) (first : int iarray iarray) (ground : int iarray) (j : int) (m : int iarray iarray) : {b : bool | b = map_fits first ground j m} =
  ghost_ (map_fits_def first ground j m);
  check_good { values = m; ground } && Iarray.length m = Iarray.length first
  && Helpers.check (row_like first) m (fun r ->
    let row = Iarray.Refined.get m r in
    ghost_ (row_like_def first r row);
    if r < Iarray.length first then begin
      let a = Iarray.Refined.get first r in Iarray.length row = Iarray.length a && is_like a row end else false) 0

let (check_accepted @ total) (i : input) : {b : bool | b = accepted i} =
  ghost_ (accepted_def i);
  let n = Iarray.length i.maps in
  8 <= n && 0 <= i.season && i.season < n
  && (let first = Iarray.Refined.get i.maps 0 in
      Helpers.check (map_fits first i.ground) i.maps (fun j -> check_map first i.ground j (Iarray.Refined.get i.maps j)) 0)

(* {1 The values at a place} *)

let (map_good @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) :
    {u : unit | good { values = Iarray.Refined.get i.maps j; ground = i.ground }} =
  let m = Iarray.Refined.get i.maps j in let first = Iarray.Refined.get i.maps 0 in
  accepted_def i; Fill.every_at (map_fits first i.ground) i.maps j 0 (Iarray.length i.maps); map_fits_def first i.ground j m

(* The values of a good map, at a place of a row. *)
let (value_there @ total) (p : {p : plot | good p}) (r : {r : int | 0 <= r && r < Iarray.length p.values}) (k : int) :
    {u : unit | (let row = Iarray.Refined.get p.values r in
      length_of p.values r = Iarray.length row && value_of p.values r k = item row k && (k < 0 || Iarray.length row <= k || -1 <= item row k))} =
  let row = Iarray.Refined.get p.values r in
  good_def p; Vox_iarray.at_get p.values r; length_of_def p.values r; value_of_def p.values r k;
  Fill.every_at (row_fits (width p.values)) p.values r 0 (Iarray.length p.values); row_fits_def (width p.values) r row;
  if 0 <= k && k < Iarray.length row then begin Fill.every_at value_fits row k 0 (Iarray.length row); value_fits_def k (Iarray.Refined.get row k); item_def row k end else ()

let (value @ total) (i : input) (j : int) (r : int) (k : int) : {v : int | v = value_at i j r k} =
  ghost_ (value_at_def i j r k);
  if 0 <= j && j < Iarray.length i.maps then begin
    let m = Iarray.Refined.get i.maps j in
    ghost_ (Vox_iarray.at_get i.maps j; value_of_def m r k);
    if 0 <= r && r < Iarray.length m then begin
      let row = Iarray.Refined.get m r in ghost_ (Vox_iarray.at_get m r); get row k end
    else begin ghost_ (Vox_iarray.at_outside m r); -1 end
  end else begin ghost_ (Vox_iarray.at_outside i.maps j); -1 end

let rec (check_data @ total) (i : input) (r : int) (k : int) (n : {n : int | 0 <= n}) : {b : bool | b = data_before i r k n} =
  ghost_ (data_before_def i r k n);
  if n = 0 then true
  else begin
    let v = value i (n - 1) r k in
    ghost_ (has_data_def v);
    1 <= v && v <= 13 && check_data i r k (n - 1)
  end
[@@decreases let n : int = n in n]

(* {1 A part of the land as a map}  It has 1 at the pixels that count and -1, outside, at all others. So the area of the
   part is an area that [Two_codes.both] gives. *)

let[@def] mark_is (i : input) (p : part) (r : int) (k : int) (v : int) = v = (if in_part i p r k then 1 else -1)
let[@def] marks_are (i : input) (p : part) (r : int) (row : int iarray) =
  Iarray.length row = length_at i 0 r && Fill.every (mark_is i p r) row 0 (Iarray.length row)


let[@def] marked (i : input) (p : part) (m : int iarray iarray) = Iarray.length m = rows_at i 0 && Fill.every (marks_are i p) m 0 (Iarray.length m)

let (mark @ total) (i : {i : input | accepted i}) (p : part)
    (counted : ((r : {r : int | 0 <= r && r < rows_at i 0}) -> (k : {k : int | 0 <= k && k < length_at i 0 r}) -> {b : bool | b = in_part i p r k}) @ total) : {m : int iarray iarray | marked i p m} =
  ghost_ (accepted_def i);
  let first = Iarray.Refined.get i.maps 0 in
  ghost_ (rows_at_def i 0; Vox_iarray.at_get i.maps 0);
  let m = Fill.tabulate (marks_are i p) (Iarray.length first) (fun r ->
    let row = Iarray.Refined.get first r in
    ghost_ (length_at_def i 0 r; length_of_def first r; Vox_iarray.at_get first r);
    let n = Iarray.length row in
    let made = Fill.tabulate (mark_is i p r) n (fun k ->
      let v = if counted r k then 1 else -1 in ghost_ (mark_is_def i p r k v); v) row in
    ghost_ (marks_are_def i p r made); made) first in
  ghost_ (marked_def i p m); m

(* The area of the marks is that of the part, row by row. *)
let rec (row_marks @ total) (i : input) (p : part) (r : int) (row : {row : int iarray | Fill.every (mark_is i p r) row 0 (Iarray.length row)})
    (n : {n : int | 0 <= n && n <= Iarray.length row}) : {u : unit | row_area (Either (1, 2)) row (item i.ground r) n = row_part i p r n} =
  row_area_def (Either (1, 2)) row (item i.ground r) n; row_part_def i p r n;
  if n = 0 then () else begin
    let v = Iarray.Refined.get row (n - 1) in
    row_marks i p r row (n - 1); item_def row (n - 1);
    Fill.every_at (mark_is i p r) row (n - 1) 0 (Iarray.length row); mark_is_def i p r (n - 1) v; counts_def (Either (1, 2)) v
  end
[@@decreases let n : int = n in n]

let rec (area_marks @ total) (i : input) (p : part) (m : {m : int iarray iarray | marked i p m}) (n : {n : int | 0 <= n && n <= Iarray.length m}) :
    {u : unit | area (Either (1, 2)) { values = m; ground = i.ground } n = rows_part i p n} =
  let plot = { values = m; ground = i.ground } in
  marked_def i p m; area_def (Either (1, 2)) plot n; rows_part_def i p n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < Iarray.length m} = n - 1 in
    let row = Iarray.Refined.get m r in
    area_marks i p m r; in_row_def (Either (1, 2)) plot r;
    Fill.every_at (marks_are i p) m r 0 (Iarray.length m); marks_are_def i p r row; row_marks i p r row (Iarray.length row)
  end
[@@decreases let n : int = n in n]

let rec (marks_fit @ total) (i : input) (p : part) (r : int) (row : {row : int iarray | Fill.every (mark_is i p r) row 0 (Iarray.length row)})
    (k : {k : int | 0 <= k && k <= Iarray.length row}) : {u : unit | Fill.every value_fits row k (Iarray.length row)} =
  Fill.every_def value_fits row k (Iarray.length row);
  if k = Iarray.length row then () else begin
    let v = Iarray.Refined.get row k in
    Vox_iarray.at_get row k; Fill.every_at (mark_is i p r) row k 0 (Iarray.length row); mark_is_def i p r k v; value_fits_def k v; marks_fit i p r row (k + 1)
  end
[@@decreases let k : int = k in let n : int = Iarray.length row in if k < n then n - k else 0]

(* All rows of an accepted map have the length of the first. *)
let (one_width @ total) (i : {i : input | accepted i}) (r : {r : int | 0 <= r && r < rows_at i 0}) :
    {u : unit | length_at i 0 r = length_at i 0 0 && 0 <= length_at i 0 r && length_at i 0 r <= 40_000} =
  accepted_def i; map_good i 0; rows_at_def i 0; Vox_iarray.at_get i.maps 0; length_at_def i 0 r; length_at_def i 0 0;
  let m = Iarray.Refined.get i.maps 0 in
  let p = { values = m; ground = i.ground } in
  good_def p; first_length m; length_of_def m r; Vox_iarray.at_get m r;
  let row = Iarray.Refined.get m r in
  Fill.every_at (row_fits (width m)) m r 0 (Iarray.length m); row_fits_def (width m) r row

let (marks_good @ total) (i : {i : input | accepted i}) (p : part) (m : {m : int iarray iarray | marked i p m}) :
    {u : unit | good { values = m; ground = i.ground }} =
  marked_def i p m; accepted_def i; map_good i 0; rows_at_def i 0; Vox_iarray.at_get i.maps 0;
  good_def { values = Iarray.Refined.get i.maps 0; ground = i.ground }; good_def { values = m; ground = i.ground };
  first_length m; length_of_def m 0;
  let n = Iarray.length m in
  let (row_says @ total) (r : {r : int | 0 <= r && r < Iarray.length m}) : {u : unit | Iarray.length (Iarray.Refined.get m r) = length_at i 0 0} =
    let row = Iarray.Refined.get m r in Fill.every_at (marks_are i p) m r 0 n; marks_are_def i p r row; one_width i r in
  (if 0 < n then begin row_says 0; Vox_iarray.at_get m 0; one_width i 0 end else Vox_iarray.at_outside m 0);
  Fill.every_from (row_fits (width m)) m 0 n (fun r ->
    let row = Iarray.Refined.get m r in
    row_says r; Vox_iarray.at_get m r; Fill.every_at (marks_are i p) m r 0 n; marks_are_def i p r row; marks_fit i p r row 0; row_fits_def (width m) r row)

(* {1 The areas of a season} *)

let (area_of_marks @ total) (space : space) (i : {i : input | accepted i}) (p : part) (m : {m : int iarray iarray | marked i p m}) :
    {a : int | a = part_area i p && 0 <= a} =
  let plot = { values = m; ground = i.ground } in
  ghost_ (marks_good i p m; marked_def i p m; area_marks i p m (Iarray.length m); part_area_def i p; area_tally (Either (1, 2)) plot (Iarray.length m));
  match both space 1 2 plot with
  | Some f -> ghost_ (right_def 1 2 plot (Some f); is_figure_def 1 2 plot f); f.cm2
  | None -> ghost_ (right_def 1 2 plot None); 0

let (common_marks @ total) (i : {i : input | accepted i}) : {m : int iarray iarray | marked i Common m} =
  let p : part = Common in
  mark i p (fun r k ->
    ghost_ (in_part_def i p r k; is_common_def i r k);
    let v = value i i.season r k in
    ghost_ (has_data_def v);
    1 <= v && v <= 13 && check_data i r k 8)

let (all_area @ total) (space : space) (i : {i : input | accepted i}) : {a : int | a = part_area i All && 0 <= a} =
  let p : part = All in
  area_of_marks space i p (mark i p (fun r k -> ghost_ (in_part_def i p r k); 0 <= value i i.season r k))

(* The land sown in year [j]. [c] has the common land. *)
let (sown_area @ total) (space : space) (i : {i : input | accepted i}) (c : {c : int iarray iarray | marked i Common c}) (j : int) :
    {a : int | a = sown i j && 0 <= a} =
  let p : part = Sown j in
  ghost_ (sown_def i j; marked_def i Common c);
  area_of_marks space i p (mark i p (fun r k ->
    let row = Iarray.Refined.get c r in
    ghost_ (Fill.every_at (marks_are i Common) c r 0 (Iarray.length c); marks_are_def i Common r row);
    let v = Iarray.Refined.get row k in
    ghost_ (Fill.every_at (mark_is i Common r) row k 0 (Iarray.length row); mark_is_def i Common r k v; in_part_def i Common r k; in_part_def i p r k);
    v = 1 && (let w = value i j r k in ghost_ (is_kharif_def w); w = 8 || w = 10 || w = 11)))

(* {1 The percent of two areas}  [now] and [eight] as in [figure]. *)

type surface = {a : int | 0 <= a && a <= 50_000_000_000_000}

let (percent_of @ total) (now : surface) (eight : {a : int | 0 < a && a <= 400_000_000_000_000}) :
    {q : int | 0 <= q && Exact.is_percent now eight q} =
  let top = Bigint.mul 80_000Z (Bigint.of_int now) in
  let q = Bigint.div top (Bigint.of_int eight) in
  ghost_ (
    let _ : {u : unit | 0Z <= q && q <= top} = () in
    let _ : {u : unit | top <= 4_000_000_000_000_000_000Z} = () in
    ());
  match Bigint.to_int_opt q with
  | Some q -> ghost_ (Exact.is_percent_def now eight q); q
  | None -> 0

(* {1 The program} *)

type sum = Whole of int | Stopped of int

(* The first eight years, one after the other. *)
let rec (eight_years @ total) (space : space) (i : {i : input | accepted i && 0 < part_area i Common}) (c : {c : int iarray iarray | marked i Common c})
    (n : {n : int | 0 <= n && n <= 8 && all_fit i n}) (s : {s : int | s = sown_in i n && 0 <= s && s <= n * 50_000_000_000_000}) :
    {r : sum | match r with
      | Whole s -> all_fit i 8 && s = sown_in i 8 && 0 <= s && s <= 400_000_000_000_000
      | Stopped j -> is_found i (Large j)} =
  if n = 8 then Whole s
  else begin
    let a = sown_area space i c n in
    ghost_ (fits_def i n; all_fit_def i (n + 1); sown_in_def i (n + 1); is_found_def i (Large n); turn_def i n);
    if a > 50_000_000_000_000 then Stopped n else eight_years space i c (n + 1) (s + a)
  end
[@@decreases let n : int = n in 8 - n]

let rec (fit_at @ total) (i : input) (n : int) (j : {j : int | 0 <= j && j < n && all_fit i n}) : {u : unit | fits i j} =
  all_fit_def i n; if j = n - 1 then () else fit_at i (n - 1) j
[@@decreases let n : int = n in if 0 < n then n else 0]

let (find @ total) (space : space) (i : {i : input | accepted i}) (c : {c : int iarray iarray | marked i Common c})
    (common : {a : int | a = part_area i Common && 0 <= a}) : {f : found | is_found i f} =
  if common = 0 then begin ghost_ (is_found_def i No_common); No_common end
  else begin
    ghost_ (all_fit_def i 0; sown_in_def i 0);
    match eight_years space i c 0 0 with
    | Stopped j -> Large j
    | Whole eight ->
      let now = sown_area space i c i.season in
      ghost_ (accepted_def i; fits_def i i.season; turn_def i i.season; if i.season < 8 then fit_at i 8 i.season else ());
      if now > 50_000_000_000_000 then begin ghost_ (is_found_def i (Large i.season)); Large i.season end
      else if eight = 0 then begin ghost_ (is_found_def i Never); Never end
      else begin
        let percent = percent_of now eight in
        let level = Drought_kernel.sown_land (8 * now) eight in
        let f = { now; eight; percent; level } in
        ghost_ (is_found_def i (Percent f));
        Percent f
      end
  end

let (sown_percent @ total) (space : space) (i : input) : {a : answer | defined i a} =
  if check_accepted i then begin
    let c = common_marks i in
    let common = area_of_marks space i Common c in
    let l = { common; all = all_area space i } in
    let f = find space i c common in
    ghost_ (defined_def i (Found (l, f)));
    Found (l, f)
  end else begin ghost_ (defined_def i Refused); Refused end

(* {1 A second time, on the values of the maps} *)

(* A value is outside, no data ([Two_codes.is_gap]) or a class. *)
let[@def] is_class (i : input) (j : int) (r : int) (k : int) = let v : int = value_at i j r k in v <> -1 && not (is_gap v)

(* The years written out: a pixel that has a class in each of the eight and in the season. *)
let[@def] is_compared (i : input) (r : int) (k : int) =
  is_class i 0 r k && is_class i 1 r k && is_class i 2 r k && is_class i 3 r k && is_class i 4 r k && is_class i 5 r k && is_class i 6 r k
  && is_class i 7 r k && is_class i i.season r k

let[@def] is_counted (i : input) (p : part) (r : int) (k : int) =
  match p with
  | All -> value_at i i.season r k <> -1
  | Common -> is_compared i r k
  | Sown j -> (match value_at i j r k with 8 | 10 | 11 -> is_compared i r k | _ -> false)

(* The number of these pixels in a row, and that number times the area of a pixel, over all rows. *)
let[@def] rec pixels_in (i : input) (p : part) (r : int) (n : int) =
  if n <= 0 then 0 else if is_counted i p r (n - 1) then 1 + pixels_in i p r (n - 1) else pixels_in i p r (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec square_cm (i : input) (p : part) (n : int) : Bigint.t =
  if n <= 0 then 0Z
  else Bigint.add (Bigint.mul (Bigint.of_int (item i.ground (n - 1))) (Bigint.of_int (pixels_in i p (n - 1) (length_at i 0 (n - 1))))) (square_cm i p (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] cm_of (i : input) (p : part) : Bigint.t = square_cm i p (rows_at i 0)
let[@def] land_of (i : input) (j : int) : Bigint.t = cm_of i (Sown j)

(* Year [j] when it is among the first [n]. *)
let[@def] upto (i : input) (n : int) (j : int) : Bigint.t = if j < n then land_of i j else 0Z
(* The eight years written out. *)
module Eight = struct
  open Bigint
  let[@def] first (i : input) (n : int) : Bigint.t =
    upto i n 0 + upto i n 1 + upto i n 2 + upto i n 3 + upto i n 4 + upto i n 5 + upto i n 6 + upto i n 7
  let[@def] all (i : input) : Bigint.t =
    land_of i 0 + land_of i 1 + land_of i 2 + land_of i 3 + land_of i 4 + land_of i 5 + land_of i 6 + land_of i 7
end

module Said = struct
  open Bigint
  (* A hundredth of a percent of the mean is [mean / 10,000], and there are [q] whole ones in the land of the season. *)
  let[@def] percent (season : Bigint.t) (eight : Bigint.t) (q : int) =
    let mean_80_000 : Bigint.t = eight in
    0Z < eight && 0Z <= of_int q && of_int q * mean_80_000 <= 80_000Z * season && 80_000Z * season < (of_int q + 1Z) * mean_80_000
  (* The class says the same as the percent before it is rounded: severe up to 75 percent, moderate below 85. *)
  let[@def] class_says (season : Bigint.t) (eight : Bigint.t) (level : int) =
    if 800Z * season <= 75Z * eight then Stdlib.( = ) level 2 else if 800Z * season < 85Z * eight then Stdlib.( = ) level 1 else Stdlib.( = ) level 0
end

(* As a number that is rounded: 85 percent or more is never a class, and below 75 percent is always the severe one. *)
let[@def] class_of_percent (q : int) (level : int) =
  if q < 7_500 then level = 2 else if q = 7_500 then level = 1 || level = 2 else if q < 8_500 then level = 1 else level = 0

(* At most 5,000 square kilometres of the common land are sown in year [m]. *)
let[@def] is_small (i : input) (m : int) = land_of i m <= 50_000_000_000_000Z

(* What each answer says. [m] is any year: in those before the year that stops the percent the area is small enough, and
   when there is no such year, in all nine. So no two of these answers can hold together. *)
let[@def] on_maps (i : input) (a : answer) (m : int) =
  let year (j : int) = (0 <= j && j < 8) || (8 <= j && j = i.season) in
  match a with
  | Refused -> true
  | Found (l, f) ->
    Bigint.of_int l.common = cm_of i Common && Bigint.of_int l.all = cm_of i All
    && (match f with
      | No_common -> cm_of i Common = 0Z
      | Large j -> 0Z < cm_of i Common && year j && 50_000_000_000_000Z < land_of i j && (m < 0 || j <= m || 8 <= m || is_small i m)
      | Never -> 0Z < cm_of i Common && Eight.all i = 0Z && (not (year m || m = i.season) || is_small i m)
      | Percent f ->
        0Z < cm_of i Common && Bigint.of_int f.now = land_of i i.season && Bigint.of_int f.eight = Eight.all i
        && Said.percent (land_of i i.season) (Eight.all i) f.percent && Said.class_says (land_of i i.season) (Eight.all i) f.level
        && class_of_percent f.percent f.level && (not (year m || m = i.season) || is_small i m))

(* No value of an accepted input is below -1. *)
let (from_outside @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) (r : int) (k : int) :
    {u : unit | -1 <= value_at i j r k} =
  let m = Iarray.Refined.get i.maps j in
  map_good i j; value_at_def i j r k; Vox_iarray.at_get i.maps j; value_of_def m r k;
  if 0 <= r && r < Iarray.length m then begin
    value_there { values = m; ground = i.ground } r k; let row = Iarray.Refined.get m r in item_def row k end
  else Vox_iarray.at_outside m r

let (same_class @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) (r : int) (k : int) :
    {u : unit | is_class i j r k = has_data (value_at i j r k)} =
  let v = value_at i j r k in from_outside i j r k; is_class_def i j r k; has_data_def v; is_gap_def v

let (same_common @ total) (i : {i : input | accepted i}) (r : int) (k : int) : {u : unit | is_compared i r k = is_common i r k} =
  accepted_def i; is_compared_def i r k; is_common_def i r k; same_class i i.season r k;
  let (year @ total) (j : {j : int | 0 <= j && j < 8 && j < Iarray.length i.maps}) :
      {u : unit | data_before i r k (j + 1) = (data_before i r k j && is_class i j r k)} =
    same_class i j r k; data_before_def i r k (j + 1) in
  data_before_def i r k 0; year 0; year 1; year 2; year 3; year 4; year 5; year 6; year 7

let (same_part @ total) (i : {i : input | accepted i}) (p : part) (r : int) (k : int) : {u : unit | is_counted i p r k = in_part i p r k} =
  accepted_def i; is_counted_def i p r k; in_part_def i p r k; same_common i r k;
  match p with
  | All -> from_outside i i.season r k
  | Common -> ()
  | Sown j -> is_kharif_def (value_at i j r k)

let rec (same_row @ total) (i : {i : input | accepted i}) (p : part) (r : {r : int | 1 <= item i.ground r && item i.ground r <= 2_000_000_000})
    (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | Bigint.of_int (row_part i p r n) = Bigint.mul (Bigint.of_int (item i.ground r)) (Bigint.of_int (pixels_in i p r n))
      && 0 <= pixels_in i p r n && pixels_in i p r n <= n && 0 <= row_part i p r n && row_part i p r n <= n * 2_000_000_000} =
  row_part_def i p r n; pixels_in_def i p r n; same_part i p r (n - 1); more (Bigint.of_int (pixels_in i p r (n - 1))) (Bigint.of_int (item i.ground r));
  if n = 0 then () else same_row i p r (n - 1)
[@@decreases let n : int = n in n]

let (ground_there @ total) (i : {i : input | accepted i}) (r : {r : int | 0 <= r && r < rows_at i 0}) :
    {u : unit | 1 <= item i.ground r && item i.ground r <= 2_000_000_000 && rows_at i 0 <= 40_000} =
  accepted_def i; map_good i 0; rows_at_def i 0; Vox_iarray.at_get i.maps 0; good_def { values = Iarray.Refined.get i.maps 0; ground = i.ground };
  let a = Iarray.Refined.get i.ground r in
  Fill.every_at ground_fits i.ground r 0 (Iarray.length i.ground); ground_fits_def r a; item_def i.ground r

let rec (same_rows @ total) (i : {i : input | accepted i}) (p : part) (n : {n : int | 0 <= n && n <= rows_at i 0}) :
    {u : unit | Bigint.of_int (rows_part i p n) = square_cm i p n && 0 <= rows_part i p n && rows_part i p n <= n * 80_000_000_000_000} =
  rows_part_def i p n; square_cm_def i p n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < rows_at i 0} = n - 1 in
    same_rows i p r; ground_there i r; one_width i r; same_row i p r (length_at i 0 r)
  end
[@@decreases let n : int = n in n]

let (same_area @ total) (i : {i : input | accepted i}) (p : part) : {u : unit | Bigint.of_int (part_area i p) = cm_of i p && 0 <= part_area i p} =
  part_area_def i p; cm_of_def i p; accepted_def i; rows_at_def i 0; Vox_iarray.at_get i.maps 0; same_rows i p (rows_at i 0)

let (same_land @ total) (i : {i : input | accepted i}) (j : int) :
    {u : unit | Bigint.of_int (sown i j) = land_of i j && 0 <= sown i j && is_small i j = fits i j} =
  let p : part = Sown j in same_area i p; sown_def i j; land_of_def i j; is_small_def i j; fits_def i j

let rec (small_sum @ total) (i : {i : input | accepted i}) (n : {n : int | 0 <= n && n <= 8 && all_fit i n}) :
    {u : unit | 0 <= sown_in i n && sown_in i n <= n * 50_000_000_000_000 && Bigint.of_int (sown_in i n) = Eight.first i n} =
  sown_in_def i n; all_fit_def i n; Eight.first_def i n; Eight.first_def i (n - 1);
  let (year @ total) (j : int) : {u : unit | upto i n j = (if j < n then land_of i j else 0Z) && upto i (n - 1) j = (if j < n - 1 then land_of i j else 0Z)} =
    upto_def i n j; upto_def i (n - 1) j in
  year 0; year 1; year 2; year 3; year 4; year 5; year 6; year 7;
  if n = 0 then () else begin small_sum i (n - 1); fits_def i (n - 1); same_land i (n - 1) end
[@@decreases let n : int = n in n]

let (whole_sum @ total) (i : input) : {u : unit | Eight.first i 8 = Eight.all i} =
  Eight.first_def i 8; Eight.all_def i; upto_def i 8 0; upto_def i 8 1; upto_def i 8 2; upto_def i 8 3; upto_def i 8 4; upto_def i 8 5; upto_def i 8 6; upto_def i 8 7

let (says @ total) (i : input) (a : {a : answer | defined i a}) (m : int) : {u : unit | on_maps i a m} =
  defined_def i a; on_maps_def i a m;
  match a with
  | Refused -> ()
  | Found (_, f) ->
    let common : part = Common in let all : part = All in
    same_area i common; same_area i all; accepted_def i; is_found_def i f; same_land i m;
    (match f with
    | No_common -> ()
    | Large j -> turn_def i j; same_land i j; is_small_def i j; if 0 <= m && m < j && m < 8 then fit_at i (if j < 8 then j else 8) m else ()
    | Never -> small_sum i 8; whole_sum i; if 0 <= m && m < 8 then fit_at i 8 m else ()
    | Percent f ->
      small_sum i 8; whole_sum i; same_land i i.season;
      Exact.is_percent_def f.now f.eight f.percent; Said.percent_def (land_of i i.season) (Eight.all i) f.percent;
      Said.class_says_def (land_of i i.season) (Eight.all i) f.level; class_of_percent_def f.percent f.level;
      fits_def i i.season; Drought_spec.sown_level_def (8 * f.now) f.eight;
      if 0 <= m && m < 8 then fit_at i 8 m else ())

(* {2 The refusals}  What can be wrong with the input, each with its place. *)

type trouble =
  | Few                        (* fewer than eight maps *)
  | Season                     (* the season is not among the maps *)
  | Map of int * fault         (* the map of this year has a fault *)
  | Rows_of of int             (* it has another number of rows than the first map *)
  | Length_of of int * int     (* this row of it has another length than in the first map *)
  | Outside of int * int * int (* this pixel is outside in one of the two maps, and not in the other *)

let[@def] fault_at (i : input) (j : int) (f : fault) =
  match Vox_iarray.at i.maps j with Some m -> is_fault { values = m; ground = i.ground } f | None -> false
let[@def] is_trouble (i : input) (t : trouble) =
  let n : int = Iarray.length i.maps in
  match t with
  | Few -> n < 8
  | Season -> i.season < 0 || n <= i.season
  | Map (j, f) -> 0 <= j && j < n && fault_at i j f
  | Rows_of j -> 0 <= j && j < n && rows_at i j <> rows_at i 0
  | Length_of (j, r) -> 0 <= j && j < n && 0 <= r && r < rows_at i j && length_at i j r <> length_at i 0 r
  | Outside (j, r, k) ->
    0 <= j && j < n && 0 <= r && r < rows_at i j && 0 <= k && k < length_at i j r
    && (value_at i j r k = -1) <> (value_at i 0 r k = -1)

let (no_trouble @ total) (i : {i : input | accepted i}) (t : trouble) : {u : unit | not (is_trouble i t)} =
  accepted_def i; is_trouble_def i t;
  let n = Iarray.length i.maps in
  match t with
  | Few | Season -> ()
  | Map (j, f) when 0 <= j && j < n -> map_good i j; fault_at_def i j f; Vox_iarray.at_get i.maps j; no_fault { values = Iarray.Refined.get i.maps j; ground = i.ground } f
  | Rows_of j when 0 <= j && j < n -> rows_at_def i j; rows_at_def i 0; Vox_iarray.at_get i.maps j; Vox_iarray.at_get i.maps 0;
    let first = Iarray.Refined.get i.maps 0 in Fill.every_at (map_fits first i.ground) i.maps j 0 n; map_fits_def first i.ground j (Iarray.Refined.get i.maps j)
  | Length_of (j, r) | Outside (j, r, _) when 0 <= j && j < n ->
    rows_at_def i j; length_at_def i j r; length_at_def i 0 r; Vox_iarray.at_get i.maps j; Vox_iarray.at_get i.maps 0;
    let first = Iarray.Refined.get i.maps 0 in let m = Iarray.Refined.get i.maps j in
    Fill.every_at (map_fits first i.ground) i.maps j 0 n; map_fits_def first i.ground j m; map_good i 0; map_good i j;
    if 0 <= r && r < Iarray.length m then begin
      let row = Iarray.Refined.get m r in let a = Iarray.Refined.get first r in
      Fill.every_at (row_like first) m r 0 (Iarray.length m); row_like_def first r row;
      let k = match t with Outside (_, _, k) -> k | _ -> -1 in
      value_at_def i j r k; value_at_def i 0 r k;
      value_there { values = m; ground = i.ground } r k; value_there { values = first; ground = i.ground } r k;
      if 0 <= k && k < Iarray.length row then begin Fill.every_at (like a) row k 0 (Iarray.length row); like_def a k (Iarray.Refined.get row k); item_def row k end else ()
    end else ()
  | _ -> ()

let (trouble @ total) (i : {i : input | not (accepted i)}) : {t : trouble | is_trouble i t} =
  accepted_def i;
  let n = Iarray.length i.maps in
  let t =
    if n < 8 then Few else if i.season < 0 || n <= i.season then Season
    else begin
      let first = Iarray.Refined.get i.maps 0 in
      let j = Fill.place (map_fits first i.ground) i.maps 0 in
      let m = Iarray.Refined.get i.maps j in
      Vox_iarray.at_get i.maps j; Vox_iarray.at_get i.maps 0; rows_at_def i j; rows_at_def i 0; map_fits_def first i.ground j m;
      let p = { values = m; ground = i.ground } in
      if not (good p) then begin let f = fault p in fault_at_def i j f; Map (j, f) end
      else if Iarray.length m <> Iarray.length first then Rows_of j
      else begin
        let r = Fill.place (row_like first) m 0 in
        let row = Iarray.Refined.get m r in let a = Iarray.Refined.get first r in
        Vox_iarray.at_get m r; row_like_def first r row; length_at_def i j r; length_at_def i 0 r;
        (if j = 0 then () else begin Fill.every_at (map_fits first i.ground) i.maps 0 0 j; map_fits_def first i.ground 0 first end);
        value_there p r (-1); value_there { values = first; ground = i.ground } r (-1);
        if Iarray.length row <> Iarray.length a then Length_of (j, r)
        else begin
          let k = Fill.place (like a) row 0 in
          value_at_def i j r k; value_at_def i 0 r k; Vox_iarray.at_get row k; like_def a k (Iarray.Refined.get row k); item_def row k;
          value_there p r k; value_there { values = first; ground = i.ground } r k; Outside (j, r, k)
        end
      end
    end in
  is_trouble_def i t; t

(* Refused when, and only when, something is wrong. *)
let (refused_says @ total) (i : {i : input | defined i Refused}) : {t : trouble | is_trouble i t} = defined_def i Refused; trouble i
let (accepted_says @ total) (i : input) (a : {a : answer | defined i a && (match a with Refused -> false | _ -> true)}) (t : trouble) :
    {u : unit | not (is_trouble i t)} = defined_def i a; no_trouble i t

module Once = struct
  open Bigint
  let (floor @ total) (a : {a : Bigint.t | 0Z < a}) (t : Bigint.t) (p : {p : Bigint.t | p * a <= t && t < (p + 1Z) * a})
      (q : {q : Bigint.t | q * a <= t && t < (q + 1Z) * a}) : {u : unit | p = q} =
    if p < q then begin let _ : {u : unit | (q - p - 1Z) * a = q * a - (p + 1Z) * a} = () in let _ : {u : unit | 0Z <= (q - p - 1Z) * a} = () in () end
    else if q < p then begin let _ : {u : unit | (p - q - 1Z) * a = p * a - (q + 1Z) * a} = () in let _ : {u : unit | 0Z <= (p - q - 1Z) * a} = () in () end
    else ()
end

let (one_answer @ total) (i : input) (a : {a : answer | defined i a}) (b : {b : answer | defined i b}) : {u : unit | a === b} =
  defined_def i a; defined_def i b;
  match a, b with
  | Found (_, f), Found (_, g) ->
    is_found_def i f; is_found_def i g;
    (match f with Large j -> turn_def i j | _ -> ()); (match g with Large j -> turn_def i j | _ -> ());
    (match f, g with
    | Large j, Large k -> if j < k then fit_at i (if k < 8 then k else 8) j else if k < j then fit_at i (if j < 8 then j else 8) k else ()
    | Large j, (Never | Percent _) | (Never | Percent _), Large j -> if j < 8 then fit_at i 8 j else ()
    | Percent f, Percent g ->
      Exact.is_percent_def f.now f.eight f.percent; Exact.is_percent_def g.now g.eight g.percent;
      Once.floor (Bigint.of_int f.eight) (Bigint.mul 80_000Z (Bigint.of_int f.now)) (Bigint.of_int f.percent) (Bigint.of_int g.percent)
    | _ -> ())
  | _ -> ()

(* {1 What the common land does} *)

let rec (row_within @ total) (i : {i : input | accepted i}) (p : part) (h : {h : input | accepted h && i.ground === h.ground && rows_at i 0 = rows_at h 0}) (q : part)
    (r : {r : int | 0 <= r && r < rows_at i 0}) (n : {n : int | 0 <= n && n <= 40_000})
    (more : ((k : int) -> {u : unit | not (in_part i p r k) || in_part h q r k}) @ total) :
    {u : unit | row_part i p r n <= row_part h q r n && 0 <= row_part i p r n && row_part h q r n <= n * 2_000_000_000} =
  row_part_def i p r n; row_part_def h q r n; ground_there i r;
  if n = 0 then () else begin more (n - 1); row_within i p h q r (n - 1) (fun k -> more k) end
[@@decreases let n : int = n in n]

let rec (rows_within @ total) (i : {i : input | accepted i}) (p : part) (h : {h : input | accepted h && i.ground === h.ground && rows_at i 0 = rows_at h 0}) (q : part)
    (n : {n : int | 0 <= n && n <= rows_at i 0})
    (wide : ((r : int) -> {u : unit | length_at i 0 r = length_at h 0 r}) @ total)
    (more : ((r : int) -> (k : int) -> {u : unit | not (in_part i p r k) || in_part h q r k}) @ total) :
    {u : unit | rows_part i p n <= rows_part h q n && 0 <= rows_part i p n && rows_part h q n <= n * 80_000_000_000_000} =
  rows_part_def i p n; rows_part_def h q n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < rows_at i 0} = n - 1 in
    wide r; one_width i r; ground_there i r; row_within i p h q r (length_at i 0 r) (fun k -> more r k);
    rows_within i p h q r (fun s -> wide s) (fun s k -> more s k)
  end
[@@decreases let n : int = n in n]

(* A part of the land that lies in another one has at most its area. *)
let (within @ total) (i : {i : input | accepted i}) (p : part) (h : {h : input | accepted h && i.ground === h.ground && rows_at i 0 = rows_at h 0}) (q : part)
    (wide : ((r : int) -> {u : unit | length_at i 0 r = length_at h 0 r}) @ total)
    (more : ((r : int) -> (k : int) -> {u : unit | not (in_part i p r k) || in_part h q r k}) @ total) : {u : unit | part_area i p <= part_area h q} =
  part_area_def i p; part_area_def h q; accepted_def i; rows_at_def i 0; Vox_iarray.at_get i.maps 0;
  rows_within i p h q (rows_at i 0) (fun r -> wide r) (fun r k -> more r k)

(* The land sown lies in the common land, and that in all land. *)
let (in_order @ total) (i : {i : input | accepted i}) (j : int) :
    {u : unit | 0 <= sown i j && sown i j <= part_area i Common && part_area i Common <= part_area i All} =
  let common : part = Common in let all : part = All in let crops : part = Sown j in
  sown_def i j; same_area i crops;
  within i crops i common (fun r -> ()) (fun r k -> in_part_def i crops r k; in_part_def i common r k);
  within i common i all (fun r -> ()) (fun r k -> in_part_def i common r k; in_part_def i all r k; is_common_def i r k; has_data_def (value_at i i.season r k))

(* A place of the maps. *)
let[@def] is_place (i : input) (r : int) (k : int) = 0 <= r && r < rows_at i 0 && 0 <= k && k < length_at i 0 r

let rec (row_has @ total) (i : {i : input | accepted i}) (p : part) (r : {r : int | 0 <= r && r < rows_at i 0}) (k : {k : int | in_part i p r k})
    (n : {n : int | 0 <= k && k < n && n <= 40_000}) : {u : unit | 0 < row_part i p r n} =
  row_part_def i p r n; ground_there i r; same_row i p r (n - 1);
  if k = n - 1 then () else row_has i p r k (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (rows_have @ total) (i : {i : input | accepted i}) (p : part) (r : int) (k : {k : int | is_place i r k && in_part i p r k})
    (n : {n : int | r < n && n <= rows_at i 0}) : {u : unit | 0 < rows_part i p n} =
  is_place_def i r k; rows_part_def i p n;
  let s : {s : int | s = n - 1 && 0 <= s && s < rows_at i 0} = n - 1 in
  same_rows i p s; one_width i s; ground_there i s; same_row i p s (length_at i 0 s);
  if r = s then row_has i p r k (length_at i 0 r) else rows_have i p r k s
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (no_row @ total) (i : input) (p : part) (r : int) (n : {n : int | 0 <= n}) (none : ((k : int) -> {u : unit | not (in_part i p r k)}) @ total) :
    {u : unit | row_part i p r n = 0} =
  row_part_def i p r n; if n = 0 then () else begin none (n - 1); no_row i p r (n - 1) (fun k -> none k) end
[@@decreases let n : int = n in n]
let rec (no_rows @ total) (i : {i : input | accepted i}) (p : part) (n : {n : int | 0 <= n && n <= rows_at i 0})
    (none : ((r : int) -> (k : int) -> {u : unit | not (in_part i p r k)}) @ total) : {u : unit | rows_part i p n = 0} =
  rows_part_def i p n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < rows_at i 0} = n - 1 in
    one_width i r; no_row i p r (length_at i 0 r) (fun k -> none r k); no_rows i p r (fun s k -> none s k) end
[@@decreases let n : int = n in n]

(* There is nothing to compare when, and only when, no pixel has data in all these years. *)
let (no_common_says @ total) (i : input) (l : {l : extent | defined i (Found (l, No_common))}) (r : int) (k : {k : int | is_place i r k}) :
    {u : unit | not (is_compared i r k)} =
  let p : part = Common in
  defined_def i (Found (l, No_common)); is_found_def i No_common; same_common i r k; in_part_def i p r k; is_place_def i r k; part_area_def i p;
  if is_common i r k then rows_have i p r k (rows_at i 0) else ()
let (common_says @ total) (i : input) (l : extent) (f : {f : found | defined i (Found (l, f)) && (match f with No_common -> false | _ -> true)})
    (none : ((r : int) -> (k : int) -> {u : unit | not (is_compared i r k)}) @ total) : {u : unit | false} =
  let p : part = Common in
  defined_def i (Found (l, f)); is_found_def i f; part_area_def i p; accepted_def i; rows_at_def i 0; Vox_iarray.at_get i.maps 0;
  no_rows i p (rows_at i 0) (fun r k -> none r k; same_common i r k; in_part_def i p r k)

(* {2 Land that is not common has no influence}  Take two inputs of the same land and season. The same pixels are common, and on
   these the same are sown in each year. Then both have the same common area and the same finding. *)

let[@def] same_crops (i : input) (h : input) (j : int) (r : int) (k : int) =
  is_common i r k = is_common h r k && (not (is_common i r k) || is_kharif (value_at i j r k) = is_kharif (value_at h j r k))

let (same_sown @ total) (i : {i : input | accepted i}) (h : {h : input | accepted h && i.ground === h.ground && rows_at i 0 = rows_at h 0}) (j : int)
    (wide : ((r : int) -> {u : unit | length_at i 0 r = length_at h 0 r}) @ total)
    (crops : ((r : int) -> (k : int) -> {u : unit | same_crops i h j r k}) @ total) :
    {u : unit | sown i j = sown h j && fits i j = fits h j && part_area i Common = part_area h Common} =
  let p : part = Sown j in let c : part = Common in
  sown_def i j; sown_def h j; fits_def i j; fits_def h j;
  within i p h p (fun r -> wide r) (fun r k -> crops r k; same_crops_def i h j r k; in_part_def i p r k; in_part_def h p r k);
  within h p i p (fun r -> wide r) (fun r k -> crops r k; same_crops_def i h j r k; in_part_def i p r k; in_part_def h p r k);
  within i c h c (fun r -> wide r) (fun r k -> crops r k; same_crops_def i h j r k; in_part_def i c r k; in_part_def h c r k);
  within h c i c (fun r -> wide r) (fun r k -> crops r k; same_crops_def i h j r k; in_part_def i c r k; in_part_def h c r k)

let rec (same_sums @ total) (i : {i : input | accepted i}) (h : {h : input | accepted h && i.ground === h.ground && rows_at i 0 = rows_at h 0}) (n : {n : int | 0 <= n})
    (wide : ((r : int) -> {u : unit | length_at i 0 r = length_at h 0 r}) @ total)
    (crops : ((j : int) -> (r : int) -> (k : int) -> {u : unit | same_crops i h j r k}) @ total) :
    {u : unit | sown_in i n = sown_in h n && all_fit i n = all_fit h n} =
  sown_in_def i n; sown_in_def h n; all_fit_def i n; all_fit_def h n;
  if n = 0 then () else begin
    same_sown i h (n - 1) (fun r -> wide r) (fun r k -> crops (n - 1) r k);
    same_sums i h (n - 1) (fun r -> wide r) (fun j r k -> crops j r k) end
[@@decreases let n : int = n in n]

let (only_common_counts @ total) (i : input) (h : {h : input | i.ground === h.ground && rows_at i 0 = rows_at h 0 && i.season = h.season})
    (l : extent) (f : {f : found | defined i (Found (l, f))}) (m : extent) (g : {g : found | defined h (Found (m, g))})
    (wide : ((r : int) -> {u : unit | length_at i 0 r = length_at h 0 r}) @ total)
    (crops : ((j : int) -> (r : int) -> (k : int) -> {u : unit | same_crops i h j r k}) @ total) :
    {u : unit | l.common = m.common && f === g} =
  defined_def i (Found (l, f)); defined_def h (Found (m, g)); is_found_def i f; is_found_def h g; is_found_def i g;
  same_sums i h 8 (fun r -> wide r) (fun j r k -> crops j r k); same_sown i h i.season (fun r -> wide r) (fun r k -> crops i.season r k);
  (match g with
   | Large j -> turn_def h j; turn_def i j;
     same_sown i h j (fun r -> wide r) (fun r k -> crops j r k);
     if 0 <= j && j < 8 then same_sums i h j (fun r -> wide r) (fun j r k -> crops j r k) else ()
   | _ -> ());
  let a : extent = { common = part_area i Common; all = part_area i All } in
  defined_def i (Found (a, f)); defined_def i (Found (a, g));
  one_answer i (Found (a, f)) (Found (a, g))

(* {2 Without a gap all land is compared}  When every pixel inside has data in all these years, the common land is all land, and
   the land sown in a year is the area of the classes 8, 10 and 11 on the whole map of that year. *)

let[@def] has_no_gap (i : input) (r : int) (k : int) = value_at i i.season r k < 0 || is_common i r k

(* A place that is inside in one year is inside in the year of the season. *)
let (same_outside @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) (r : int) (k : {k : int | is_place i r k}) :
    {u : unit | rows_at i j = rows_at i 0 && length_at i j r = length_at i 0 r && (value_at i j r k < 0) = (value_at i i.season r k < 0)} =
  let s = i.season in
  accepted_def i; is_place_def i r k; from_outside i j r k; from_outside i s r k; from_outside i 0 r k;
  let (year @ total) (y : {y : int | 0 <= y && y < Iarray.length i.maps}) :
      {u : unit | rows_at i y = rows_at i 0 && length_at i y r = length_at i 0 r && (value_at i y r k = -1) = (value_at i 0 r k = -1)} =
    let a : trouble = Rows_of y in let b : trouble = Length_of (y, r) in let c : trouble = Outside (y, r, k) in
    no_trouble i a; no_trouble i b; no_trouble i c; is_trouble_def i a; is_trouble_def i b; is_trouble_def i c in
  year j; year s

let rec (whole_row @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps}) (r : {r : int | 0 <= r && r < rows_at i 0})
    (row : {row : int iarray | Vox_iarray.at (Iarray.Refined.get i.maps j) r === Some row}) (n : {n : int | 0 <= n && n <= length_at i 0 r})
    (full : ((k : int) -> {u : unit | has_no_gap i r k}) @ total) :
    {u : unit | row_area (Three (8, 10, 11)) row (item i.ground r) n = row_part i (Sown j) r n} =
  let p : part = Sown j in
  row_area_def (Three (8, 10, 11)) row (item i.ground r) n; row_part_def i p r n;
  if n = 0 then () else begin
    let k = n - 1 in
    whole_row i j r row k (fun k -> full k); full k; has_no_gap_def i r k; is_place_def i r k; same_outside i j r k;
    value_at_def i j r k; Vox_iarray.at_get i.maps j; value_of_def (Iarray.Refined.get i.maps j) r k;
    counts_def (Three (8, 10, 11)) (item row k); in_part_def i p r k; is_kharif_def (item row k)
  end
[@@decreases let n : int = n in n]

let rec (whole_rows @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps})
    (n : {n : int | 0 <= n && n <= rows_at i 0 && n <= Iarray.length (Iarray.Refined.get i.maps j)})
    (full : ((r : int) -> (k : int) -> {u : unit | has_no_gap i r k}) @ total) :
    {u : unit | area (Three (8, 10, 11)) { values = Iarray.Refined.get i.maps j; ground = i.ground } n = rows_part i (Sown j) n} =
  let m = Iarray.Refined.get i.maps j in
  let plot = { values = m; ground = i.ground } in let p : part = Sown j in
  area_def (Three (8, 10, 11)) plot n; rows_part_def i p n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < Iarray.length m && r < rows_at i 0} = n - 1 in
    let row = Iarray.Refined.get m r in
    whole_rows i j r (fun r k -> full r k); in_row_def (Three (8, 10, 11)) plot r; Vox_iarray.at_get m r; Vox_iarray.at_get i.maps j;
    length_at_def i j r; length_of_def m r; one_width i r;
    let b : trouble = Length_of (j, r) in no_trouble i b; is_trouble_def i b; rows_at_def i j;
    whole_row i j r row (Iarray.length row) (fun k -> full r k)
  end
[@@decreases let n : int = n in n]

let (no_gap_says @ total) (i : {i : input | accepted i}) (j : {j : int | 0 <= j && j < Iarray.length i.maps})
    (full : ((r : int) -> (k : int) -> {u : unit | has_no_gap i r k}) @ total) :
    {u : unit | part_area i Common = part_area i All
      && (let m = Iarray.Refined.get i.maps j in sown i j = area (Three (8, 10, 11)) { values = m; ground = i.ground } (Iarray.length m))} =
  let common : part = Common in let all : part = All in let p : part = Sown j in
  in_order i j;
  within i all i common (fun r -> ()) (fun r k -> full r k; has_no_gap_def i r k; in_part_def i common r k; in_part_def i all r k);
  accepted_def i; rows_at_def i 0; rows_at_def i j; Vox_iarray.at_get i.maps 0; Vox_iarray.at_get i.maps j;
  let a : trouble = Rows_of j in no_trouble i a; is_trouble_def i a;
  whole_rows i j (Iarray.length (Iarray.Refined.get i.maps j)) (fun r k -> full r k); sown_def i j; part_area_def i p
