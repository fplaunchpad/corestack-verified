(* From the pixels of a watershed to its crops and drought. *)
open Stages
open Pixel_spec
open Pixel_laws
open Join_kernel

type years = {m : int | 0 <= m && m <= 80}

(* {1 The areas of a year} *)

type fourteen = {
  a1 : int; a2 : int; a3 : int; a4 : int; a5 : int; a6 : int; a7 : int;
  a8 : int; a9 : int; a10 : int; a11 : int; a12 : int; a13 : int; a14 : int;
  whole : bool;  (* no pixel has code 0, and there is an area for each row *)
}

let[@def] are_of (t : fourteen) (maps : maps) (ground : Zone.areas) (j : int) =
  t.a1 = land_of maps ground j 1 && t.a2 = land_of maps ground j 2 && t.a3 = land_of maps ground j 3
  && t.a4 = land_of maps ground j 4 && t.a5 = land_of maps ground j 5 && t.a6 = land_of maps ground j 6
  && t.a7 = land_of maps ground j 7 && t.a8 = land_of maps ground j 8 && t.a9 = land_of maps ground j 9
  && t.a10 = land_of maps ground j 10 && t.a11 = land_of maps ground j 11 && t.a12 = land_of maps ground j 12
  && t.a13 = land_of maps ground j 13 && t.a14 = land_of maps ground j 14
  && land_of maps ground j 0 = 0

let nothing = { a1 = 0; a2 = 0; a3 = 0; a4 = 0; a5 = 0; a6 = 0; a7 = 0; a8 = 0; a9 = 0; a10 = 0;
                a11 = 0; a12 = 0; a13 = 0; a14 = 0; whole = false }

let (year @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) :
    {t : fourteen | t.whole = false || are_of t maps ground j} =
  let z : Zone.rows = Iarray.Refined.get maps j in
  if Iarray.length ground <> Iarray.length z then nothing
  else begin
    let #{ Zone_kernel.a = a1; b = a2; c = a3 } = Zone_kernel.totals z ground 1 2 3 in
    let #{ Zone_kernel.a = a4; b = a5; c = a6 } = Zone_kernel.totals z ground 4 5 6 in
    let #{ Zone_kernel.a = a7; b = a8; c = a9 } = Zone_kernel.totals z ground 7 8 9 in
    let #{ Zone_kernel.a = a10; b = a11; c = a12 } = Zone_kernel.totals z ground 10 11 12 in
    let #{ Zone_kernel.a = a13; b = a14; c = unused } = Zone_kernel.totals z ground 13 14 0 in
    let t = { a1; a2; a3; a4; a5; a6; a7; a8; a9; a10; a11; a12; a13; a14; whole = (unused = 0) } in
    ghost_ (are_of_def t maps ground j;
            land_of_def maps ground j 0; land_of_def maps ground j 1; land_of_def maps ground j 2;
            land_of_def maps ground j 3; land_of_def maps ground j 4; land_of_def maps ground j 5;
            land_of_def maps ground j 6; land_of_def maps ground j 7; land_of_def maps ground j 8;
            land_of_def maps ground j 9; land_of_def maps ground j 10; land_of_def maps ground j 11;
            land_of_def maps ground j 12; land_of_def maps ground j 13; land_of_def maps ground j 14);
    t
  end

(* {1 The array of class areas} *)

(* The list holds the areas of the years from [j] up to and without [m]. *)
let[@def] rec all_of (ts : fourteen list) (maps : maps) (ground : Zone.areas) (j : int) (m : int) =
  match ts with
  | [] -> m <= j
  | t :: rest -> j < m && are_of t maps ground j && all_of rest maps ground (j + 1) m

type totals = { fine : bool; years : fourteen list }

let rec (totals @ total) (maps : maps) (ground : Zone.areas) (m : {m : years | m = Iarray.length maps})
    (j : {j : int | 0 <= j && j <= m}) : {t : totals | t.fine = false || all_of t.years maps ground j m} =
  if j = m then begin
    let years : fourteen list = [] in
    ghost_ (all_of_def years maps ground j m); { fine = true; years }
  end else begin
    let t = year maps ground j in
    let rest = totals maps ground m (j + 1) in
    let years : fourteen list = t :: rest.years in
    ghost_ (all_of_def years maps ground j m);
    { fine = t.whole && rest.fine; years }
  end
[@@decreases let j : int = j in let m : int = m in m - j]

(* Whether the 14 numbers of year [j] in the array are those of the pixels. *)
let (check_year @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas)
    (j : {j : int | 0 <= j && j < 81 && j < Iarray.length maps})
    (t : {t : fourteen | are_of t maps ground j}) :
    {b : bool | not b || year_holds areas maps ground j} =
  let at (g : {g : int | 1 <= g && g <= 14}) : {a : int | a = Season_spec.class_area areas j g} =
    Season_join.class_at areas j g in
  let b1 = at 1 = t.a1 && at 2 = t.a2 && at 3 = t.a3 && at 4 = t.a4 && at 5 = t.a5 && at 6 = t.a6 && at 7 = t.a7 in
  let b2 = at 8 = t.a8 && at 9 = t.a9 && at 10 = t.a10 && at 11 = t.a11 && at 12 = t.a12 && at 13 = t.a13 && at 14 = t.a14 in
  ghost_ (are_of_def t maps ground j; year_holds_def areas maps ground j;
          let hold (g : int) : {u : unit | classes_hold areas maps ground j g = (if 0 < g then Season_spec.class_area areas j g = land_of maps ground j g && classes_hold areas maps ground j (g - 1) else true)} =
            classes_hold_def areas maps ground j g in
          hold 0; hold 1; hold 2; hold 3; hold 4; hold 5; hold 6; hold 7; hold 8; hold 9; hold 10;
          hold 11; hold 12; hold 13; hold 14;
          if b1 && b2 then begin
            let z : Zone.rows = Iarray.Refined.get maps j in
            adds_up areas maps ground j 14; upto_def maps ground j 14; Zone_laws.conserved z ground; inside_def maps ground j
          end else ());
  b1 && b2

let rec (check_years @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas)
    (m : {m : years | m = Iarray.length maps}) (j : {j : int | 0 <= j && j <= m})
    (ts : {ts : fourteen list | all_of ts maps ground j m}) :
    {b : bool | not b || years_hold areas maps ground j m} =
  ghost_ (years_hold_def areas maps ground j m; all_of_def ts maps ground j m);
  match ts with
  | [] -> true
  | t :: rest -> check_year areas maps ground j t && check_years areas maps ground m (j + 1) rest
[@@decreases let j : int = j in let m : int = m in m - j]

let number (t : fourteen) (i : int) =
  match i with
  | 0 -> t.a1 | 1 -> t.a2 | 2 -> t.a3 | 3 -> t.a4 | 4 -> t.a5 | 5 -> t.a6 | 6 -> t.a7
  | 7 -> t.a8 | 8 -> t.a9 | 9 -> t.a10 | 10 -> t.a11 | 11 -> t.a12 | 12 -> t.a13 | _ -> t.a14

type areas = { held : bool; areas : int iarray }

(* The array of class areas of [Season_spec]. Library code fills it, and then every number
   is compared with the area of the pixels. *)
let class_areas (maps : maps) (ground : Zone.areas) :
    {r : areas | r.held = false || (Iarray.length maps <= 80
      && years_hold r.areas maps ground 0 (Iarray.length maps))} =
  let refused = { held = false; areas = Iarray.of_list [] } in
  let m = Iarray.length maps in
  if m > 80 then refused
  else begin
    let t = totals maps ground m 0 in
    let areas : int iarray = Iarray.of_list (List.concat_map (fun t -> List.init 14 (number t)) t.years) in
    if t.fine && check_years areas maps ground m 0 t.years then { held = true; areas } else refused
  end

(* {1 Crops and drought} *)

let no_crops : Season_join.crops = { accepted = false; of_years = []; figures = [] }

(* The crop figures of every year in the maps. *)
let crops (maps : maps) (ground : Zone.areas)
    (areas : {a : int iarray | Iarray.length maps <= 80 && years_hold a maps ground 0 (Iarray.length maps)}) :
    {c : Season_join.crops | c.accepted = false
      || (are_years c.of_years maps ground 0 (Iarray.length maps)
          && Crops_spec.all_right 0 (Crops_spec.largest 0 c.of_years) c.of_years c.figures)} =
  let m = Iarray.length maps in
  let c = Season_join.crops areas m in
  if c.accepted then begin ghost_ (same_years c.of_years areas maps ground 0 m); c end
  else no_crops

(* What a pixel of area [p] adds to the areas sown in the first [n] years when it is on the common land. *)
let[@def] rec gain (maps : maps) (r : int) (c : int) (p : int) (n : int) =
  if 0 < n then gain maps r c p (n - 1) + (if is_kharif (code_at maps (n - 1) r c) then p else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The areas sown in the first [m] years on the first [n] pixels of a row, and on the first [n] rows. *)
let[@def] rec row_years (maps : maps) (j : int) (r : int) (p : int) (n : int) (m : int) =
  if 0 < m then row_years maps j r p n (m - 1) + row_part maps j (Sown (m - 1)) r p n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]
let[@def] rec rows_years (maps : maps) (ground : Zone.areas) (j : int) (n : int) (m : int) =
  if 0 < m then rows_years maps ground j n (m - 1) + rows_part maps ground j (Sown (m - 1)) n else 0
[@@decreases let m : int = m in if 0 < m then m else 0]

let rec (no_pixel @ total) (maps : maps) (j : int) (r : int) (p : int) (m : {m : int | 0 <= m}) :
    {u : unit | row_years maps j r p 0 m = 0} =
  row_years_def maps j r p 0 m; if m = 0 then () else begin row_part_def maps j (Sown (m - 1)) r p 0; no_pixel maps j r p (m - 1) end
[@@decreases let m : int = m in m]
let rec (no_row @ total) (maps : maps) (ground : Zone.areas) (j : int) (m : {m : int | 0 <= m}) :
    {u : unit | rows_years maps ground j 0 m = 0} =
  rows_years_def maps ground j 0 m;
  if m = 0 then () else begin rows_part_def maps ground j (Sown (m - 1)) 0; no_row maps ground j (m - 1) end
[@@decreases let m : int = m in m]
let rec (one_pixel @ total) (maps : maps) (j : int) (r : int) (p : int) (n : {n : int | 0 < n}) (m : {m : int | 0 <= m}) :
    {u : unit | row_years maps j r p n m = row_years maps j r p (n - 1) m + (if is_common maps j r (n - 1) then gain maps r (n - 1) p m else 0)} =
  row_years_def maps j r p n m; row_years_def maps j r p (n - 1) m; gain_def maps r (n - 1) p m;
  if m = 0 then () else begin
    one_pixel maps j r p n (m - 1); row_part_def maps j (Sown (m - 1)) r p n; in_part_def maps j (Sown (m - 1)) r (n - 1)
  end
[@@decreases let m : int = m in m]
let rec (one_row @ total) (maps : maps) (ground : Zone.areas) (j : int) (n : {n : int | 0 < n}) (m : {m : int | 0 <= m}) :
    {u : unit | rows_years maps ground j n m = rows_years maps ground j (n - 1) m
      + row_years maps j (n - 1) (Zone.area_at ground (n - 1)) (Iarray.length (line maps j (n - 1))) m} =
  rows_years_def maps ground j n m; rows_years_def maps ground j (n - 1) m;
  row_years_def maps j (n - 1) (Zone.area_at ground (n - 1)) (Iarray.length (line maps j (n - 1))) m;
  if m = 0 then () else begin one_row maps ground j n (m - 1); rows_part_def maps ground j (Sown (m - 1)) n end
[@@decreases let m : int = m in m]
let rec (all_rows @ total) (maps : maps) (ground : Zone.areas) (j : int) (m : {m : int | 0 <= m}) :
    {u : unit | rows_years maps ground j (height maps j) m = sown_years maps ground j m} =
  rows_years_def maps ground j (height maps j) m; sown_years_def maps ground j m;
  if m = 0 then () else begin all_rows maps ground j (m - 1); part_area_def maps ground j (Sown (m - 1)) end
[@@decreases let m : int = m in m]

let[@inline] (code_of @ total) (maps : maps) (k : int) (r : int) (c : int) : {v : int | v = code_at maps k r c} =
  ghost_ (code_at_def maps k r c; line_def maps k r; no_row_is c; Zone.pixel_def (line maps k r) c);
  if 0 <= k && k < Iarray.length maps then begin
    let z : Zone.rows = Iarray.Refined.get maps k in
    if 0 <= r && r < Iarray.length z then begin
      let row : Zone.row = Iarray.Refined.get z r in
      if 0 <= c && c < Iarray.length row then Zone_kernel.get row c else 15
    end else 15
  end else 15

let rec (gain_most @ total) (maps : maps) (r : int) (c : int) (p : Zone.pixel_area) (n : {n : int | 0 <= n && n <= 8}) :
    {u : unit | 0 <= gain maps r c p n && gain maps r c p n <= n * 2_000_000_000} =
  gain_def maps r c p n; if n = 0 then () else gain_most maps r c p (n - 1)
[@@decreases let n : int = n in n]

(* [gain] of a pixel, or -1 when one of the years has no data. *)
let rec (gain_of @ total) (maps : maps) (r : int) (c : int) (p : Zone.pixel_area) (n : {n : int | 0 <= n && n <= 8}) :
    {a : int | a = (if data_before maps n r c then gain maps r c p n else -1)
      && 0 <= gain maps r c p n && a <= n * 2_000_000_000} =
  ghost_ (data_before_def maps n r c; gain_def maps r c p n; gain_most maps r c p n);
  if n = 0 then 0
  else begin
    let v = code_of maps (n - 1) r c in
    ghost_ (has_data_def v; is_kharif_def v);
    if v < 1 || 13 < v then -1
    else begin
      let a = gain_of maps r c p (n - 1) in
      if a < 0 then -1 else if v = 8 || v = 10 || v = 11 then a + p else a
    end
  end
[@@decreases let n : int = n in n]

(* The common land of season [j], what is sown of it in year [j], and what is sown of it in the first eight years. *)
type common = #{ all : int; sown : int; eight : int }

let rec (common_row @ total) (maps : maps) (j : int) (r : int) (p : Zone.pixel_area) (row : {l : Zone.row | l === line maps j r})
    (c : {c : int | 0 <= c && c <= Iarray.length row}) (all : {a : int | a = row_part maps j Common r p c})
    (sown : {a : int | a = row_part maps j (Sown j) r p c}) (eight : {a : int | a = row_years maps j r p c 8}) :
    {t : common | let n = Iarray.length row in t.#all = row_part maps j Common r p n && t.#sown = row_part maps j (Sown j) r p n
      && t.#eight = row_years maps j r p n 8} =
  if c = Iarray.length row then #{ all; sown; eight }
  else begin
    let v = Zone_kernel.get row c in
    ghost_ (row_part_def maps j Common r p (c + 1); row_part_def maps j (Sown j) r p (c + 1); one_pixel maps j r p (c + 1) 8;
      in_part_def maps j Common r c; in_part_def maps j (Sown j) r c; is_common_def maps j r c; code_at_def maps j r c;
      has_data_def v; is_kharif_def v);
    if v < 1 || 13 < v then common_row maps j r p row (c + 1) all sown eight
    else begin
      let g = gain_of maps r c p 8 in
      if g < 0 then common_row maps j r p row (c + 1) all sown eight
      else common_row maps j r p row (c + 1) (all + p) (if v = 8 || v = 10 || v = 11 then sown + p else sown) (eight + g)
    end
  end
[@@decreases let c : int = c in Iarray.length row - c]

let rec (common_rows @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})
    (r : {r : int | 0 <= r && r <= height maps j}) (all : {a : int | a = rows_part maps ground j Common r})
    (sown : {a : int | a = rows_part maps ground j (Sown j) r}) (eight : {a : int | a = rows_years maps ground j r 8}) :
    {t : common | let n = height maps j in t.#all = rows_part maps ground j Common n && t.#sown = rows_part maps ground j (Sown j) n
      && t.#eight = rows_years maps ground j n 8} =
  ghost_ (height_def maps j); let z : Zone.rows = Iarray.Refined.get maps j in
  if r = Iarray.length z then #{ all; sown; eight }
  else begin
    let p : {v : int | v = Zone.area_at ground r && 0 <= v && v <= 2_000_000_000} =
      if r < Iarray.length ground then Zone_kernel.ground ground r else begin ghost_ (Zone.area_at_def ground r); 0 end in
    let row : Zone.row = Iarray.Refined.get z r in
    ghost_ (line_def maps j r; row_part_def maps j Common r p 0; row_part_def maps j (Sown j) r p 0; no_pixel maps j r p 8;
      rows_part_def maps ground j Common (r + 1); rows_part_def maps ground j (Sown j) (r + 1); one_row maps ground j (r + 1) 8);
    let t = common_row maps j r p row 0 0 0 0 in
    common_rows maps ground j (r + 1) (all + t.#all) (sown + t.#sown) (eight + t.#eight)
  end
[@@decreases let r : int = r in let n : int = height maps j in n - r]

let (common_land @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) :
    {t : common | t.#all = part_area maps ground j Common && t.#sown = part_area maps ground j (Sown j)
      && t.#eight = sown_years maps ground j 8} =
  ghost_ (rows_part_def maps ground j Common 0; rows_part_def maps ground j (Sown j) 0; no_row maps ground j 8; all_rows maps ground j 8;
    part_area_def maps ground j Common; part_area_def maps ground j (Sown j); height_def maps j);
  common_rows maps ground j 0 0 0 0

(* The two lists have the same numbers. *)
let[@def] rec same (a : int list) (b : int list) =
  match a with
  | [] -> (match b with [] -> true | _ :: _ -> false)
  | x :: a -> (match b with [] -> false | y :: b -> x = y && same a b)

let rec (same_itself @ total) (a : int list) : {u : unit | same a a} =
  same_def a a;
  match a with [] -> () | _ :: rest -> same_itself rest

(* The drought classes of year [j]. *)
let[@def] is_drought (d : Season_join.drought) (x : Season_spec.weather) (maps : maps) (ground : Zone.areas) (j : int) =
  d.ok && is_season d.season x maps ground j
  && same d.labels (Season_spec.labels d.season)
  && same d.windows (Season_spec.classes d.season)
  && d.dry_spell = Season_spec.spell d.season

(* The list holds the years from [j] up to and without [m]. *)
let[@def] rec are_droughts (ds : Season_join.drought list) (x : Season_spec.weather) (maps : maps)
    (ground : Zone.areas) (j : int) (m : int) =
  match ds with
  | [] -> m <= j
  | d :: rest -> j < m && is_drought d x maps ground j && are_droughts rest x maps ground (j + 1) m

let (eight_times @ total) (a : int) : {u : unit | Arith.times a 8 = 8 * a} =
  let one (n : {n : int | 0 <= n && n < 8}) : {u : unit | Arith.times a (n + 1) = Arith.times a n + a} = Arith.times_def a (n + 1) in
  Arith.times_def a 0; one 0; one 1; one 2; one 3; one 4; one 5; one 6; one 7

(* The land of a season in the way that [Drought_spec] takes it. The bound holds for each watershed that [Season_spec] takes. *)
type season_land = { sown : Drought_spec.extent; usual : Drought_spec.extent; beside : compared }

let (land_of_season @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})
    (all : {a : int | a = inside maps ground j && a <= 1_400_000_000_000_000}) :
    {l : season_land | l.sown = sown_area maps ground j && l.usual = usual_area maps ground j
      && is_compared l.beside maps ground j} =
  let t = common_land maps ground j in
  let beside = { common = t.#all; land_ = all } in
  ghost_ (part_most maps ground j (Sown j); years_most maps ground j 8; eight_times (part_area maps ground j Common);
    sown_area_def maps ground j; usual_area_def maps ground j;
    is_compared_def beside maps ground j);
  if t.#all <= 0 then { sown = -1; usual = -1; beside } else { sown = 8 * t.#sown; usual = t.#eight; beside }

(* [years] has the classes, and [compared] the land that each of them was worked out from. *)
type droughts = { known : bool; years : Season_join.drought list; compared : compared list }

(* [Season_join.drought] cuts the season out of the weather and gives it the land of whole classes. The land of the pixels
   takes its place, and the classes are those of that season. *)
let rec droughts (maps : maps) (ground : Zone.areas) (x : Season_spec.weather)
    (areas : {a : int iarray | Iarray.length maps <= 80 && years_hold a maps ground 0 (Iarray.length maps)})
    (j : {j : int | 0 <= j && j <= Iarray.length maps}) :
    {d : droughts | d.known = false || (are_droughts d.years x maps ground j (Iarray.length maps)
      && are_compared d.compared maps ground j (Iarray.length maps)
      && (j = Iarray.length maps || Season_spec.good_weather x (Iarray.length maps)))} =
  let m = Iarray.length maps in
  if j = m then begin
    let years : Season_join.drought list = [] in let compared : compared list = [] in
    ghost_ (are_droughts_def years x maps ground j m; are_compared_def compared maps ground j m); { known = true; years; compared }
  end else begin
    let d = Season_join.drought areas x m j in
    let all = Season_join.add areas j 14 in
    let rest = droughts maps ground x areas (j + 1) in
    if d.ok && 0 <= all && rest.known then begin
      ghost_ (year_of_hold areas maps ground 0 m j; year_holds_def areas maps ground j);
      let l = land_of_season maps ground j all in
      let season : Drought_spec.season = { d.season with sown = l.sown; usual = l.usual } in
      ghost_ (Season_spec.labels_def season; Season_spec.classes_def season; Season_spec.spell_def season);
      let d' : Season_join.drought = { ok = true; season; labels = Drought_kernel.all_weeks season 25 0;
        windows = Drought_kernel.all_windows season 25 0; dry_spell = Drought_kernel.spell season 25 } in
      let years : Season_join.drought list = d' :: rest.years in let compared = l.beside :: rest.compared in
      ghost_ (Season_spec.good_weather_def x m; land_put d.season x areas maps ground j season;
              same_itself d'.labels; same_itself d'.windows;
              is_drought_def d' x maps ground j; are_droughts_def years x maps ground j m; are_compared_def compared maps ground j m);
      { known = true; years; compared }
    end else { known = false; years = []; compared = [] }
  end
[@@decreases let j : int = j in let m : int = Iarray.length maps in if j < m then m - j else 0]

(* {1 Pixels from the values of the published maps} *)

let rec (check_row @ total) (row : Zone.row) (raw : int iarray) (from : int)
    (n : {n : int | 0 <= n && n <= Iarray.length row}) : {b : bool | b = row_reads row raw from n} =
  ghost_ (row_reads_def row raw from n);
  if n = 0 then true
  else begin
    let v = get raw (from + (n - 1)) in
    Zone_kernel.get row (n - 1) = Zone_kernel.code (0 <= v) v && check_row row raw from (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (z : Zone.rows) (raw : int iarray) (width : int)
    (r : {r : int | 0 <= r && r <= Iarray.length z}) (from : int) : {b : bool | b = rows_read z raw width r from} =
  ghost_ (rows_read_def z raw width r from);
  if r = Iarray.length z then from = Iarray.length raw
  else begin
    let row : Zone.row = Iarray.Refined.get z r in
    Iarray.length row = width && check_row row raw from (Iarray.length row)
    && check_rows z raw width (r + 1) (from + width)
  end
[@@decreases let r : int = r in Iarray.length z - r]

let rec (check_maps @ total) (maps : maps) (raws : int iarray list) (width : int) (j : {j : int | 0 <= j}) :
    {b : bool | b = maps_read maps raws width j} =
  ghost_ (maps_read_def maps raws width j);
  match raws with
  | [] -> j = Iarray.length maps
  | raw :: rest ->
    if j < Iarray.length maps then
      check_rows (Iarray.Refined.get maps j) raw width 0 0 && check_maps maps rest width (j + 1)
    else false

let rec (check_ground @ total) (ground : Zone.areas) (given : int iarray)
    (r : {r : int | 0 <= r && r <= Iarray.length ground}) : {b : bool | b = ground_reads ground given r} =
  ghost_ (ground_reads_def ground given r);
  if r = Iarray.length ground then Iarray.length ground = Iarray.length given
  else Zone_kernel.ground ground r = get given r && 1 <= get given r && check_ground ground given (r + 1)
[@@decreases let r : int = r in Iarray.length ground - r]

(* {1 The whole way} *)

(* Whether the areas from row [r] on fit a pixel. *)
let rec areas_fit (given : int iarray) (r : {r : int | 0 <= r && r <= Iarray.length given}) : {b : bool | true} =
  if r = Iarray.length given then true
  else let a = get given r in 1 <= a && a <= 2_000_000_000 && areas_fit given (r + 1)
[@@decreases let r : int = r in Iarray.length given - r]

type answer = {
  read : bool;      (* the pixels are those of the maps *)
  accepted : bool;  (* they are, and the crops and the drought are those of the pixels *)
  maps : maps;
  ground : Zone.areas;
  crops : Season_join.crops;
  drought : Season_join.drought list;
  compared : compared list;  (* the land that the area sown of each year was compared on *)
}

(* From the values of the published maps, one array for each year, the area of a pixel of
   each row and the weather, to the crop figures and the drought classes of every year. *)
let run (raws : int iarray list) (width : int) (given : int iarray) (x : Season_spec.weather) :
    {a : answer | (a.read || a.accepted = false)
      && (a.read = false || (maps_read a.maps raws width 0 && ground_reads a.ground given 0))
      && (a.accepted = false || (a.crops.accepted
          && Season_spec.good_weather x (Iarray.length a.maps)
          && are_years a.crops.of_years a.maps a.ground 0 (Iarray.length a.maps)
          && Crops_spec.all_right 0 (Crops_spec.largest 0 a.crops.of_years) a.crops.of_years a.crops.figures
          && are_droughts a.drought x a.maps a.ground 0 (Iarray.length a.maps)
          && are_compared a.compared a.maps a.ground 0 (Iarray.length a.maps)))} =
  let height = Iarray.length given in
  let number (raw : int iarray) (i : int) = get raw i in
  if width < 0 || width > 40_000 || height > 40_000 || not (areas_fit given 0) then
    { read = false; accepted = false; maps = Iarray.of_list []; ground = Iarray.of_list []; crops = no_crops; drought = []; compared = [] }
  else
  let zone (raw : int iarray) : Zone.rows = Zone_input.rows height (fun r ->
    Zone_input.row width (fun c -> number raw (r * width + c) >= 0) (fun c -> number raw (r * width + c))) in
  let maps : maps = (Iarray.of_list : Zone.rows list -> Zone.rows iarray)
    ((List.map : (int iarray -> Zone.rows) -> int iarray list -> Zone.rows list) zone raws) in
  let ground = Zone_input.areas height (fun r -> number given r) in
  let read = check_maps maps raws width 0 && check_ground ground given 0 in
  let refused = { read; accepted = false; maps; ground; crops = no_crops; drought = []; compared = [] } in
  let r = class_areas maps ground in
  if not read || not r.held || Iarray.length maps < 1 then refused
  else begin
    let c = crops maps ground r.areas in
    let d = droughts maps ground x r.areas 0 in
    if c.accepted && d.known then { read; accepted = true; maps; ground; crops = c; drought = d.years; compared = d.compared }
    else refused
  end
