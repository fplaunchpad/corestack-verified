(* The ground area of all pixels with one of two or three codes, from the values of the land cover map.

   A map is a list of rows of values: -1 outside the watershed, 1 to 13 for a class of land, and any other number
   for a pixel inside without data. All pixels of a row have one area, in square centimetres. *)
open Values
module Zone = Areas.Zone
module Kernel = Areas.Kernel

type plot = { values : int iarray iarray; ground : int iarray }

(* {1 What is accepted} *)

let[@def] value_fits (_ : int) (v : int) = -1 <= v
let[@def] row_fits (w : int) (_ : int) (r : int iarray) =
  Iarray.length r = w && Fill.every value_fits r 0 (Iarray.length r)
let[@def] ground_fits (_ : int) (a : int) = 1 <= a && a <= 2_000_000_000

(* The length of the first row. *)
let[@def] width (m : int iarray iarray) =
  if 0 < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = 0 in
    let r : int iarray = Iarray.Refined.get m j in
    Iarray.length r
  else 0

(* Rows of one length, an area for each row, and at most 40,000 rows and columns. *)
let[@def] good (p : plot) =
  let n : int = Iarray.length p.values in
  n <= 40_000 && width p.values <= 40_000 && Iarray.length p.ground = n
  && Fill.every (row_fits (width p.values)) p.values 0 n && Fill.every ground_fits p.ground 0 n

(* {1 Definition} *)

(* Which pixels are counted: those with one of two or three codes, or those inside without data. *)
type which = Either of int * int | Three of int * int * int | No_data

let[@def] counts (w : which) (v : int) =
  match w with Either (p, q) -> v = p || v = q | Three (p, q, s) -> v = p || v = q || v = s | No_data -> 0 <= v && not (1 <= v && v <= 13)

(* The area of the pixels that count among the first [n] of a row, for pixels of the area [a]. *)
let[@def] rec row_area (w : which) (r : int iarray) (a : int) (n : int) =
  if 0 < n then row_area w r a (n - 1) + (if counts w (item r (n - 1)) then a else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] in_row (w : which) (p : plot) (r : int) =
  if 0 <= r && r < Iarray.length p.values then
    let j : {i : int | 0 <= i && i < Iarray.length p.values} = r in
    let row : int iarray = Iarray.Refined.get p.values j in
    row_area w row (item p.ground r) (Iarray.length row)
  else 0

(* The same over the first [n] rows. *)
let[@def] rec area (w : which) (p : plot) (n : int) =
  if 0 < n then area w p (n - 1) + in_row w p (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [cm2] is the area, [m2] the same in square metres, to the nearest and a half going up: a ten-thousandth of a hectare.
   [unknown] is the area inside without data. *)
type figure = { cm2 : int; m2 : int; unknown : int }

let[@def] is_figure (c : int) (d : int) (p : plot) (f : figure) =
  let n : int = Iarray.length p.values in
  f.cm2 = area (Either (c, d)) p n && f.unknown = area No_data p n && Rounding.rounds Rounding.Nearest f.cm2 10_000 f.m2

(* Nothing when the input is not accepted, and only then. *)
let[@def] right (c : int) (d : int) (p : plot) (o : figure option) =
  match o with None -> not (good p) | Some f -> good p && is_figure c d p f

(* {1 The zone that [Areas.Kernel] takes} *)

let[@def] code_is (r : int iarray) (i : int) (c : Zone.code) =
  let c : int = c in c = Zone.meaning (0 <= item r i) (item r i)
let[@def] row_is (m : int iarray iarray) (r : int) (z : Zone.row) =
  if 0 <= r && r < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = r in
    let row : int iarray = Iarray.Refined.get m j in
    Iarray.length z = Iarray.length row && Fill.every (code_is row) z 0 (Iarray.length row)
  else false
let[@def] ground_is (g : int iarray) (i : int) (a : Zone.pixel_area) =
  let a : int = a in a = item g i

let (width_of @ total) (m : int iarray iarray) : {w : int | w = width m && 0 <= w} =
  ghost_ (width_def m);
  if 0 < Iarray.length m then Iarray.length (Iarray.Refined.get m 0) else 0

let (check_good @ total) (p : plot) : {b : bool | b = good p} =
  ghost_ (good_def p);
  let v = p.values in
  let n = Iarray.length v in
  let w = width_of v in
  n <= 40_000 && w <= 40_000 && Iarray.length p.ground = n
  && Helpers.check (row_fits w) v (fun i ->
       let r = Iarray.Refined.get v i in
       ghost_ (row_fits_def w i r);
       Iarray.length r = w
       && Helpers.check value_fits r (fun k -> let x = Iarray.Refined.get r k in ghost_ (value_fits_def k x); -1 <= x) 0) 0
  && Helpers.check ground_fits p.ground (fun i ->
       let a = Iarray.Refined.get p.ground i in ghost_ (ground_fits_def i a); 1 <= a && a <= 2_000_000_000) 0

(* Arrays to take others from, as Vox has no total function that makes one of these types. *)
type space = {
  codes : {c : Zone.code iarray | Iarray.length c = 40_000};
  rows : {z : Zone.row iarray | Iarray.length z = 40_000};
  areas : {a : Zone.areas | Iarray.length a = 40_000};
}

(* The only step that is not total: it stops the program when there is no memory. It is given nothing of the input. *)
let space () : space =
  let codes = (Iarray.init : int -> local_ (int -> Zone.code) -> Zone.code iarray) 40_000 (fun _ -> 15) in
  let none : Zone.row = [: :] in
  let rows = (Iarray.init : int -> local_ (int -> Zone.row) -> Zone.row iarray) 40_000 (fun _ -> none) in
  let areas = (Iarray.init : int -> local_ (int -> Zone.pixel_area) -> Zone.pixel_area iarray) 40_000 (fun _ -> 0) in
  { codes; rows; areas }

let (codes @ total) (r : int iarray) (t : {t : Zone.row | Iarray.length t = Iarray.length r}) : {z : Zone.row | Iarray.length z = Iarray.length r && Fill.every (code_is r) z 0 (Iarray.length r)} =
  let n = Iarray.length r in
  Fill.tabulate (code_is r) n (fun i ->
    let v = get r i in
    let c : Zone.code = Kernel.code (0 <= v) v in
    ghost_ (code_is_def r i c); c) t

type rows_of = {m : int iarray iarray | Iarray.length m <= 40_000 && width m <= 40_000 && Fill.every (row_fits (width m)) m 0 (Iarray.length m)}
let (zone @ total) (s : space) (m : rows_of) : {z : Zone.rows | Iarray.length z = Iarray.length m && Fill.every (row_is m) z 0 (Iarray.length m)} =
  let n = Iarray.length m in
  let w = width_of m in
  let t : Zone.row = Vox_iarray.sub s.codes 0 w in
  Fill.tabulate (row_is m) n (fun i ->
    let r = Iarray.Refined.get m i in
    ghost_ (Fill.every_at (row_fits w) m i 0 n; row_fits_def w i r);
    let z = codes r t in
    ghost_ (row_is_def m i z); z) (Vox_iarray.sub s.rows 0 n)

let (grounds @ total) (s : space) (g : {g : int iarray | Iarray.length g <= 40_000 && Fill.every ground_fits g 0 (Iarray.length g)}) :
    {a : Zone.areas | Iarray.length a = Iarray.length g && Fill.every (ground_is g) a 0 (Iarray.length g)} =
  let n = Iarray.length g in
  Fill.tabulate (ground_is g) n (fun i ->
    let v = Iarray.Refined.get g i in
    ghost_ (Fill.every_at ground_fits g i 0 n; ground_fits_def i v; item_def g i);
    let a : Zone.pixel_area = v in
    ghost_ (ground_is_def g i a); a) (Vox_iarray.sub s.areas 0 n)

(* {1 From the codes back to the values} *)

let (pixel_says @ total) (r : int iarray) (z : {z : Zone.row | Iarray.length z = Iarray.length r && Fill.every (code_is r) z 0 (Iarray.length r)})
    (i : {i : int | 0 <= i && i < Iarray.length r}) :
    {u : unit | Zone.pixel z i = Zone.meaning (0 <= item r i) (item r i)} =
  let c : Zone.code = Iarray.Refined.get z i in
  Fill.every_at (code_is r) z i 0 (Iarray.length r); code_is_def r i c; Zone.pixel_def z i

type land_code = {c : int | 1 <= c && c <= 13}

let rec (row_adds @ total) (r : int iarray) (z : {z : Zone.row | Iarray.length z = Iarray.length r && Fill.every (code_is r) z 0 (Iarray.length r)})
    (a : int) (c : land_code) (d : {d : land_code | c <> d}) (n : {n : int | 0 <= n && n <= Iarray.length r}) :
    {u : unit | row_area (Either (c, d)) r a n = Zone.part z a c n + Zone.part z a d n && row_area No_data r a n = Zone.part z a 14 n} =
  row_area_def (Either (c, d)) r a n; row_area_def No_data r a n;
  Zone.part_def z a c n; Zone.part_def z a d n; Zone.part_def z a 14 n;
  if n = 0 then () else begin
    row_adds r z a c d (n - 1); pixel_says r z (n - 1);
    let v = item r (n - 1) in
    Zone.meaning_def (0 <= v) v; counts_def (Either (c, d)) v; counts_def No_data v
  end
[@@decreases let n : int = n in n]

let (in_row_adds @ total) (p : {p : plot | good p})
    (z : {z : Zone.rows | Iarray.length z = Iarray.length p.values && Fill.every (row_is p.values) z 0 (Iarray.length p.values)})
    (a : {a : Zone.areas | Iarray.length a = Iarray.length p.ground && Fill.every (ground_is p.ground) a 0 (Iarray.length p.ground)})
    (c : land_code) (d : {d : land_code | c <> d}) (r : {r : int | 0 <= r && r < Iarray.length p.values}) :
    {u : unit | in_row (Either (c, d)) p r = Zone.in_row z a c r + Zone.in_row z a d r && in_row No_data p r = Zone.in_row z a 14 r} =
  good_def p;
  in_row_def (Either (c, d)) p r; in_row_def No_data p r;
  Zone.in_row_def z a c r; Zone.in_row_def z a d r; Zone.in_row_def z a 14 r;
  let row = Iarray.Refined.get p.values r in
  let zr : Zone.row = Iarray.Refined.get z r in
  let g : Zone.pixel_area = Iarray.Refined.get a r in
  Fill.every_at (row_is p.values) z r 0 (Iarray.length p.values); row_is_def p.values r zr;
  Fill.every_at (ground_is p.ground) a r 0 (Iarray.length p.ground); ground_is_def p.ground r g; Zone.area_at_def a r;
  row_adds row zr (item p.ground r) c d (Iarray.length row)

let rec (adds @ total) (p : {p : plot | good p})
    (z : {z : Zone.rows | Iarray.length z = Iarray.length p.values && Fill.every (row_is p.values) z 0 (Iarray.length p.values)})
    (a : {a : Zone.areas | Iarray.length a = Iarray.length p.ground && Fill.every (ground_is p.ground) a 0 (Iarray.length p.ground)})
    (c : land_code) (d : {d : land_code | c <> d}) (n : {n : int | 0 <= n && n <= Iarray.length p.values}) :
    {u : unit | area (Either (c, d)) p n = Zone.area z a c n + Zone.area z a d n && area No_data p n = Zone.area z a 14 n} =
  area_def (Either (c, d)) p n; area_def No_data p n; Zone.area_def z a c n; Zone.area_def z a d n; Zone.area_def z a 14 n;
  if n = 0 then () else begin adds p z a c d (n - 1); in_row_adds p z a c d (n - 1) end
[@@decreases let n : int = n in n]

(* {1 The program} *)

(* The sum for the codes [c] and [d]: the areas of the two codes and of the land without data from [Areas.Kernel], added. *)
let (both @ total) (s : space) (c : land_code) (d : {d : land_code | c <> d}) (p : plot) : {o : figure option | right c d p o} =
  if check_good p then begin
    ghost_ (good_def p);
    let z = zone s p.values in
    let a = grounds s p.ground in
    let #{ Kernel.a = x; b = y; c = unknown } = Kernel.totals z a c d 14 in
    let cm2 = x + y in
    let m2 = Rounding.divide Rounding.Nearest cm2 10_000 in
    let f = { cm2; m2; unknown } in
    ghost_ (adds p z a c d (Iarray.length p.values); is_figure_def c d p f; right_def c d p (Some f));
    Some f
  end else begin ghost_ (right_def c d p None); None end

(* {1 The figure a second time}  An area is a number of pixels times the area of one, row by row, in numbers without a
   bound. So no sum is lost to the size of a machine number. *)

let[@def] rec number (w : which) (r : int iarray) (n : int) =
  if 0 < n then number w r (n - 1) + (if counts w (item r (n - 1)) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] number_in (w : which) (p : plot) (r : int) =
  if 0 <= r && r < Iarray.length p.values then
    let j : {i : int | 0 <= i && i < Iarray.length p.values} = r in
    let row : int iarray = Iarray.Refined.get p.values j in
    number w row (Iarray.length row)
  else 0

let[@def] rec tally (w : which) (p : plot) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (tally w p (n - 1)) (Bigint.mul (Bigint.of_int (number_in w p (n - 1))) (Bigint.of_int (item p.ground (n - 1)))) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let (more @ total) (k : Bigint.t) (a : Bigint.t) : {u : unit | Bigint.mul (Bigint.add k 1Z) a = Bigint.add (Bigint.mul k a) a && Bigint.mul 0Z a = 0Z} = ()

let rec (row_tally @ total) (w : which) (r : int iarray) (a : {a : int | 1 <= a && a <= 2_000_000_000}) (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | Bigint.of_int (row_area w r a n) = Bigint.mul (Bigint.of_int (number w r n)) (Bigint.of_int a)
      && 0 <= number w r n && number w r n <= n && 0 <= row_area w r a n && row_area w r a n <= n * 2_000_000_000} =
  row_area_def w r a n; number_def w r n; more (Bigint.of_int (number w r (n - 1))) (Bigint.of_int a);
  if n = 0 then () else row_tally w r a (n - 1)
[@@decreases let n : int = n in n]

let rec (area_tally @ total) (w : which) (p : {p : plot | good p}) (n : {n : int | 0 <= n && n <= Iarray.length p.values}) :
    {u : unit | Bigint.of_int (area w p n) = tally w p n && 0 <= area w p n && area w p n <= n * 80_000_000_000_000} =
  good_def p; area_def w p n; tally_def w p n;
  if n = 0 then () else begin
    let r : {r : int | 0 <= r && r < Iarray.length p.values && r = n - 1} = n - 1 in
    area_tally w p r; in_row_def w p r; number_in_def w p r;
    let row = Iarray.Refined.get p.values r in
    let a = Iarray.Refined.get p.ground r in
    Fill.every_at (row_fits (width p.values)) p.values r 0 (Iarray.length p.values); row_fits_def (width p.values) r row;
    Fill.every_at ground_fits p.ground r 0 (Iarray.length p.ground); ground_fits_def r a; item_def p.ground r;
    row_tally w row a (Iarray.length row)
  end
[@@decreases let n : int = n in n]

(* The area without data: the values that are neither outside (-1) nor a class (1 to 13). *)
let[@def] is_gap (v : int) = v = 0 || 13 < v
let[@def] rec gaps_in (r : int iarray) (n : int) =
  if n <= 0 then 0 else if is_gap (item r (n - 1)) then 1 + gaps_in r (n - 1) else gaps_in r (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] gaps_of (m : int iarray iarray) (r : int) = match Vox_iarray.at m r with Some row -> gaps_in row (Iarray.length row) | None -> 0
let[@def] rec gap_cm (p : plot) (n : int) : Bigint.t =
  if n <= 0 then 0Z else Bigint.add (Bigint.mul (Bigint.of_int (item p.ground (n - 1))) (Bigint.of_int (gaps_of p.values (n - 1)))) (gap_cm p (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (gaps_same @ total) (r : {r : int iarray | Fill.every value_fits r 0 (Iarray.length r)}) (n : {n : int | 0 <= n && n <= Iarray.length r}) :
    {u : unit | gaps_in r n = number No_data r n} =
  gaps_in_def r n; number_def No_data r n;
  if n = 0 then () else begin
    let v = item r (n - 1) in
    Fill.every_at value_fits r (n - 1) 0 (Iarray.length r); item_def r (n - 1); value_fits_def (n - 1) v; is_gap_def v; counts_def No_data v; gaps_same r (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (gaps_say @ total) (p : {p : plot | good p}) (n : {n : int | 0 <= n && n <= Iarray.length p.values}) : {u : unit | gap_cm p n = tally No_data p n} =
  gap_cm_def p n; tally_def No_data p n; good_def p;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < Iarray.length p.values} = n - 1 in
    let row = Iarray.Refined.get p.values r in
    gaps_say p r; number_in_def No_data p r; Vox_iarray.at_get p.values r; gaps_of_def p.values r;
    Fill.every_at (row_fits (width p.values)) p.values r 0 (Iarray.length p.values); row_fits_def (width p.values) r row;
    gaps_same row (Iarray.length row)
  end
[@@decreases let n : int = n in n]

(* {1 The refusals a second time}  What can be wrong with a map, each with its place. A map is refused when, and only when,
   one of these is so: [no_fault] and [fault]. *)

type fault =
  | Rows                  (* more than 40,000 rows *)
  | Columns               (* more than 40,000 columns *)
  | Grounds               (* not one ground area for each row *)
  | Length of int         (* this row has another length than the first *)
  | Value of int * int    (* in this row, at this place, there is a value below -1 *)
  | Ground of int         (* the ground area of this row is below 1 or above 2,000,000,000 *)

let[@def] length_of (m : int iarray iarray) (r : int) = match Vox_iarray.at m r with Some row -> Iarray.length row | None -> 0
let[@def] value_of (m : int iarray iarray) (r : int) (k : int) = match Vox_iarray.at m r with Some row -> item row k | None -> -1

let[@def] is_fault (p : plot) (f : fault) =
  match f with
  | Rows -> 40_000 < Iarray.length p.values
  | Columns -> 40_000 < length_of p.values 0
  | Grounds -> Iarray.length p.ground <> Iarray.length p.values
  | Length r -> 0 <= r && r < Iarray.length p.values && length_of p.values r <> length_of p.values 0
  | Value (r, k) -> 0 <= r && r < Iarray.length p.values && 0 <= k && k < length_of p.values r && value_of p.values r k < -1
  | Ground r -> 0 <= r && r < Iarray.length p.ground && (item p.ground r < 1 || 2_000_000_000 < item p.ground r)

let (first_length @ total) (m : int iarray iarray) : {u : unit | width m = length_of m 0} =
  width_def m; length_of_def m 0; if 0 < Iarray.length m then Vox_iarray.at_get m 0 else Vox_iarray.at_outside m 0

let (no_fault @ total) (p : {p : plot | good p}) (f : fault) : {u : unit | not (is_fault p f)} =
  is_fault_def p f; good_def p; first_length p.values;
  let n = Iarray.length p.values in let w = width p.values in
  match f with
  | Length r when 0 <= r && r < n ->
    Fill.every_at (row_fits w) p.values r 0 n; row_fits_def w r (Iarray.Refined.get p.values r); length_of_def p.values r; Vox_iarray.at_get p.values r
  | Value (r, k) when 0 <= r && r < n ->
    let row = Iarray.Refined.get p.values r in
    Fill.every_at (row_fits w) p.values r 0 n; row_fits_def w r row; length_of_def p.values r; value_of_def p.values r k; Vox_iarray.at_get p.values r;
    if 0 <= k && k < Iarray.length row then begin Fill.every_at value_fits row k 0 (Iarray.length row); value_fits_def k (Iarray.Refined.get row k); item_def row k end else ()
  | Ground r when 0 <= r && r < Iarray.length p.ground ->
    Fill.every_at ground_fits p.ground r 0 n; ground_fits_def r (Iarray.Refined.get p.ground r); item_def p.ground r
  | _ -> ()

let (fault @ total) (p : {p : plot | not (good p)}) : {f : fault | is_fault p f} =
  good_def p; first_length p.values;
  let n = Iarray.length p.values in let w = width p.values in
  let f =
    if 40_000 < n then Rows else if 40_000 < w then Columns else if Iarray.length p.ground <> n then Grounds
    else if not (Fill.every (row_fits w) p.values 0 n) then begin
      let r = Fill.place (row_fits w) p.values 0 in
      let row = Iarray.Refined.get p.values r in
      Vox_iarray.at_get p.values r; row_fits_def w r row; length_of_def p.values r;
      if Iarray.length row <> w then Length r
      else begin
        let k = Fill.place value_fits row 0 in
        Vox_iarray.at_get row k; value_fits_def k (Iarray.Refined.get row k); value_of_def p.values r k; item_def row k; Value (r, k)
      end
    end else begin
      let r = Fill.place ground_fits p.ground 0 in
      Vox_iarray.at_get p.ground r; ground_fits_def r (Iarray.Refined.get p.ground r); item_def p.ground r; Ground r
    end in
  is_fault_def p f; f
