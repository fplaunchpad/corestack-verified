(* Entry 116, cropped-area-by-season-count: the area with a single crop of a watershed in one year.

   The area of the pixels with the code 8 or 9, added up from the land cover map by [Two_codes]. *)
open Values
open Two_codes

(* {1 The figure on the pixels}  The number of pixels in the first [n] of a row that have one crop, in kharif (8) or in another season (9), and over the first
   [n] rows that number times the area of a pixel of the row, without a bound. *)
let[@def] rec single_in (r : int iarray) (n : int) =
  if n <= 0 then 0
  else match item r (n - 1) with 8 | 9 -> 1 + single_in r (n - 1) | _ -> single_in r (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] pixels_of (p : plot) (r : int) =
  if 0 <= r && r < Iarray.length p.values then
    let j : {i : int | 0 <= i && i < Iarray.length p.values} = r in
    let row : int iarray = Iarray.Refined.get p.values j in
    single_in row (Iarray.length row)
  else 0

let[@def] rec square_cm (p : plot) (n : int) : Bigint.t =
  if n <= 0 then 0Z
  else Bigint.add (Bigint.mul (Bigint.of_int (item p.ground (n - 1))) (Bigint.of_int (pixels_of p (n - 1)))) (square_cm p (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The area is that of these pixels. In square metres it is at most half a square metre away. *)
let[@def] on_pixels (p : plot) (f : figure) =
  let all : Bigint.t = square_cm p (Iarray.length p.values) in
  Bigint.of_int f.cm2 = all
  && Bigint.sub all 5_000Z < Bigint.mul 10_000Z (Bigint.of_int f.m2) && Bigint.mul 10_000Z (Bigint.of_int f.m2) <= Bigint.add all 5_000Z
  && 0 <= f.cm2 && Bigint.of_int f.unknown = gap_cm p (Iarray.length p.values)

let rec (same_in @ total) (r : int iarray) (n : {n : int | 0 <= n}) : {u : unit | single_in r n = number (Either (8, 9)) r n} =
  single_in_def r n; number_def (Either (8, 9)) r n; counts_def (Either (8, 9)) (item r (n - 1));
  if n = 0 then () else same_in r (n - 1)
[@@decreases let n : int = n in n]

let rec (same_tally @ total) (p : plot) (n : {n : int | 0 <= n && n <= Iarray.length p.values}) : {u : unit | square_cm p n = tally (Either (8, 9)) p n} =
  square_cm_def p n; tally_def (Either (8, 9)) p n;
  if n = 0 then () else begin
    let r : {r : int | r = n - 1 && 0 <= r && r < Iarray.length p.values} = n - 1 in
    same_tally p r; pixels_of_def p r; number_in_def (Either (8, 9)) p r;
    let row = Iarray.Refined.get p.values r in same_in row (Iarray.length row)
  end
[@@decreases let n : int = n in n]

(* {1 The program} *)

(* Nothing when, and only when, the input is refused. *)
let[@def] is_single (p : plot) (o : figure option) =
  match o with None -> not (good p) | Some f -> good p && is_figure 8 9 p f && on_pixels p f

let (single @ total) (s : space) (p : plot) : {o : figure option | is_single p o} =
  let o = both s 8 9 p in
  ghost_ (right_def 8 9 p o; is_single_def p o;
    match o with
    | None -> ()
    | Some f ->
      let n : {n : int | n = Iarray.length p.values && 0 <= n} = Iarray.length p.values in
      is_figure_def 8 9 p f; on_pixels_def p f; same_tally p n; area_tally (Either (8, 9)) p n; area_tally No_data p n; gaps_say p n;
      Rounding.rounds_def Rounding.Nearest f.cm2 10_000 f.m2; Rounding.Exact.nearest_def f.cm2 10_000 f.m2);
  o

(* {1 The refusals a second time}  With a figure nothing is wrong with the map, and without one this is wrong. *)
let (accepted_says @ total) (p : plot) (f : {f : figure | is_single p (Some f)}) (w : fault) : {u : unit | on_pixels p f && not (is_fault p w)} =
  is_single_def p (Some f); no_fault p w
let (refused_says @ total) (p : {p : plot | is_single p None}) : {w : fault | is_fault p w} = is_single_def p None; fault p
