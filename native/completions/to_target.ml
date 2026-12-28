(* Entry 203, distance-to-target-value: the distance of every pixel from the nearest one with a given value.

   Distances are in thousandths of the unit in which the width of a pixel is given: millimetres for metres. *)
open Spec
open Near_laws
open Distances

(* [side] is the width of a pixel in thousandths of the unit of the map, and [gap] the value that stands for no data, when
   there is one. *)
type input = { values : grid; target : int; gap : int option; side : int }

let[@def] accepted (i : input) = is_map i.values && good_size (Side i.side) (Iarray.length i.values)

let[@def] wanted_in (i : input) : wanted = { low = i.target; high = i.target; gap = i.gap }

(* [mask] has 1 for the pixels with the value, and 0 for all others. *)
type maps = { mask : grid; distances : grid }

let[@def] measured (i : input) (r : maps) =
  let h : int = Iarray.length i.values in
  is_mask (wanted_in i) i.values r.mask && Iarray.length r.distances = h
  && Fill.every (is_row (Marked r.mask) (Side i.side) h (columns_in i.values)) r.distances 0 h

(* Nothing when, and only when, the input is refused. *)
let[@def] right (i : input) (o : maps option) = match o with None -> not (accepted i) | Some r -> accepted i && measured i r

let (to_target @ total) (i : input) : {o : maps option | right i o} =
  ghost_ (accepted_def i);
  if check_map i.values && check_size (Side i.side) (Iarray.length i.values) then begin
    ghost_ (is_map_def i.values);
    let w = count_columns i.values in
    let mask = mask { low = i.target; high = i.target; gap = i.gap } i.values in
    let distances = distances (Marked mask) (Side i.side) (Iarray.length i.values) w (first_row i.values) i.values in
    let r = { mask; distances } in
    ghost_ (wanted_in_def i; measured_def i r; right_def i (Some r));
    Some r
  end else begin ghost_ (right_def i None); None end

(* {1 A second time, on the values of the map} *)

let[@def] is_target (i : input) (x : int) (y : int) =
  cell i.values x y = i.target && (match i.gap with Some g -> cell i.values x y <> g | None -> true)

module Length = struct
  open Bigint
  (* The square of the length from one centre to the other, by its two sides. *)
  let[@def] span (side : int) (x : int) (y : int) (i : int) (j : int) =
    let across : Bigint.t = of_int side * (of_int x - of_int i) in
    let down : Bigint.t = of_int side * (of_int y - of_int j) in
    across * across + down * down
  let[@def] at_least (d : int) (squared : Bigint.t) = of_int d * of_int d <= squared
  let[@def] less_than_one_more (d : int) (squared : Bigint.t) = squared < (of_int d + 1Z) * (of_int d + 1Z)
  let (sides @ total) (s : Bigint.t) (a : Bigint.t) (b : Bigint.t) : {u : unit | (s * a) * (s * a) + (s * b) * (s * b) = (s * s) * (a * a + b * b)} = ()
  let (none @ total) (d : {d : Bigint.t | 0Z <= d && d * d <= 0Z}) : {u : unit | d = 0Z} = if d = 0Z then () else ()
end

let (square_is @ total) (side : int) (y : int) (x : int) (i : int) (j : int) :
    {u : unit | Exact.apart (Exact.square_mm (Side side) y) x y i j = Length.span side x y i j} =
  Exact.square_mm_def (Side side) y; Exact.apart_def (Exact.square_mm (Side side) y) x y i j; Length.span_def side x y i j;
  let open Bigint in Length.sides (of_int side) (of_int x - of_int i) (of_int y - of_int j)

let (read @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values})
    (x : {x : int | 0 <= x && x < columns_in i.values}) :
    {u : unit | is_distance (Marked r.mask) (Side i.side) (Iarray.length i.values) (columns_in i.values) y x (cell r.distances x y)} =
  let h = Iarray.length i.values in let w = columns_in i.values in let l = Marked r.mask in
  measured_def i r;
  let row = Iarray.Refined.get r.distances y in
  Fill.every_at (is_row l (Side i.side) h w) r.distances y 0 h; is_row_def l (Side i.side) h w y row;
  Fill.every_at (is_distance l (Side i.side) h w y) row x 0 w; cell_def r.distances x y; Values.item_def row x

(* A pixel [(x, y)] with a distance has a pixel with the value at that distance, to less than a thousandth. *)
let (reached @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values})
    (x : {x : int | 0 <= x && x < columns_in i.values && cell r.distances x y <> -1}) :
    {p : spot | 0 <= p.#column && p.#column < columns_in i.values && 0 <= p.#line && p.#line < Iarray.length i.values
      && is_target i p.#column p.#line && 0 <= cell r.distances x y
      && Length.at_least (cell r.distances x y) (Length.span i.side x y p.#column p.#line)
      && Length.less_than_one_more (cell r.distances x y) (Length.span i.side x y p.#column p.#line)} =
  let h = Iarray.length i.values in let w = columns_in i.values in let l = Marked r.mask in let d = cell r.distances x y in
  read i r y x; accepted_def i; is_map_def i.values; measured_def i r;
  let p = is_reached l (Side i.side) h w y x d in
  marked_says (wanted_in i) i.values r.mask p.#column p.#line; wanted_in_def i; is_wanted_def (wanted_in i) (cell i.values p.#column p.#line);
  is_target_def i p.#column p.#line; square_is i.side y x p.#column p.#line;
  let q = Length.span i.side x y p.#column p.#line in
  Exact.is_root_def q d; Length.at_least_def d q; Length.less_than_one_more_def d q;
  p

(* No pixel [(a, b)] with the value is nearer. When there is one, every pixel has a distance, and it has 0 itself. *)
let (nearest @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values})
    (x : {x : int | 0 <= x && x < columns_in i.values}) (a : {a : int | 0 <= a && a < columns_in i.values})
    (b : {b : int | 0 <= b && b < Iarray.length i.values && is_target i a b}) :
    {u : unit | 0 <= cell r.distances x y && Length.at_least (cell r.distances x y) (Length.span i.side x y a b)
      && (a <> x || b <> y || cell r.distances x y = 0)} =
  let h = Iarray.length i.values in let w = columns_in i.values in let l = Marked r.mask in let d = cell r.distances x y in
  read i r y x; accepted_def i; is_map_def i.values; measured_def i r;
  marked_says (wanted_in i) i.values r.mask a b; wanted_in_def i; is_wanted_def (wanted_in i) (cell i.values a b); is_target_def i a b;
  none_nearer l (Side i.side) h w y x d a b; square_is i.side y x a b; Length.at_least_def d (Length.span i.side x y a b);
  if a = x && b = y then begin Length.span_def i.side x y a b; Length.none (Bigint.of_int d) end else ()

(* The mask has 1 at the pixels with the value and 0 at all others, and both maps have the rows and columns of the input. *)
let (mask_says @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values})
    (x : {x : int | 0 <= x && x < columns_in i.values}) : {u : unit | cell r.mask x y = (if is_target i x y then 1 else 0)} =
  accepted_def i; measured_def i r; is_map_def i.values; is_target_def i x y; wanted_in_def i;
  let k = wanted_in i in let m = i.values in let z = r.mask in
  is_wanted_def k (cell m x y); is_mask_def k m z; cell_def z x y; cell_def m x y;
  let a = Iarray.Refined.get m y in let b = Iarray.Refined.get z y in
  Fill.every_at (row_fits (columns_in m)) m y 0 (Iarray.length m); row_fits_def (columns_in m) y a;
  Fill.every_at (mark_row k m) z y 0 (Iarray.length m); mark_row_def k m y b;
  Fill.every_at (mark k a) b x 0 (Iarray.length a); mark_def k a x (Iarray.Refined.get b x); Values.item_def b x

let (sizes_say @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < Iarray.length i.values}) :
    {u : unit | Iarray.length r.mask = Iarray.length i.values && Iarray.length r.distances = Iarray.length i.values
      && length_of r.mask y = length_of i.values y && length_of r.distances y = length_of i.values y} =
  accepted_def i; measured_def i r; let k = wanted_in i in let m = i.values in let z = r.mask in
  is_mask_def k m z; rows_say m y; length_of_def z y; length_of_def m y; length_of_def r.distances y;
  Vox_iarray.at_get z y; Vox_iarray.at_get m y; Vox_iarray.at_get r.distances y;
  Fill.every_at (mark_row k m) z y 0 (Iarray.length m); mark_row_def k m y (Iarray.Refined.get z y);
  let l = Marked r.mask in let h = Iarray.length m in let w = columns_in m in
  Fill.every_at (is_row l (Side i.side) h w) r.distances y 0 h; is_row_def l (Side i.side) h w y (Iarray.Refined.get r.distances y)

(* {1 The refusals a second time} *)

type fault = In_map of map_fault | In_width of size_fault
let[@def] is_fault (i : input) (f : fault) =
  match f with In_map f -> is_map_fault i.values f | In_width f -> is_size_fault (Side i.side) 0 f

let (refused_says @ total) (i : {i : input | right i None}) : {f : fault | is_fault i f} =
  right_def i None; accepted_def i; let h = Iarray.length i.values in
  let f = if is_map i.values then In_width (size_fault (Side i.side) h) else In_map (map_fault i.values) in
  is_fault_def i f; (match f with In_width f -> is_size_fault_def (Side i.side) h f; is_size_fault_def (Side i.side) 0 f | _ -> ());
  f
let (accepted_says @ total) (i : input) (r : {r : maps | right i (Some r)}) (f : fault) : {u : unit | not (is_fault i f) && accepted i && measured i r} =
  right_def i (Some r); accepted_def i; is_fault_def i f; let h = Iarray.length i.values in
  match f with
  | In_map f -> no_map_fault i.values f
  | In_width f -> no_size_fault (Side i.side) h f; is_size_fault_def (Side i.side) h f; is_size_fault_def (Side i.side) 0 f
