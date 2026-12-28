(* No word is lost: what a word adds to the state weighs one word. *)
open Area_spec
open Figures_spec
open Text
type t = Bigint.t
let[@def] rec w_numbers (l : t list) : t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (w_numbers later)
let[@def] rec w_ring (l : corner list) : t = match l with [] -> 1Z | _ :: later -> Bigint.add 2Z (w_ring later)
let[@def] rec w_rings (l : corner list list) : t = match l with [] -> 0Z | r :: later -> Bigint.add (w_ring r) (w_rings later)
let[@def] rec w_parts (l : shape) : t = match l with [] -> 0Z | r :: later -> Bigint.add (Bigint.add 1Z (w_rings r)) (w_parts later)
let[@def] rec w_rows (l : t list list) : t = match l with [] -> 0Z | r :: later -> Bigint.add (Bigint.add 1Z (w_numbers r)) (w_rows later)
let[@def] rec w_polygons (l : polygon list) : t = match l with [] -> 0Z | p :: later -> Bigint.add (Bigint.add 2Z (w_parts p.parts)) (w_polygons later)
let[@def] rec w_shapes (l : shape list) : t = match l with [] -> 0Z | p :: later -> Bigint.add (Bigint.add 1Z (w_parts p)) (w_shapes later)
let[@def] rec w_maps (l : raster list) : t = match l with [] -> 0Z | m :: later -> Bigint.add (Bigint.add 8Z (w_rows m.values)) (w_maps later)
let[@def] w_asked (s : state) : t =
  match s.asked with
  | None -> 0Z
  | Some r -> if s.no_map then 3Z else (match r with
    | Shares | Villages -> 1Z | Largest _ | Listed _ | Yield _ | Stage _ -> 3Z | Rocks _ -> 3Z | Mean (_, m) -> Bigint.add 3Z (w_maps [m]) | Intensity (_, _, l) -> Bigint.add 4Z (w_maps l))
let[@def] w_state (s : state) : t =
  Bigint.add (Bigint.add (Bigint.add (w_numbers s.numbers) (w_rings s.rings)) (Bigint.add (w_parts s.parts) (w_rows s.rows)))
    (Bigint.add (Bigint.add (w_polygons s.polygons) (w_shapes s.shapes_read)) (Bigint.add (Bigint.add (w_maps s.maps) (w_asked s))
      (Bigint.add (Bigint.add (match s.by_read with None -> 0Z | Some _ -> 1Z) (match s.gap_read with None -> 0Z | Some _ -> 1Z)) (match s.unit_read with None -> 0Z | Some _ -> 2Z))))

let rec (corners_weigh @ total) (l : t list) : {u : unit | not (is_even l) || w_ring (corners l) = Bigint.add 1Z (w_numbers l)} =
  is_even_def l; corners_def l; w_numbers_def l;
  match l with
  | [] -> w_ring_def []
  | x :: m -> w_numbers_def m; (match m with [] -> () | y :: later -> corners_weigh later; w_ring_def (corners l))

let (numbers_weigh @ total) (l : t list) : {u : unit | match l with
    | [] -> w_numbers l = 0Z | [_] -> w_numbers l = 1Z | [_; _] -> w_numbers l = 2Z | [_; _; _; _; _; _; _] -> w_numbers l = 7Z | _ -> true} =
  w_numbers_def l; match l with [] -> () | _ :: a -> w_numbers_def a; (match a with [] -> () | _ :: b -> w_numbers_def b; (match b with [] -> () | _ :: c -> w_numbers_def c;
    (match c with [] -> () | _ :: d -> w_numbers_def d; (match d with [] -> () | _ :: e -> w_numbers_def e; (match e with [] -> () | _ :: f -> w_numbers_def f; (match f with [] -> () | _ :: g -> w_numbers_def g))))))

let (kept @ total) (w : word) (s : {s : state | not s.no_map}) : {u : unit | (step w s).failed || w_state (step w s) = Bigint.add 1Z (w_state s)} =
  let r = step w s in
  step_def w s; fail_def s; w_state_def s; w_state_def r; unasked_def s; plain_def s; no_maps_def s; none_left_def s; no_rings_def s; no_parts_def s; no_rows_def s; with_unit_def s;
  w_asked_def s; w_asked_def r; numbers_weigh s.numbers; corners_weigh s.numbers;
  w_numbers_def []; w_numbers_def r.numbers; w_rings_def []; w_rings_def r.rings; w_parts_def []; w_parts_def r.parts; w_rows_def []; w_rows_def r.rows;
  w_polygons_def r.polygons; w_shapes_def r.shapes_read; w_maps_def []; w_maps_def r.maps; w_maps_def s.maps;
  ask_def s Shares; ask_def s Villages;
  match w with
  | Largest_ | List_ | Yield_ | Stage_ -> (match s.numbers with [n; d] -> let f = { n; d } in ask_def s (Largest f); ask_def s (Listed f); ask_def s (Yield f); ask_def s (Stage f) | _ -> ())
  | Rocks_ -> (match s.numbers, s.by_read with [a], Some by -> ask_def s (Rocks (a, by)) | _ -> ())
  | Mean_ -> (match s.numbers, s.maps with [n; d], [m] -> ask_def s (Mean ({ n; d }, m)) | _ -> ())
  | Intensity_ -> (match s.numbers, s.gap_read with [n; d], Some gap -> ask_def s (Intensity ({ n; d }, gap, s.maps)) | _ -> ())
  | _ -> ()

(* A number has digits only, after at most one minus. *)
let[@def] rec odd_sign (w : text) : bool = match w with [] -> false | c :: later -> c < 48 || c > 57 || odd_sign later
let rec (value_digits @ total) (size : {v : t | Bigint.( <= ) 0Z v}) (w : text) : {u : unit | if odd_sign w then value size w = -1Z else Bigint.( <= ) 0Z (value size w)} =
  value_def size w; odd_sign_def w; match w with [] -> () | c :: later -> is_digit_def c; if is_digit c then value_digits (Bigint.add (Bigint.mul 10Z size) (Bigint.of_int (c - 48))) later else ()
let (only_digits @ total) (w : text) : {u : unit | match number w with Number _ -> (match w with [] -> false | c :: later -> if c = 45 then not (odd_sign later) else not (odd_sign w)) | _ -> true} =
  number_def w; value_digits 0Z w; match w with [] -> () | _ :: later -> value_digits 0Z later
