(* Made-up outlines with known answers. *)
open Outline_spec
open Outline_answer

let wrong = ref 0
let check name ok = if not ok then incr wrong; Printf.printf "%s %s\n" (if ok then "ok   " else "WRONG") name

(* Pixels of 2 by 2 units, the first with its north-west corner at (0, 0). So the centre
   of row r and column c is at (2c + 1, -2r - 1). *)
let g : grid = { west = 0Z; north = 0Z; half_width = 1Z; half_height = 1Z }
let point (x, y) : point = { x = Bigint.of_int x; y = Bigint.of_int y }
let ring l : ring = List.map point l
let box w n e s = ring [ (w, n); (e, n); (e, s); (w, s) ]

let answer region = Outline_kernel.outline g region
(* The pixels as (row, column), with none twice. *)
let pixels region = match answer region with
  | Outline w ->
    List.concat (List.init w.height (fun i -> List.filter_map (fun k ->
      if has w (w.row + i) (w.col + k) then Some (w.row + i, w.col + k) else None) (List.init w.width Fun.id)))
  | _ -> failwith "refused"
let square r0 c0 r1 c1 = List.concat (List.init (r1 - r0 + 1) (fun i -> List.init (c1 - c0 + 1) (fun k -> r0 + i, c0 + k)))
let is name region want = check name (pixels region = want)

let () =
  is "corners on the corners of pixels" [ [ box 0 0 6 (-4) ] ] (square 0 0 1 2);
  is "corners on centres: west and south edge in, east and north edge out" [ [ box 1 (-1) 7 (-5) ] ] (square 1 0 2 2);
  is "between two centres" [ [ box 2 (-2) 3 (-3) ] ] [];
  is "around one centre" [ [ box 2 (-2) 4 (-4) ] ] [ (1, 1) ];
  is "north and west of the grid" [ [ box (-4) 4 2 (-2) ] ] (square (-2) (-2) 0 0);
  is "a hole" [ [ box 0 0 6 (-6); box 2 (-2) 4 (-4) ] ] (List.filter (( <> ) (1, 1)) (square 0 0 2 2));
  is "a hole with its edges on centres" [ [ box 0 0 6 (-6); box 1 (-1) 3 (-3) ] ] (List.filter (( <> ) (1, 0)) (square 0 0 2 2));
  is "two holes" [ [ box 0 0 10 (-6); box 2 (-2) 4 (-4); box 6 (-2) 8 (-4) ] ]
    (List.filter (fun p -> p <> (1, 1) && p <> (1, 3)) (square 0 0 2 4));
  is "a hole with three corners" [ [ box 0 0 6 (-6); ring [ (0, 0); (6, -6); (0, -6) ] ] ] [ (0, 0); (0, 1); (0, 2); (1, 1); (1, 2); (2, 2) ];
  is "two parts" [ [ box 0 0 2 (-2) ]; [ box 4 0 6 (-2) ] ] [ (0, 0); (0, 2) ];
  is "parts that overlap" [ [ box 0 0 4 (-2) ]; [ box 2 0 6 (-2) ] ] (square 0 0 0 2);
  is "one part with rings that overlap" [ [ box 0 0 4 (-2); box 2 0 6 (-2) ] ] [ (0, 0); (0, 2) ];
  is "a corner on a centre, seen from the west" [ [ ring [ (0, 0); (3, -3); (0, -6) ] ] ] [ (1, 0) ];
  is "a corner on a centre, seen from the east" [ [ ring [ (6, 0); (3, -3); (6, -6) ] ] ] [ (0, 2); (1, 1); (1, 2); (2, 2) ];
  is "a slanted edge through centres, west of it" [ [ ring [ (0, 0); (6, -6); (0, -6) ] ] ] [ (1, 0); (2, 0); (2, 1) ];
  is "a slanted edge through centres, east of it" [ [ ring [ (0, 0); (6, 0); (6, -6) ] ] ] [ (0, 0); (0, 1); (0, 2); (1, 1); (1, 2); (2, 2) ];
  let spans name region want = check name (match answer region with
    | Outline w -> w.rows = List.map (List.map (fun (from, upto) -> { from; upto })) want | _ -> false) in
  spans "spans of two parts that touch, and of one that is apart" [ [ box 0 0 4 (-2) ]; [ box 8 0 12 (-2) ]; [ box 4 0 6 (-2) ] ] [ [ (4, 6); (0, 3) ] ];
  spans "spans of a part in another" [ [ box 0 0 12 (-2) ]; [ box 2 0 4 (-2) ] ] [ [ (0, 6) ] ];
  is "no part" [] [];
  check "the window of no part" (answer [] = Outline { row = 0; col = 0; height = 0; width = 0; rows = [] });
  is "a ring without corners" [ [ [] ] ] [];
  is "one corner" [ [ ring [ (1, -1) ] ] ] [];
  is "two corners" [ [ ring [ (0, 0); (8, -8) ] ] ] [];
  is "a flat ring" [ [ ring [ (1, -1); (5, -1); (9, -1) ] ] ] [];
  (match answer [ [ box 0 0 80_000 (-2) ] ] with
   | Outline w -> check "40,000 columns" (w.width = 40_000 && w.height = 1 && w.rows = [ [ { from = 0; upto = 40_000 } ] ]) | _ -> check "40,000 columns" false);
  check "40,000 columns, with corners 40,000.5 columns apart"
    (match answer [ [ box 2 0 80_003 (-2) ] ] with Outline w -> w.col = 1 && w.width = 40_000 | _ -> false);
  let is_corner (x, y) (p : point) = Bigint.equal p.x (Bigint.of_int x) && Bigint.equal p.y (Bigint.of_int y) in
  check "one column more" (match answer [ [ ring [ (0, 0); (80_002, -1); (1, -2) ] ] ] with
    | Too_wide (p, c, q) -> is_corner (0, 0) p && c = 0 && is_corner (80_002, -1) q | _ -> false);
  (match answer [ [ box 0 0 2 (-80_000) ] ] with
   | Outline w -> check "40,000 rows" (w.width = 1 && w.height = 40_000 && List.length w.rows = 40_000) | _ -> check "40,000 rows" false);
  check "one row more" (match answer [ [ ring [ (0, 0); (2, 0); (1, -80_002) ] ] ] with
    | Too_high (_, r, q) -> r = 0 && is_corner (1, -80_002) q | _ -> false);
  let at = 1_999_999_999_990 in
  check "far away" (pixels [ [ box at (-at) (at + 2) (-at - 2) ] ] = [ (at / 2, at / 2) ]);
  let at = 2_000_000_000_000 in
  check "too far away" (match answer [ [ box at 0 (at + 2) (-2) ] ] with Too_far _ -> true | _ -> false);
  (* A comb of 2,000 teeth, and a ring of 400,000 corners. *)
  let teeth = 2_000 in
  let comb = ring ((0, 1) :: List.concat (List.init teeth (fun i -> [ (4 * i, -40); ((4 * i) + 2, -40); ((4 * i) + 2, 0); ((4 * i) + 4, 0) ])) @ [ (4 * teeth, 1) ]) in
  check "a comb" (List.length (pixels [ [ comb ] ]) = 20 * teeth);
  (* Stairs of 10,000 steps down to the south-east, with 300,000 more corners on the way back. *)
  let n = 10_000 in
  let stairs = ring (List.concat (List.init n (fun r -> [ (2 * r, -2 * r); ((2 * r) + 2, -2 * r) ]))
    @ List.init 300_000 (fun k -> (2 * n - (k * 2 * n / 300_000), -2 * n)) @ [ (0, -2 * n) ]) in
  check "stairs with many corners" (match answer [ [ stairs ] ] with
    | Outline w -> w.row = 0 && w.col = 0 && w.width = n && w.height = n
      && w.rows = List.init n (fun r -> [ { from = 0; upto = r + 1 } ])
    | _ -> false)

(* {1 Maps} *)
let () =
  let bytes = String.init 6 (fun i -> Char.chr [| 1; 2; 0; 13; 14; 9 |].(i)) in
  check "a raster of another size" (List.for_all (fun (w, h) -> Outline_map.raster w h bytes = None)
    [ (3, 3); (2, 2); (-3, -2); (0, 0); (4_294_967_296, 2_147_483_648) ] && Outline_map.raster 4_294_967_296 2_147_483_648 "" = None);
  check "a raster without rows" (Outline_map.raster 3 0 "" <> None);
  match Outline_map.raster 3 2 bytes with
  | None -> check "a raster" false
  | Some t ->
    let region = [ [ box (-2) 0 8 (-6); box 2 0 4 (-2) ] ] in
    let a = Outline_kernel.outline g region in
    match a with
    | Outline w ->
      ghost_ (right_def g region a);
      let z = Outline_map.map g region t w in
      let codes = List.map (fun (row : Zone.row) -> Iarray.to_list (Iarray.map (fun (c : Zone.code) : int -> c) (row :> Zone.code iarray)))
        (Iarray.to_list (z :> Zone.row iarray)) in
      check "classes, no data in and beyond the raster, and outside" (w.row = 0 && w.col = -1
        && codes = [ [ 14; 1; 15; 14; 14 ]; [ 14; 13; 14; 9; 14 ]; [ 14; 14; 14; 14; 14 ] ])
    | _ -> check "a map" false

(* {1 Numbers} *)
let () =
  let degree = Outline_exact.degree () in
  let some name o want = check name (match o with Some v -> Bigint.equal v want | None -> false) in
  some "3 * 2^-1" (Outline_exact.of_binary 3 (-1)) (Bigint.div (Bigint.mul 3Z degree) 2Z);
  some "15 / 10 is the same" (Outline_exact.of_decimal 15 1) (Bigint.div (Bigint.mul 3Z degree) 2Z);
  some "-3 * 2^4" (Outline_exact.of_binary (-3) 4) (Bigint.mul (-48Z) degree);
  some "2^-100" (Outline_exact.of_binary 1 (-100)) (Bigint.div degree 1267650600228229401496703205376Z);
  some "10^-20" (Outline_exact.of_decimal 1 20) (Bigint.div degree 100000000000000000000Z);
  check "2^-101 and 10^-21 are refused" (Outline_exact.of_binary 1 (-101) = None && Outline_exact.of_decimal 1 21 = None
    && Outline_exact.of_decimal 1 (-1) = None);
  exit (min 1 !wrong)
