(* Section 2: the second statement says what the definition says. *)
open Bigint
open Basic_spec
open Outline_spec
open Cell_spec
open Grid_spec
open Plain
open Plain_laws
open Plain_grid

(* {1 Shapes} *)

let rec (outer_is @ total) (o : outline) : {u : unit | outer_loops o === first_rings o} =
  outer_loops_def o; first_rings_def o; match o with [] -> () | p :: rest -> outer_is rest; first_ring_def p; first_loops_def 1Z p; (match p with [] -> () | _ :: more -> first_loops_def 0Z more)
let rec (alone_is @ total) (o : outline) : {u : unit | alone o === each_part o} = alone_def o; each_part_def o; match o with [] -> () | _ :: rest -> alone_is rest
let (shapes_are @ total) (apart : bool) (filled : bool) (o : outline) : {u : unit | shapes_said apart filled o === shapes_of apart filled o} =
  shapes_said_def apart filled o; shapes_of_def apart filled o; outer_is o; alone_is (if filled then first_rings o else o)

(* {1 The frame} *)

let rec (smallest_is @ total) (v : t) (l : t list) (w : t) : {u : unit | smallest (least v w) l = least v (smallest w l) && largest (most v w) l = most v (largest w l) && smallest w l <= w && w <= largest w l} =
  smallest_def (least v w) l; smallest_def w l; largest_def (most v w) l; largest_def w l; least_def v w; most_def v w; least_def v (smallest w l); most_def v (largest w l);
  match l with [] -> () | c :: rest ->
    let a = if w <= c then w else c in let b = if c <= w then w else c in smallest_is v rest a; smallest_is v rest b; least_def v a; most_def v b; least_def v (smallest a rest); most_def v (largest b rest)
let (smallest_next @ total) (v : t) (w : t) (l : t list) : {u : unit | smallest v (w :: l) = least v (smallest w l) && largest v (w :: l) = most v (largest w l)} =
  smallest_def v (w :: l); largest_def v (w :: l); smallest_is v l w; least_def v w; most_def v w
(* [f] is the frame of corners with these x and y. *)
let[@def] framed (f : box option) (xs : t list) (ys : t list) : bool =
  match f, xs, ys with
  | None, [], [] -> true
  | Some f, v :: r, w :: s -> f.west = smallest v r && f.east = largest v r && f.south = smallest w s && f.north = largest w s
  | _ -> false
let (with_one @ total) (c : corner) (f : box option) (xs : t list) (ys : {l : t list | framed f xs l}) : {u : unit | framed (with_corner c f) (c.x :: xs) (c.y :: ys)} =
  framed_def f xs ys; with_corner_def c f; framed_def (with_corner c f) (c.x :: xs) (c.y :: ys); smallest_def c.x []; largest_def c.x []; smallest_def c.y []; largest_def c.y [];
  match xs, ys with v :: r, w :: s -> smallest_next c.x v r; smallest_next c.y w s | _ -> ()
let rec (ring_framed @ total) (r : ring) (f : box option) (xs : t list) (ys : {l : t list | framed f xs l}) : {u : unit | framed (ring_frame r f) (follow (loop_numbers Eastward r) xs) (follow (loop_numbers Northward r) ys)} =
  ring_frame_def r f; loop_numbers_def Eastward r; loop_numbers_def Northward r; follow_def (loop_numbers Eastward r) xs; follow_def (loop_numbers Northward r) ys;
  match r with [] -> () | c :: rest -> ring_framed rest f xs ys; measured_def Eastward c; measured_def Northward c; with_one c (ring_frame rest f) (follow (loop_numbers Eastward rest) xs) (follow (loop_numbers Northward rest) ys)
let rec (part_framed @ total) (p : part) (f : box option) (xs : t list) (ys : {l : t list | framed f xs l}) : {u : unit | framed (part_frame p f) (follow (part_numbers Eastward p) xs) (follow (part_numbers Northward p) ys)} =
  part_frame_def p f; part_numbers_def Eastward p; part_numbers_def Northward p; follow_def [] xs; follow_def [] ys;
  match p with [] -> () | r :: rest ->
    part_framed rest f xs ys; let a = part_numbers Eastward rest in let b = part_numbers Northward rest in ring_framed r (part_frame rest f) (follow a xs) (follow b ys);
    follow_join (loop_numbers Eastward r) a xs; follow_join (loop_numbers Northward r) b ys
let rec (all_framed @ total) (o : outline) : {u : unit | framed (frame o) (region_numbers Eastward o) (region_numbers Northward o)} =
  frame_def o; region_numbers_def Eastward o; region_numbers_def Northward o; framed_def None [] [];
  match o with [] -> () | p :: rest -> all_framed rest; part_framed p (frame rest) (region_numbers Eastward rest) (region_numbers Northward rest)
let (frame_is @ total) (o : outline) :
    {u : unit | match frame o with
      | None -> extent_of Eastward o === None && extent_of Northward o === None
      | Some f -> f.west <= f.east && f.south <= f.north && extent_of Eastward o === Some { from_ = f.west; upto_ = f.east } && extent_of Northward o === Some { from_ = f.south; upto_ = f.north }} =
  all_framed o; extent_of_def Eastward o; extent_of_def Northward o; let xs = region_numbers Eastward o in let ys = region_numbers Northward o in framed_def (frame o) xs ys;
  match xs, ys with v :: r, w :: s -> smallest_is v r v; smallest_is w s w | _ -> ()

(* {1 Squares} *)

let[@def] rec as_squares (l : kept list) : square_kept list = match l with [] -> [] | c :: rest -> { column = c.i_; row_ = c.j_; has_ = c.shared } :: as_squares rest
let[@def transparent] east_of (f : box) : extent = { from_ = f.west; upto_ = f.east }
let[@def transparent] north_of_ (f : box) : extent = { from_ = f.south; upto_ = f.north }
let (square_is @ total) (f : box) (side : t) (i : t) (j : t) : {u : unit | square_said side (east_of f) (north_of_ f) i j === box_outline (grid_square f side i j)} =
  square_said_def side (east_of f) (north_of_ f) i j; grid_square_def f side i j; box_outline_def (grid_square f side i j); let w = f.west + side * i in let s = f.south + side * j in rectangle_def w s (w + side) (s + side)
let (enough_is @ total) (side : t) (least_ : t) (a : fraction) : {u : unit | enough side least_ a === is_enough side least_ a} = enough_def side least_ a; is_enough_def side least_ a
let (number_of @ total) (i : t) (rows : {r : t | 0Z < r}) (j : {j : t | 0Z <= j && j < rows}) : {u : unit | let k = i * rows + j in k / rows = i && k mod rows = j} =
  let k = i * rows + j in floor_is k rows i; let _ : {u : unit | k = rows * (k / rows) + k mod rows} = () in ()
let (more_columns @ total) (i : t) (n : t) (rows : {r : t | 0Z < r}) (j : {j : t | 0Z <= j && j < rows}) : {u : unit | (n * rows <= i * rows + j) === (n <= i)} =
  if n <= i then Point_laws.product (i - n) rows else begin Point_laws.product (n - i - 1Z) rows; let _ : {u : unit | (n - i - 1Z) * rows = n * rows - i * rows - rows} = () in () end;
  let _ : {u : unit | (i - n) * rows = i * rows - n * rows} = () in ()
let rec (squares_are @ total) (o : outline) (f : box) (side : {s : t | 0Z < s}) (least_ : t) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j && j <= last_j f side}) :
    {u : unit | let rows = squares_in side (north_of_ f) in squares_from o side least_ (east_of f) (north_of_ f) (i * rows + j) === as_squares (if last_i f side < i then [] else kept_from o f side least_ i j (all_kept o f side least_ (i + 1Z)))} =
  let e = east_of f in let n = north_of_ f in let rows = squares_in side n in let k = i * rows + j in
  squares_in_def side n; squares_in_def side e; last_i_def f side; last_j_def f side; squares_from_def o side least_ e n k; more_columns i (squares_in side e) rows j; as_squares_def [];
  if last_i f side < i then ()
  else begin
    number_of i rows j; square_is f side i j; let more = all_kept o f side least_ (i + 1Z) in kept_from_def o f side least_ i j more; let shared = shared_area o (box_outline (grid_square f side i j)) in enough_is side least_ shared;
    let next = kept_from o f side least_ i (j + 1Z) more in as_squares_def ({ i_ = i; j_ = j; shared } :: next);
    (if j < last_j f side then squares_are o f side least_ i (j + 1Z)
     else begin squares_are o f side least_ (i + 1Z) 0Z; kept_from_def o f side least_ i (j + 1Z) more; all_kept_def o f side least_ (i + 1Z); let _ : {u : unit | (i + 1Z) * rows + 0Z = k + 1Z} = () in () end)
  end
[@@decreases (if last_i f side < i then 0Z else last_i f side + 1Z - i), (last_j f side - j)]
