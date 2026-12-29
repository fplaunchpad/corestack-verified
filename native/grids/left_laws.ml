(* Section 2, the answer and the refusals: the second statement says what the definition says. *)
open Bigint
open Basic_spec
open Outline_spec
open Cell_spec
open Grid_spec
open Plain
open Plain_laws
open Plain_grid
open Grid_laws

(* {1 Equal fractions} *)

let (cancelled @ total) (k : {k : t | 0Z < k}) (a : t) (b : {b : t | k * a = k * b}) : {u : unit | a = b} = Point_laws.product k (a - b); let _ : {u : unit | k * (a - b) = k * a - k * b} = () in ()
let (same_rounded @ total) (a : t) (b : {b : t | 0Z < b}) (c : t) (d : {d : t | 0Z < d && a * d = c * b}) : {u : unit | rounded a b = rounded c d} =
  rounded_is a b; rounded_is c d; nearest_def a b; nearest_def c d; let q = (2Z * a + b) / (2Z * b) in let r = 2Z * a + b - q * (2Z * b) in
  let _ : {u : unit | 2Z * a + b = (2Z * b) * q + (2Z * a + b) mod (2Z * b) && 0Z <= (2Z * a + b) mod (2Z * b) && (2Z * a + b) mod (2Z * b) < 2Z * b} = () in
  let s = 2Z * c + d - q * (2Z * d) in
  let _ : {u : unit | b * s = d * r && b * (2Z * d) = d * (2Z * b)} = let _ : {u : unit | b * (2Z * c + d - q * (2Z * d)) = 2Z * (c * b) + b * d - q * (2Z * (b * d)) && d * (2Z * a + b - q * (2Z * b)) = 2Z * (a * d) + b * d - q * (2Z * (b * d))} = () in () in
  Point_laws.scaled b 0Z s; Point_laws.scaled d 0Z r; Point_laws.scaled b s (2Z * d); Point_laws.scaled d r (2Z * b);
  floor_is (2Z * c + d) (2Z * d) q

(* {1 What remains} *)

let[@def transparent] an_area (f : fraction) : bool = 0Z <= f.n && 0Z < f.d
let[@def] rec all_areas (l : kept list) : bool = match l with [] -> true | c :: rest -> an_area c.shared && all_areas rest
let (first_way @ total) (r : t) (s : t) (m : t) (n : t) (p : t) (u : t) (q : t) (v : t) (x : t) (h : {h : t | h = r * ((n * u) * v) && h = ((m * u - p * n) * v - q * (n * u)) * s}) :
    {w : unit | (u * v) * (r * (n * x)) = x * (((m * u - p * n) * v - q * (n * u)) * s)} = let _ : {w : unit | (u * v) * (r * (n * x)) = x * (r * ((n * u) * v))} = () in ()
let (second_way @ total) (s : t) (m : t) (n : t) (p : t) (u : t) (q : t) (v : t) (x : t) (y : {y : t | y * (u * v) = (p * v + q * u) * x}) :
    {w : unit | (u * v) * ((m * x - y * n) * s) = x * (((m * u - p * n) * v - q * (n * u)) * s)} =
  let _ : {w : unit | (u * v) * ((m * x - y * n) * s) = (m * x * (u * v) - n * (y * (u * v))) * s} = () in
  let k = ghost_ (m * u * v) in let l = ghost_ ((p * n) * v + q * (n * u)) in
  let _ : {w : unit | m * x * (u * v) = x * k} = () in let _ : {w : unit | n * ((p * v + q * u) * x) = x * l} = () in
  let _ : {w : unit | (m * u - p * n) * v - q * (n * u) = k - l} = () in let _ : {w : unit | (x * k - x * l) * s = x * ((k - l) * s)} = () in ()
let rec (remains_is @ total) (a : {f : fraction | 0Z < f.d}) (l : {l : kept list | all_areas l}) :
    {u : unit | let r = remains a (as_squares l) in let s = kept_sum l in 0Z < r.d && an_area s && r.n * (a.d * s.d) = (a.n * s.d - s.n * a.d) * r.d} =
  as_squares_def l; remains_def a (as_squares l); kept_sum_def l; all_areas_def l; nothing_def ();
  match l with [] -> () | c :: rest ->
    let b = c.shared in let next = { n = a.n * b.d - b.n * a.d; d = a.d * b.d } in Point_laws.product a.d b.d; remains_is next rest; Area_laws.plus_up b (kept_sum rest);
    let r = remains next (as_squares rest) in let s = kept_sum rest in let all = plus b s in
    first_way r.n r.d a.n a.d b.n b.d s.n s.d all.d (r.n * ((a.d * b.d) * s.d)); second_way r.d a.n a.d b.n b.d s.n s.d all.d all.n; Point_laws.product b.d s.d;
    cancelled (b.d * s.d) (r.n * (a.d * all.d)) ((a.n * all.d - all.n * a.d) * r.d)
let (remains_left @ total) (whole : {f : fraction | an_area f}) (l : {l : kept list | all_areas l}) : {u : unit | left_said whole (as_squares l) === left_out whole l} =
  left_said_def whole (as_squares l); left_out_def whole l; remains_is whole l; let r = remains whole (as_squares l) in let s = kept_sum l in less_def whole s; let k = less whole s in millionths_def k whole;
  if whole.n = 0Z then () else begin
    Point_laws.product whole.d s.d; Point_laws.product r.d whole.n; Point_laws.product k.d whole.n; rounded_is (1_000_000Z * (k.n * whole.d)) (k.d * whole.n);
    let a = r.n * whole.d * 1_000_000Z in let b = r.d * whole.n in let c = 1_000_000Z * (k.n * whole.d) in let d = k.d * whole.n in
    let _ : {u : unit | a * d = c * b} = let g = ghost_ (whole.d * whole.n * 1_000_000Z) in let _ : {u : unit | a * d = g * (r.n * k.d) && c * b = g * (k.n * r.d)} = () in () in
    same_rounded a b c d end

(* {1 One shape} *)

let rec (kept_up @ total) (o : outline) (f : box) (side : t) (least_ : t) (i : t) (j : t) (more : {l : kept list | all_areas l}) : {u : unit | all_areas (kept_from o f side least_ i j more)} =
  kept_from_def o f side least_ i j more; if last_j f side < j then () else begin
    let q = box_outline (grid_square f side i j) in Area_laws.shared_up o q; kept_up o f side least_ i (j + 1Z) more; all_areas_def ({ i_ = i; j_ = j; shared = shared_area o q } :: kept_from o f side least_ i (j + 1Z) more) end
[@@decreases if last_j f side < j then 0Z else last_j f side + 1Z - j]
let rec (all_kept_up @ total) (o : outline) (f : box) (side : t) (least_ : t) (i : t) : {u : unit | all_areas (all_kept o f side least_ i)} =
  all_kept_def o f side least_ i; all_areas_def []; if last_i f side < i then () else begin all_kept_up o f side least_ (i + 1Z); kept_up o f side least_ i 0Z (all_kept o f side least_ (i + 1Z)) end
[@@decreases if last_i f side < i then 0Z else last_i f side + 1Z - i]
let rec (written_is @ total) (side : {s : t | 0Z < s}) (l : {l : kept list | all_areas l}) (more : t list) : {u : unit | follow (squares_said side (as_squares l)) more === kept_written side l more && amount (as_squares l) = amount l} =
  as_squares_def l; squares_said_def side (as_squares l); kept_written_def side l more; all_areas_def l; follow_def (squares_said side (as_squares l)) more; amount_def l; amount_def (as_squares l);
  match l with [] -> () | c :: rest ->
    written_is side rest more; let a = c.shared in millionths_def a { n = side * side; d = 1Z }; Point_laws.product side side; Point_laws.product a.d (side * side); rounded_is (1_000_000Z * (a.n * 1Z)) (a.d * (side * side));
    let r = rounded (a.n * 1_000_000Z) (a.d * side * side) in let later = squares_said side (as_squares rest) in follow_def (c.i_ :: c.j_ :: r :: later) more; follow_def (c.j_ :: r :: later) more; follow_def (r :: later) more
let (shape_told @ total) (side : {s : t | 0Z < s}) (least_ : t) (o : outline) (more : t list) : {u : unit | follow (shape_said side least_ o) more === shape_answer side least_ o more} =
  shape_said_def side least_ o; shape_answer_def side least_ o more; frame_is o; maybe_said_def None; follow_def [ 0Z; 0Z ] more; follow_def [ 0Z ] more; follow_def [] more;
  match frame o with
  | None -> ()
  | Some f ->
    let l = all_kept o f side least_ 0Z in all_kept_def o f side least_ 0Z; all_kept_up o f side least_ 0Z; last_i_def f side; last_j_def f side; squares_are o f side least_ 0Z 0Z; let _ : {u : unit | 0Z * squares_in side (north_of_ f) + 0Z = 0Z} = () in
    let q = box_outline f in box_outline_def f; rectangle_def f.west f.south f.east f.north; let whole = shared_area o q in Area_laws.shared_up o q; remains_left whole l; let k = as_squares l in amount_is l; let v = left_out whole l in
    written_is side l (maybe_written v more); maybe_is v more; let a = squares_said side k in follow_join a (maybe_said v) more; follow_def (amount k :: follow a (maybe_said v)) more
let rec (shapes_told @ total) (side : {s : t | 0Z < s}) (least_ : t) (l : outline list) : {u : unit | all_said side least_ l === shapes_answer side least_ l} =
  all_said_def side least_ l; shapes_answer_def side least_ l; match l with [] -> () | o :: rest -> shapes_told side least_ rest; shape_told side least_ o (shapes_answer side least_ rest)
let (grid_told @ total) (apart : bool) (filled : bool) (side : {s : t | 0Z < s}) (least_ : t) (o : outline) : {u : unit | grid_said apart filled side least_ o === cells_answer apart filled side least_ o} =
  grid_said_def apart filled side least_ o; cells_answer_def apart filled side least_ o; shapes_are apart filled o; let l = shapes_of apart filled o in amount_is l; shapes_told side least_ l

(* {1 Refusals} *)

let rec (things_are @ total) (p : part) : {u : unit | things_in_part p = rings_long p} = things_in_part_def p; rings_long_def p; match p with [] -> () | r :: rest -> things_are rest; amount_is r
let rec (all_things @ total) (o : outline) : {u : unit | things_in o = 1Z + parts_long o} = things_in_def o; parts_long_def o; match o with [] -> () | p :: rest -> all_things rest; things_are p
let rec (out_both @ total) (low : t) (high : t) (a : t list) (b : t list) : {u : unit | some_out low high (follow a b) === (some_out low high a || some_out low high b)} =
  follow_def a b; some_out_def low high a; some_out_def low high (follow a b); match a with [] -> () | _ :: rest -> out_both low high rest b
let[@def transparent] x_out (l : t list) : bool = some_out (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z l
let[@def transparent] y_out (l : t list) : bool = some_out (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z l
let rec (ring_out @ total) (r : ring) : {u : unit | not (ring_right r) === (x_out (loop_numbers Eastward r) || y_out (loop_numbers Northward r))} =
  ring_right_def r; let a = loop_numbers Eastward r in let b = loop_numbers Northward r in loop_numbers_def Eastward r; loop_numbers_def Northward r; some_out_def (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z a; some_out_def (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z b;
  match r with [] -> () | c :: rest -> ring_out rest; corner_right_def c; measured_def Eastward c; measured_def Northward c; out_is (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z; out_is (-60_000_000_000_000_000Z) c.y 60_000_000_000_000_000Z
let rec (part_out @ total) (p : part) : {u : unit | not (part_right p) === (x_out (part_numbers Eastward p) || y_out (part_numbers Northward p))} =
  part_right_def p; part_numbers_def Eastward p; part_numbers_def Northward p; some_out_def (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z []; some_out_def (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z [];
  match p with [] -> () | r :: rest -> part_out rest; ring_out r; out_both (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z (loop_numbers Eastward r) (part_numbers Eastward rest); out_both (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z (loop_numbers Northward r) (part_numbers Northward rest)
let rec (region_out @ total) (o : outline) : {u : unit | not (outline_right o) === (x_out (region_numbers Eastward o) || y_out (region_numbers Northward o))} =
  outline_right_def o; region_numbers_def Eastward o; region_numbers_def Northward o; some_out_def (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z []; some_out_def (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z [];
  match o with [] -> () | p :: rest -> region_out rest; part_out p; out_both (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z (part_numbers Eastward p) (region_numbers Eastward rest); out_both (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z (part_numbers Northward p) (region_numbers Northward rest)
let rec (squares_count @ total) (side : t) (l : outline list) : {u : unit | squares_of_all side l = cells_of_all side l} =
  squares_of_all_def side l; cells_of_all_def side l;
  match l with [] -> () | o :: rest -> squares_count side rest; squares_of_def side o; cell_count_def side o; frame_is o; (match frame o with None -> () | Some f -> last_i_def f side; last_j_def f side; squares_in_def side (east_of f); squares_in_def side (north_of_ f))
let (grid_refused @ total) (g : Question_spec.grid) : {u : unit | first_reason (grid_reasons g.by_parts g.fill g.side g.least_part g.land_) === Question_spec.cells_refusal g} =
  let o = g.land_ in let side = g.side in let least_ = g.least_part in grid_reasons_def g.by_parts g.fill side least_ o; Question_spec.cells_refusal_def g; reasons_end ();
  let r5 = { given_out = [ 24Z ]; holds_ = 10_000_000Z < squares_of_all side (shapes_said g.by_parts g.fill o) } in let r4 = { given_out = [ 23Z ]; holds_ = x_out (region_numbers Eastward o) || y_out (region_numbers Northward o) } in
  let r3 = { given_out = [ 22Z ]; holds_ = out 1Z least_ 1_000Z } in let r2 = { given_out = [ 21Z ]; holds_ = out 1Z side 1_000_000_000_000_000Z } in
  first_reason_def [ r5 ]; first_reason_def [ r4; r5 ]; first_reason_def [ r3; r4; r5 ]; first_reason_def [ r2; r3; r4; r5 ]; first_reason_def (grid_reasons g.by_parts g.fill side least_ o);
  all_things o; out_is 1Z side 1_000_000_000_000_000Z; out_is 1Z least_ 1_000Z; region_out o; shapes_are g.by_parts g.fill o; squares_count side (shapes_of g.by_parts g.fill o)
