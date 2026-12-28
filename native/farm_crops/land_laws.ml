(* The answers of question_spec.ml to section 2 are right by plain_answers.ml. *)
open Bigint
open Land_spec
open Plain
open Plain_answers
open Read_laws

(* {1 On an edge} *)

let (between @ total) (a : t) (b : t) (v : t) : {u : unit | ((v - a) * (v - b) <= 0Z) === (least a b <= v && v <= most a b)} =
  least_def a b; most_def a b;
  if a < v && b < v then Point_laws.product (v - a - 1Z) (v - b - 1Z)
  else if v < a && v < b then begin Point_laws.product (a - v - 1Z) (b - v - 1Z); let _ : {u : unit | (v - a) * (v - b) = (a - v) * (b - v)} = () in () end
  else if a <= v && v <= b then begin Point_laws.product (v - a) (b - v); let _ : {u : unit | (v - a) * (v - b) = 0Z - (v - a) * (b - v)} = () in () end
  else begin Point_laws.product (a - v) (v - b); let _ : {u : unit | (v - a) * (v - b) = 0Z - (a - v) * (v - b)} = () in () end
let (side_is @ total) (p : corner) (c : corner) (x : t) (y : t) : {u : unit | on_side p c x y === on_edge { a = p; b = c } x y} =
  let e = { a = p; b = c } in on_side_def p c x y; on_edge_def e x y; left_def e x y; between p.x c.x x; between p.y c.y y;
  let _ : {u : unit | (y - p.y) * (c.x - p.x) = (c.x - p.x) * (y - p.y) && (x - p.x) * (c.y - p.y) = (c.y - p.y) * (x - p.x)} = () in ()
let rec (ring_on @ total) (first : corner) (p : corner) (r : ring) (x : t) (y : t) : {u : unit | on_one (path first p r) x y === (on_ring p r x y || on_side (last_corner p r) first x y)} =
  let l = path first p r in path_def first p r; on_one_def l x y; on_one_def [] x y; on_ring_def p r x y; last_corner_def p r;
  match r with [] -> side_is p first x y | c :: rest -> ring_on first c rest x y; side_is p c x y
let rec (part_on @ total) (p : part) (x : t) (y : t) : {u : unit | part_side p x y === on_part p x y} =
  part_side_def p x y; on_part_def p x y;
  match p with [] -> () | r :: rest ->
    part_on rest x y; ring_edges_def r; on_one_def [] x y; (match r with [] -> () | c :: later -> on_ring_def (last_corner c later) r x y; ring_on c c later x y)

(* {1 In a part} *)

(* {1 In an outline} *)

let[@def] odd (n : t) : bool = n mod 2Z = 1Z
let (more_odd @ total) (n : {n : t | 0Z <= n}) (b : bool) : {u : unit | odd (n + (if b then 1Z else 0Z)) === differ (odd n) b} = odd_def n; odd_def (n + (if b then 1Z else 0Z))
let (both_odd @ total) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) : {u : unit | odd (n + m) === differ (odd n) (odd m)} = odd_def n; odd_def m; odd_def (n + m)
let (passes_is @ total) (p : corner) (c : corner) (x : t) (y : t) : {u : unit | passes_east p c x y === crosses { a = p; b = c } x y} =
  let e = { a = p; b = c } in passes_east_def p c x y; crosses_def e x y; left_def e x y;
  let rise = c.y - p.y in let v = left e x y in
  let _ : {u : unit | p.x * rise + (y - p.y) * (c.x - p.x) - x * rise = (c.x - p.x) * (y - p.y) - rise * (x - p.x)} = () in
  if 0Z < rise then (if 0Z < v then Parity_laws.not_0 v rise else Point_laws.product (0Z - v) rise) else if rise < 0Z then (if v < 0Z then Parity_laws.not_0 (0Z - v) (0Z - rise) else Point_laws.product v (0Z - rise)) else ()
let rec (passing_0 @ total) (p : corner) (r : ring) (x : t) (y : t) : {u : unit | 0Z <= passing p r x y} = passing_def p r x y; match r with [] -> () | c :: rest -> passing_0 c rest x y
let rec (passing_is @ total) (first : corner) (p : corner) (r : ring) (x : t) (y : t) : {u : unit | odd_crossed (path first p r) x y === differ (odd (passing p r x y)) (passes_east (last_corner p r) first x y)} =
  let l = path first p r in path_def first p r; odd_crossed_def l x y; odd_crossed_def [] x y; passing_def p r x y; last_corner_def p r; odd_def 0Z;
  match r with
  | [] -> passes_is p first x y
  | c :: rest -> passing_is first c rest x y; passes_is p c x y; passing_0 c rest x y; more_odd (passing c rest x y) (passes_east p c x y)
let rec (part_passing_is @ total) (p : part) (x : t) (y : t) : {u : unit | 0Z <= part_passing p x y && odd (part_passing p x y) === in_part p x y} =
  part_passing_def p x y; in_part_def p x y; odd_def 0Z;
  match p with
  | [] -> ()
  | r :: rest ->
    part_passing_is rest x y; ring_edges_def r; odd_crossed_def [] x y;
    (match r with
     | [] -> ()
     | c :: later ->
       let last = last_corner c later in let n = passing last r x y in passing_def last r x y; passing_is c c later x y; passing_0 c later x y; passing_0 last r x y;
       more_odd (passing c later x y) (passes_east last c x y); both_odd (part_passing rest x y) n)
let rec (shed_is @ total) (o : shed) (x : t) (y : t) : {u : unit | shed_point o x y === (on_shed o x y || in_shed o x y)} =
  shed_point_def o x y; on_shed_def o x y; in_shed_def o x y; match o with [] -> () | p :: rest -> shed_is rest x y; part_on p x y; part_passing_is p x y; odd_def (part_passing p x y)
let rec (land_is @ total) (l : shed list) (x : t) (y : t) : {u : unit | land_point l x y === on_land l x y} =
  land_point_def l x y; on_land_def l x y; match l with [] -> () | o :: rest -> land_is rest x y; shed_is o x y

(* {1 The answer} *)

let (kind_right @ total) (l : t list) (c : corner) : {u : unit | kind_is l c (Gap_spec.kind_of (number_at l 1Z) (land_of l) c)} =
  let o = land_of l in kind_is_def l c (Gap_spec.kind_of (number_at l 1Z) o c); Gap_spec.kind_of_def (number_at l 1Z) o c; land_is o c.x c.y
let rec (kinds_right @ total) (l : t list) (a : t list) (i : {i : t | 1Z <= i && i <= points_count l + 1Z && i <= amount a
      && rest_at a i === Question_spec.kinds (number_at l 1Z) (land_of l) (corners_from l (points_place l + 2Z * i - 1Z) (points_count l - i + 1Z))}) :
    {u : unit | kinds_are l a i && amount a = 1Z + points_count l} =
  let p = corners_from l (points_place l + 2Z * i - 1Z) (points_count l - i + 1Z) in
  corners_from_def l (points_place l + 2Z * i - 1Z) (points_count l - i + 1Z); corner_at_def l (points_place l + 2Z * i - 1Z); point_at_def l i;
  Question_spec.kinds_def (number_at l 1Z) (land_of l) p; kinds_are_def l a i; step a i; at_end a i;
  if i <= points_count l then begin kind_right l (point_at l i); kinds_right l a (i + 1Z) end else ()
[@@decreases let n = points_count l in if i <= n then n + 1Z - i else 0Z]
