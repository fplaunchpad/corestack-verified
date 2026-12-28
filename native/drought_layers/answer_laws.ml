(* The answers of question_spec.ml to sections 1, 2, 5 and 6 are right by plain_maps.ml. *)
open Bigint
open Geometry_spec
open Map_spec
open Question_spec
open Plain
open Plain_maps
open Read_laws

(* {1 In an outline} *)

let[@def] odd (n : t) : bool = n mod 2Z = 1Z
let (more_odd @ total) (n : {n : t | 0Z <= n}) (b : bool) : {u : unit | odd (n + (if b then 1Z else 0Z)) === differ (odd n) b} = odd_def n; odd_def (n + (if b then 1Z else 0Z))
let (both_odd @ total) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) : {u : unit | odd (n + m) === differ (odd n) (odd m)} = odd_def n; odd_def m; odd_def (n + m)
let (passes_is @ total) (p : corner) (c : corner) (x : t) (y : t) : {u : unit | passes_east p c x y === crosses { a = p; b = c } x y} =
  let e = { a = p; b = c } in passes_east_def p c x y; crosses_def e x y; left_def e x y;
  let rise = c.Area_spec.y - p.Area_spec.y in let v = left e x y in
  let _ : {u : unit | p.Area_spec.x * rise + (y - p.Area_spec.y) * (c.Area_spec.x - p.Area_spec.x) - x * rise = (c.Area_spec.x - p.Area_spec.x) * (y - p.Area_spec.y) - rise * (x - p.Area_spec.x)} = () in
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
let rec (is_in_is @ total) (o : outline) (x : t) (y : t) : {u : unit | is_in o x y === in_outline o x y} =
  is_in_def o x y; in_outline_def o x y; match o with [] -> () | p :: rest -> is_in_is rest x y; part_passing_is p x y; odd_def (part_passing p x y)

(* {1 Areas} *)

let (area_is @ total) (o : outline) : {u : unit | area_says o (hundredths (area_fraction o))} =
  let v = hundredths (area_fraction o) in
  area_says_def o v; area_fraction_def o; hundredths_def (area_fraction o); Refusal_laws.shape_box_is o; Refusal_laws.boxed_def (all_corners o) (Area_spec.shape_box o Area_spec.Nothing); Area_spec.zero_def ()
let rec (areas_are @ total) (o : outline list) (a : t list) (i : {i : t | 0Z <= i && i <= amount a && rest_at a i === areas o}) : {u : unit | areas_say o a i} =
  areas_def o; areas_say_def o a i; step a i; at_end a i; match o with [] -> () | s :: rest -> area_is s; areas_are rest a (i + 1Z)

(* {1 The pixels of a watershed} *)

let[@def transparent] is_maps (l : t list) (claim : claim) (g : grid) : bool @ ghost = ghost_ (g === grid_of l && (match claim with Each -> number_at l 1Z = 0Z | Last -> number_at l 1Z = 1Z) && 0Z < g.across && 0Z < g.down)
let (centre_is @ total) (l : t list) (g : {g : grid | g === grid_of l}) (o : outline) (p : t) : {u : unit | centre_is_in l o p === centre_in g o (p / g.across) (p mod g.across)} =
  grid_of_def l; centre_is_in_def l o p; let r = p / g.across in let c = p mod g.across in centre_in_def g o r c; is_in_is o (g.x0 + c * g.side + g.side / 2Z) (g.y0 - r * g.side - g.side / 2Z)
let rec (later_is @ total) (l : t list) (g : {g : grid | g === grid_of l}) (o : outline list) (p : t) : {u : unit | a_later_one l o p === taken g o (p / g.across) (p mod g.across)} =
  a_later_one_def l o p; taken_def g o (p / g.across) (p mod g.across); match o with [] -> () | s :: rest -> centre_is l g s p; later_is l g rest p
let[@def transparent] choice (own : bool) (claim : claim) (g : grid) (o : outline) (later : outline list) (p : t) : bool = if own then owns claim g o later (p / g.across) (p mod g.across) else touches g o (p / g.across) (p mod g.across)
let (chosen_is @ total) (l : t list) (own : bool) (claim : claim) (g : {g : grid | is_maps l claim g}) (o : outline) (later : outline list) (p : t) :
    {u : unit | is_chosen l own o later p === choice own claim g o later p} =
  is_chosen_def l own o later p; is_own_def l o later p; is_touched_def l o p; centre_is l g o p; later_is l g later p; owns_def claim g o later (p / g.across) (p mod g.across); touches_def g o (p / g.across) (p mod g.across); grid_of_def l
let[@def transparent] choices (own : bool) (claim : claim) (g : grid) (o : outline) (later : outline list) (p : t) (n : t) : t list = if own then owned claim g o later p n else touched g o p n
let rec (picks_are @ total) (l : t list) (own : bool) (claim : claim) (g : {g : grid | is_maps l claim g}) (o : outline) (later : outline list) (a : t list) (p : t) (rest : t list)
    (i : {i : t | 0Z <= i && i <= amount a && rest_at a i === append (choices own claim g o later p (g.down * g.across)) rest}) :
    {u : unit | let stop = i + length (choices own claim g o later p (g.down * g.across)) in picked l own o later a p i stop && rest_at a stop === rest && i <= stop && stop <= amount a} =
  let n = g.down * g.across in let all = choices own claim g o later p n in let stop = i + length all in
  grid_of_def l; pixels_of_def l; owned_def claim g o later p n; touched_def g o p n; append_def all rest; length_def all; picked_def l own o later a p i stop; step a i;
  if p < n then begin
    chosen_is l own claim g o later p;
    if choice own claim g o later p then begin picks_are l own claim g o later a (p + 1Z) rest (i + 1Z); amount_up (choices own claim g o later (p + 1Z) n) end else picks_are l own claim g o later a (p + 1Z) rest i
  end else ()
[@@decreases let n = g.down * g.across in if p < n then n - p else 0Z]
let rec (has_own_is @ total) (l : t list) (claim : claim) (g : {g : grid | is_maps l claim g}) (o : outline) (later : outline list) (p : t) :
    {u : unit | has_own l o later p === (match owned claim g o later p (g.down * g.across) with [] -> false | _ -> true)} =
  let n = g.down * g.across in grid_of_def l; pixels_of_def l; has_own_def l o later p; owned_def claim g o later p n; chosen_is l true claim g o later p; is_chosen_def l true o later p;
  if p < n then has_own_is l claim g o later (p + 1Z) else ()
[@@decreases let n = g.down * g.across in if p < n then n - p else 0Z]
let rec (watersheds_are @ total) (l : t list) (claim : claim) (g : {g : grid | is_maps l claim g}) (o : outline list) (a : t list) (i : {i : t | 0Z <= i && i <= amount a && rest_at a i === watersheds claim g o}) :
    {u : unit | watersheds_say l o a i} =
  watersheds_def claim g o; watersheds_say_def l o a i; at_end a i; step a i; step a (i + 1Z);
  match o with
  | [] -> ()
  | s :: later ->
    let n = g.down * g.across in let own = owned claim g s later 0Z n in let other = touched g s 0Z n in let rest = watersheds claim g later in
    listed_def own other rest; has_own_is l claim g s later 0Z; amount_up own; amount_up other; length_def other; length_def own;
    (match own with
     | _ :: _ -> picks_are l true claim g s later a 0Z rest (i + 2Z); watersheds_are l claim g later a (i + 2Z + length own)
     | [] -> (match other with [] -> () | _ :: more -> amount_up more); picks_are l false claim g s later a 0Z rest (i + 2Z); watersheds_are l claim g later a (i + 2Z + length other))

(* {1 The mask} *)

let (near_is @ total) (l : t list) (g : {g : grid | g === { side = number_at l 1Z; x0 = number_at l 2Z; y0 = number_at l 3Z; down = 0Z; across = 0Z }}) (o : outline) (r : t) (c : t) :
    {u : unit | near_enough l o r c === masked g (number_at l 4Z) o r c} =
  near_enough_def l o r c; masked_def g (number_at l 4Z) o r c; centre_in_def g o r c; is_in_is o (g.x0 + c * g.side + g.side / 2Z) (g.y0 - r * g.side - g.side / 2Z)
let rec (bits_are @ total) (l : t list) (g : {g : grid | g === { side = number_at l 1Z; x0 = number_at l 2Z; y0 = number_at l 3Z; down = 0Z; across = 0Z }}) (o : outline) (a : t list)
    (e : {e : extent | number_at a 1Z = e.row && number_at a 2Z = e.col && number_at a 3Z = e.rows && number_at a 4Z = e.cols && 0Z <= e.rows * e.cols})
    (p : {p : t | 0Z <= p && p <= e.rows * e.cols && 5Z + p <= amount a && rest_at a (5Z + p) === mask g e (number_at l 4Z) o p}) : {u : unit | mask_says l o a p} =
  mask_says_def l o a p; mask_def g e (number_at l 4Z) o p; at_end a (5Z + p); step a (5Z + p);
  if p < e.rows * e.cols then begin
    let r = e.row + p / e.cols in let c = e.col + p mod e.cols in near_is l g o r c; one_if_def (masked g (number_at l 4Z) o r c); bits_are l g o a e (p + 1Z) end else ()
[@@decreases if p < e.rows * e.cols then e.rows * e.cols - p else 0Z]
let rec (least_most @ total) (v : t) (w : {w : t | v <= w}) (r : ring) : {u : unit | west_most v r <= v && w <= east_most w r && south_most v r <= v && w <= north_most w r} =
  west_most_def v r; east_most_def w r; south_most_def v r; north_most_def w r;
  match r with [] -> () | c :: rest ->
    let x = c.Area_spec.x in let y = c.Area_spec.y in
    let on (v : t) (w : {w : t | v <= w}) : {u : unit | west_most v rest <= v && w <= east_most w rest && south_most v rest <= v && w <= north_most w rest} = least_most v w rest in
    on v w; on (if x < v then x else v) (if w < x then x else w); on (if y < v then y else v) (if w < y then y else w)
let (sides_right @ total) (l : t list) (c : corner) (r : {r : ring | 1Z <= number_at l 1Z && 0Z <= number_at l 4Z}) : {u : unit | first_row l c r <= next_row l c r && first_column l c r <= next_column l c r} =
  first_row_def l c r; next_row_def l c r; first_column_def l c r; next_column_def l c r;
  least_most c.Area_spec.x c.Area_spec.x r; least_most c.Area_spec.y c.Area_spec.y r;
  let s = number_at l 1Z in
  let up (p : t) (q : {q : t | p <= q}) : {u : unit | p / s <= (q + s - 1Z) / s} =
    let a = p / s in let b = (q + s - 1Z) / s in if b < a then (let _ : {u : unit | a * s <= p && q + s - 1Z < b * s + s} = () in Point_laws.product (a - 1Z - b) s) else () in
  up (west_most c.Area_spec.x r - number_at l 4Z - number_at l 2Z) (east_most c.Area_spec.x r + number_at l 4Z - number_at l 2Z);
  up (number_at l 3Z - north_most c.Area_spec.y r - number_at l 4Z) (number_at l 3Z - south_most c.Area_spec.y r + number_at l 4Z)
let (mask_told @ total) (l : t list) (g : grid) (reach : t) (o : {o : outline | let q = Mask (g, reach, o) in stands l q && refusal q = 0Z}) : {u : unit | mask_answer l (0Z :: answer (Mask (g, reach, o)))} =
  let q = Mask (g, reach, o) in let r = answer q in let a = 0Z :: r in
  stands_def l q; refusal_def q; answer_def q; mask_answer_def l a; side_right_def g; start a; step a 0Z; step a 1Z; step a 2Z; step a 3Z; step a 4Z; amount_def a; amount_up r; Refusal_laws.no_corner o;
  match all_corners o with
  | [] -> ()
  | c :: rest -> let e = extent g.x0 g.y0 g.side reach o in Refusal_laws.extent_is l o c rest; sides_right l c rest; Distance_laws.not_below e.rows e.cols; bits_are l g o a e 0Z
