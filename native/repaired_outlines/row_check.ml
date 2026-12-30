(* A walk through one row, from the east to the west, that keeps the rings that go round the point it has come to. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Border_spec
open Count_laws

(* A ring by its number, the number of the outer ring of its part, how many rings lie around it, and whether it is a hole. *)
type tag = { number : t; part : t; rank : t; hole : bool }
type marked = { line : opened; upto : item; tag : tag }
let[@def] same_tag (g : tag) (h : tag) : bool = g.number = h.number && g.part = h.part && g.rank = h.rank && (if g.hole then h.hole else not h.hole)
(* What is asked for: one ring, or all rings of a part. *)
type asked = Ring of tag | Part of t
let[@def] fits (q : asked) (h : tag) : bool = match q with Ring g -> same_tag g h | Part p -> h.part = p
let (tag_same @ total) (g : tag) (h : tag) : {u : unit | same_tag g h === (g === h)} = same_tag_def g h

(* {1 The rings around a point}  The innermost one first. *)
let[@def] may_enter (stack : tag list) (g : tag) : bool =
  (g.hole || g.number = g.part) && (match stack with [] -> not g.hole | top :: _ -> if g.hole then g.rank = top.rank + 1Z && not top.hole && top.part = g.part else top.rank < g.rank && top.hole)
let[@def] rec well (s : tag list) : bool = match s with [] -> true | g :: rest -> may_enter rest g && well rest
let[@def] rec is_there (g : tag) (s : tag list) : bool = match s with [] -> false | h :: rest -> same_tag g h || is_there g rest
let[@def transparent] once (g : tag) : t = if g.hole then -1Z else 1Z
let[@def] rec goes_round (q : asked) (s : tag list) : t = match s with [] -> 0Z | h :: rest -> goes_round q rest + (if fits q h then once h else 0Z)

(* {1 The check of a row}  The walls as they stand, each up to the height at which it ends. *)
let[@def] east_first (a : item) (b : item) (e : side) (f : side) : bool = 0Z < e.rise && 0Z < f.rise && not (is_west e f a) && not (is_west e f b)
let[@def] rec ordered (a : item) (b : item) (l : marked list) : bool =
  match l with [] -> true | m :: rest -> 0Z < m.line.wall.along.rise && (match rest with [] -> true | k :: _ -> east_first a b m.line.wall.along k.line.wall.along) && ordered a b rest
let[@def] rec walk (stack : tag list) (l : marked list) : bool =
  match l with
  | [] -> true
  | m :: rest ->
    let enter = may_enter stack m.tag && differ m.line.wall.north m.tag.hole && walk (m.tag :: stack) rest in
    (match stack with [] -> enter | top :: below -> if same_tag m.tag top then not (differ m.line.wall.north top.hole) && walk below rest else enter)

(* {1 What it says}  The turns of the rings asked for in this row, and the rings around the point [w]. *)
let[@def] rec ring_turns (q : asked) (l : marked list) (w : height_spot) : t =
  match l with [] -> 0Z | m :: rest -> ring_turns q rest w + (if fits q m.tag && west_of_side m.line.wall.along w then sign m.line.wall.north else 0Z)
let[@def] rec around (stack : tag list) (l : marked list) (w : height_spot) : tag list =
  match l with
  | [] -> stack
  | m :: rest ->
    if not (west_of_side m.line.wall.along w) then stack
    else (match stack with [] -> around (m.tag :: stack) rest w | top :: below -> if same_tag m.tag top then around below rest w else around (m.tag :: stack) rest w)

let[@def] in_row (a : item) (b : item) (w : height_spot) : bool = 0Z < a.below && 0Z < b.below && not (beneath b w) && (beneath a w || level a w)
(* [c] + [l] times a height is not below 0 at both ends, so it is not below 0 between them. *)
let (over_between @ total) (c : t) (l : t) (p : t) (q : {q : t | 0Z < q}) (r : t) (s : {s : t | 0Z < s}) (y : t) (n : {n : t | 0Z < n && p * n <= y * q && y * s <= r * n && 0Z <= c * q + p * l && 0Z <= c * s + r * l}) :
    {u : unit | 0Z <= c * n + y * l} =
  if 0Z <= l then (
    let _ : {u : unit | q * (c * n + y * l) = n * (c * q + p * l) + l * (y * q - p * n)} = () in product l (y * q - p * n); product n (c * q + p * l); product q (c * n + y * l))
  else (
    let _ : {u : unit | s * (c * n + y * l) = n * (c * s + r * l) + (0Z - l) * (r * n - y * s)} = () in product (0Z - l) (r * n - y * s); product n (c * s + r * l); product s (c * n + y * l))
let (stays_first @ total) (a : item) (b : item) (e : side) (f : {f : side | east_first a b e f}) (w : {w : height_spot | in_row a b w}) : {u : unit | not (west_of_side f w) || west_of_side e w} =
  east_first_def a b e f; in_row_def a b w; is_west_def e f a; is_west_def e f b; place_def e a; place_def f a; place_def e b; place_def f b; beneath_def a w; beneath_def b w; level_def a w; west_of_side_def e w; west_of_side_def f w;
  let c = e.cut * f.rise - f.cut * e.rise in let l = e.lean * f.rise - f.lean * e.rise in
  let at (q : t) (p : t) : {u : unit | c * q + p * l = (e.cut * q + p * e.lean) * f.rise - (f.cut * q + p * f.lean) * e.rise} = () in at a.below a.above; at b.below b.above; at w.n_ w.y_;
  over_between c l a.above a.below b.above b.below w.y_ w.n_;
  if west_of_side f w then (scaled e.rise (w.x_ * f.rise) (f.cut * w.n_ + w.y_ * f.lean); scaled f.rise (w.x_ * e.rise) (e.cut * w.n_ + w.y_ * e.lean); let _ : {u : unit | e.rise * (w.x_ * f.rise) = f.rise * (w.x_ * e.rise)} = () in ()) else ()
let rec (nothing_more @ total) (a : item) (b : item) (g : asked) (m : marked) (l : {l : marked list | ordered a b (m :: l)}) (w : {w : height_spot | in_row a b w && not (west_of_side m.line.wall.along w)}) : {u : unit | ring_turns g l w = 0Z} =
  ordered_def a b (m :: l); ring_turns_def g l w; match l with [] -> () | k :: rest -> stays_first a b m.line.wall.along k.line.wall.along w; nothing_more a b g k rest w

(* The turns of what is asked for are those of its rings around the point. *)
let rec (row_told @ total) (a : item) (b : item) (g : asked) (s : {s : tag list | well s}) (l : {l : marked list | ordered a b l && walk s l}) (w : {w : height_spot | in_row a b w}) :
    {u : unit | well (around s l w) && goes_round g (around s l w) = goes_round g s + ring_turns g l w} =
  ordered_def a b l; walk_def s l; ring_turns_def g l w; around_def s l w;
  match l with
  | [] -> ()
  | m :: rest ->
    if not (west_of_side m.line.wall.along w) then nothing_more a b g m rest w
    else (
      let n = m.line.wall.north in differ_def n m.tag.hole; let more = m.tag :: s in well_def more; goes_round_def g more;
      match s with
      | [] -> row_told a b g more rest w
      | top :: below -> tag_same m.tag top; differ_def n top.hole; if same_tag m.tag top then (well_def s; goes_round_def g s; row_told a b g below rest w) else row_told a b g more rest w)

(* {1 Rings that lie one in the other} *)
let[@def transparent] outer_of (g : tag) : tag = { number = g.part; part = g.part; rank = g.rank - 1Z; hole = false }
let rec (above_all @ total) (g : tag) (s : {s : tag list | well s && (match s with [] -> true | top :: _ -> top.rank < g.rank)}) : {u : unit | goes_round (Ring g) s = 0Z} =
  well_def s; goes_round_def (Ring g) s; match s with [] -> () | top :: rest -> fits_def (Ring g) top; tag_same g top; may_enter_def rest top; above_all g rest
let rec (once_each @ total) (g : tag) (s : {s : tag list | well s}) : {u : unit | goes_round (Ring g) s = 0Z || goes_round (Ring g) s = once g} =
  well_def s; goes_round_def (Ring g) s; match s with [] -> () | top :: rest -> fits_def (Ring g) top; tag_same g top; may_enter_def rest top; if same_tag g top then above_all g rest else once_each g rest
let (first_there @ total) (g : tag) (s : {s : tag list | well s && (match s with [] -> false | top :: _ -> top === g)}) : {u : unit | goes_round (Ring g) s = once g} =
  well_def s; goes_round_def (Ring g) s; match s with [] -> () | top :: rest -> fits_def (Ring g) top; tag_same g top; may_enter_def rest top; above_all g rest
let rec (hole_in_outer @ total) (g : {g : tag | g.hole}) (s : {s : tag list | well s && goes_round (Ring g) s <> 0Z}) : {u : unit | goes_round (Ring (outer_of g)) s = 1Z} =
  let o = outer_of g in well_def s; goes_round_def (Ring g) s; goes_round_def (Ring o) s;
  match s with [] -> () | top :: rest -> fits_def (Ring g) top; fits_def (Ring o) top; tag_same g top; tag_same o top; may_enter_def rest top;
    if same_tag g top then (match rest with [] -> () | k :: under -> well_def rest; may_enter_def under k; tag_same o k; first_there o rest)
    else (hole_in_outer g rest; if same_tag o top then above_all o rest else ())
(* Two rings around one point have different numbers of rings around them. *)
let rec (no_two_of_rank @ total) (g : tag) (h : {h : tag | h.rank = g.rank && not (same_tag g h)}) (s : {s : tag list | well s}) : {u : unit | goes_round (Ring g) s = 0Z || goes_round (Ring h) s = 0Z} =
  well_def s; goes_round_def (Ring g) s; goes_round_def (Ring h) s;
  match s with [] -> () | top :: rest -> fits_def (Ring g) top; fits_def (Ring h) top; tag_same g top; tag_same h top; tag_same g h; may_enter_def rest top;
    if same_tag g top then above_all h rest else if same_tag h top then above_all g rest else no_two_of_rank g h rest
let[@def] innermost (s : tag list) : t = match s with [] -> -1Z | top :: _ -> if top.hole then -1Z else top.part
let rec (one_part @ total) (p : {p : t | 0Z <= p}) (s : {s : tag list | well s}) : {u : unit | goes_round (Part p) s = (if innermost s = p then 1Z else 0Z)} =
  well_def s; goes_round_def (Part p) s; innermost_def s; match s with [] -> () | top :: rest -> fits_def (Part p) top; may_enter_def rest top; innermost_def rest; one_part p rest
