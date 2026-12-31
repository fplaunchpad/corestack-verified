(* The parts of an outline, and the walls that their rings have. What the check says of the walls is said here of the edges of the rings. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Sort_laws
open Border_spec
open Count_laws
open Edge_spec
open Edge_plain
open Row_check
open Sweep_check

(* A ring is a list of pieces of the border, each an edge, and [deep] is the number of rings around it. *)
type loop = { pieces : piece list; deep : t }
type loops = { outer : loop; holes : loop list }

(* {1 Pieces that are edges} *)
let[@def] right_piece (p : piece) : bool =
  match p with
  | Slanted (o, y) -> 0Z < o.wall.along.rise && 0Z < o.from.below && 0Z < y.below && not (before y o.from)
  | Level (y, e, f) -> 0Z < y.below && 0Z < e.rise && 0Z < f.rise && (is_west e f y || is_west f e y)
let[@def] rec right_pieces (l : piece list) : bool = match l with [] -> true | p :: rest -> right_piece p && right_pieces rest
let[@def] rec right_rings (l : loop list) : bool = match l with [] -> true | r :: rest -> right_pieces r.pieces && right_rings rest
let[@def] rec right_parts (l : loops list) : bool = match l with [] -> true | p :: rest -> right_pieces p.outer.pieces && right_rings p.holes && right_parts rest

(* {1 The walls, with the numbers of the rings}  The rings are numbered as they stand, and a part has the number of its outer ring. *)
let[@def] outer_tag (n : t) (r : loop) : tag = { number = n; part = n; rank = r.deep; hole = false }
let[@def] hole_tag (p : t) (n : t) (r : loop) : tag = { number = n; part = p; rank = r.deep; hole = true }
let[@def] rec walls_and (g : tag) (l : piece list) (more : marked list) : marked list =
  match l with [] -> more | p :: rest -> let m = walls_and g rest more in (match p with Slanted (o, y) -> { line = o; upto = y; tag = g } :: m | Level _ -> m)
let[@def] rec amount (l : loop list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + amount rest
let[@def] rec of_holes (p : t) (n : t) (l : loop list) (more : marked list) : marked list = match l with [] -> more | r :: rest -> walls_and (hole_tag p n r) r.pieces (of_holes p (n + 1Z) rest more)
let[@def] rec of_parts (n : t) (l : loops list) : marked list =
  match l with [] -> [] | p :: rest -> walls_and (outer_tag n p.outer) p.outer.pieces (of_holes n (n + 1Z) p.holes (of_parts (n + 1Z + amount p.holes) rest))

(* {1 What the edges of a ring do at a point} *)
let[@def] ring_at (r : loop) (w : location) : t = turns_at (arrows_of r.pieces) w
let[@def] rec holes_at (l : loop list) (w : location) : t = match l with [] -> 0Z | r :: rest -> ring_at r w + holes_at rest w
let[@def] part_turns (p : loops) (w : location) : t = ring_at p.outer w + holes_at p.holes w
let[@def] rec no_hole_at (l : loop list) (w : location) : bool = match l with [] -> true | r :: rest -> ring_at r w = 0Z && no_hole_at rest w
(* The point is in the part: the outer ring goes round it and none of its holes does. *)
let[@def] lies_in (p : loops) (w : location) : bool = ring_at p.outer w <> 0Z && no_hole_at p.holes w

let (wall_told @ total) (q : asked) (g : tag) (p : {p : piece | right_piece p}) (w : location) :
    {u : unit | (if fits q g then turn_at (arrow_of p) w else 0Z) = (match p with Slanted (o, y) -> one_turn q { line = o; upto = y; tag = g } w | Level _ -> 0Z)} =
  right_piece_def p; arrow_of_def p;
  match p with
  | Slanted (o, y) -> Arrow_laws.slanted_lies o.wall.along o.from y w o.wall.north; one_turn_def q { line = o; upto = y; tag = g } w; up_to_def o.from w; up_to_def y w; beneath_def o.from w; level_def o.from w; beneath_def y w; level_def y w
  | Level (y, e, f) -> Arrow_laws.level_lies e f y w
let rec (walls_told @ total) (q : asked) (g : tag) (l : {l : piece list | right_pieces l}) (more : marked list) (w : location) :
    {u : unit | all_turns q (walls_and g l more) w = (if fits q g then turns_at (arrows_of l) w else 0Z) + all_turns q more w} =
  right_pieces_def l; walls_and_def g l more; arrows_of_def l; turns_at_def (arrows_of l) w; all_turns_def q (walls_and g l more) w;
  match l with [] -> () | p :: rest -> wall_told q g p w; walls_told q g rest more w
let rec (amount_up @ total) (l : loop list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: rest -> amount_up rest

(* {1 One ring and one part among all} *)
let[@def] rec hole_no (l : loop list) (j : t) : loop option = match l with [] -> None | r :: rest -> if j = 0Z then Some r else hole_no rest (j - 1Z)
let[@def] rec part_no (l : loops list) (i : t) : loops option = match l with [] -> None | p :: rest -> if i = 0Z then Some p else part_no rest (i - 1Z)
let[@def] rec start_of (n : t) (l : loops list) (i : t) : t = match l with [] -> n | p :: rest -> if i = 0Z then n else start_of (n + 1Z + amount p.holes) rest (i - 1Z)
(* What has a number below [n] is not among the rings from [n] on. *)
let[@def] is_below (q : asked) (n : t) : bool = match q with Ring g -> g.number < n | Part p -> p < n
let rec (holes_past @ total) (q : asked) (p : t) (n : t) (l : {l : loop list | right_rings l}) (more : marked list) (w : location) (u : {u : unit | is_below q n && (match q with Ring _ -> true | Part k -> k <> p)}) :
    {u : unit | all_turns q (of_holes p n l more) w = all_turns q more w} =
  right_rings_def l; of_holes_def p n l more; is_below_def q n; is_below_def q (n + 1Z);
  match l with [] -> () | r :: rest -> let g = hole_tag p n r in hole_tag_def p n r; fits_def q g; (match q with Ring h -> same_tag_def h g | Part _ -> ()); walls_told q g r.pieces (of_holes p (n + 1Z) rest more) w; holes_past q p (n + 1Z) rest more w ()
let rec (parts_past @ total) (q : asked) (n : t) (l : {l : loops list | right_parts l}) (w : location) (u : {u : unit | is_below q n}) : {u : unit | all_turns q (of_parts n l) w = 0Z} =
  right_parts_def l; of_parts_def n l; let none : marked list = [] in all_turns_def q none w;
  match l with
  | [] -> ()
  | p :: rest ->
    let k = n + 1Z + amount p.holes in amount_up p.holes; let after = of_parts k rest in is_below_def q n; is_below_def q (n + 1Z); is_below_def q k;
    let g = outer_tag n p.outer in outer_tag_def n p.outer; fits_def q g; (match q with Ring h -> same_tag_def h g | Part _ -> ());
    walls_told q g p.outer.pieces (of_holes n (n + 1Z) p.holes after) w; holes_past q n (n + 1Z) p.holes after w (); parts_past q k rest w ()
(* All holes of a part together, and one of them. *)
let rec (holes_turned @ total) (p : t) (n : t) (l : {l : loop list | right_rings l}) (more : marked list) (w : location) : {u : unit | all_turns (Part p) (of_holes p n l more) w = holes_at l w + all_turns (Part p) more w} =
  right_rings_def l; of_holes_def p n l more; holes_at_def l w;
  match l with [] -> () | r :: rest -> let g = hole_tag p n r in hole_tag_def p n r; fits_def (Part p) g; ring_at_def r w; walls_told (Part p) g r.pieces (of_holes p (n + 1Z) rest more) w; holes_turned p (n + 1Z) rest more w
let rec (one_hole @ total) (p : t) (n : t) (l : {l : loop list | right_rings l}) (j : {j : t | 0Z <= j}) (r : {r : loop | hole_no l j === Some r}) (more : marked list) (w : location) :
    {u : unit | j < amount l && all_turns (Ring (hole_tag p (n + j) r)) (of_holes p n l more) w = ring_at r w + all_turns (Ring (hole_tag p (n + j) r)) more w} =
  right_rings_def l; of_holes_def p n l more; hole_no_def l j; amount_def l; let q = Ring (hole_tag p (n + j) r) in hole_tag_def p (n + j) r;
  match l with
  | [] -> ()
  | k :: rest ->
    let g = hole_tag p n k in hole_tag_def p n k; fits_def q g; same_tag_def (hole_tag p (n + j) r) g; ring_at_def r w; walls_told q g k.pieces (of_holes p (n + 1Z) rest more) w; amount_up rest;
    if j = 0Z then (is_below_def q (n + 1Z); holes_past q p (n + 1Z) rest more w ()) else one_hole p (n + 1Z) rest (j - 1Z) r more w
(* What has a number from [n] + the number of the holes on is not among them either. *)
let[@def] is_beyond (q : asked) (n : t) : bool = match q with Ring g -> n <= g.number | Part p -> n <= p
let rec (no_such_hole @ total) (q : asked) (p : t) (n : t) (l : {l : loop list | right_rings l}) (more : marked list) (w : location) (u : {u : unit | p < n && is_beyond q (n + amount l)}) :
    {u : unit | all_turns q (of_holes p n l more) w = all_turns q more w} =
  right_rings_def l; of_holes_def p n l more; is_beyond_def q (n + amount l); amount_def l; amount_up l;
  match l with [] -> () | r :: rest -> amount_up rest; let g = hole_tag p n r in hole_tag_def p n r; fits_def q g; (match q with Ring h -> same_tag_def h g | Part _ -> ()); is_beyond_def q (n + 1Z + amount rest); walls_told q g r.pieces (of_holes p (n + 1Z) rest more) w; no_such_hole q p (n + 1Z) rest more w ()
(* The same for the parts: [p] is the part number [i], and [s] the number of its outer ring. *)
let[@def transparent] all_of (q : asked) (l : loops list) (w : location) : t = all_turns q (of_parts 0Z l) w
let rec (one_of_parts @ total) (n : t) (l : {l : loops list | right_parts l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (w : location) :
    {u : unit | let s = start_of n l i in n <= s && all_turns (Ring (outer_tag s p.outer)) (of_parts n l) w = ring_at p.outer w && all_turns (Part s) (of_parts n l) w = part_turns p w} =
  right_parts_def l; of_parts_def n l; part_no_def l i; start_of_def n l i;
  match l with
  | [] -> ()
  | k :: rest ->
    let m = n + 1Z + amount k.holes in amount_up k.holes; let after = of_parts m rest in let g = outer_tag n k.outer in outer_tag_def n k.outer; right_rings_def k.holes;
    if i = 0Z then (
      let q = Ring g in outer_tag_def n p.outer; fits_def q g; same_tag_def g g; ring_at_def p.outer w; is_below_def q (n + 1Z); is_below_def q m; walls_told q g k.outer.pieces (of_holes n (n + 1Z) k.holes after) w;
      holes_past q n (n + 1Z) k.holes after w (); parts_past q m rest w ();
      let a = Part n in fits_def a g; is_below_def a m; walls_told a g k.outer.pieces (of_holes n (n + 1Z) k.holes after) w; holes_turned n (n + 1Z) k.holes after w; parts_past a m rest w (); part_turns_def p w)
    else (
      one_of_parts m rest (i - 1Z) p w; let s = start_of m rest (i - 1Z) in let q = Ring (outer_tag s p.outer) in outer_tag_def s p.outer; fits_def q g; same_tag_def (outer_tag s p.outer) g; 
      walls_told q g k.outer.pieces (of_holes n (n + 1Z) k.holes after) w; is_beyond_def q (n + 1Z + amount k.holes); no_such_hole q n (n + 1Z) k.holes after w ();
      let a = Part s in fits_def a g; walls_told a g k.outer.pieces (of_holes n (n + 1Z) k.holes after) w; is_beyond_def a (n + 1Z + amount k.holes); no_such_hole a n (n + 1Z) k.holes after w ())
let rec (hole_of_parts @ total) (n : t) (l : {l : loops list | right_parts l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (j : {j : t | 0Z <= j}) (r : {r : loop | hole_no p.holes j === Some r}) (w : location) :
    {u : unit | let s = start_of n l i in n <= s && all_turns (Ring (hole_tag s (s + 1Z + j) r)) (of_parts n l) w = ring_at r w} =
  right_parts_def l; of_parts_def n l; part_no_def l i; start_of_def n l i;
  match l with
  | [] -> ()
  | k :: rest ->
    let m = n + 1Z + amount k.holes in amount_up k.holes; let after = of_parts m rest in let g = outer_tag n k.outer in outer_tag_def n k.outer;
    if i = 0Z then (
      let q = Ring (hole_tag n (n + 1Z + j) r) in hole_tag_def n (n + 1Z + j) r; fits_def q g; same_tag_def (hole_tag n (n + 1Z + j) r) g; walls_told q g k.outer.pieces (of_holes n (n + 1Z) k.holes after) w;
      one_hole n (n + 1Z) k.holes j r after w; is_below_def q m; parts_past q m rest w ())
    else (
      hole_of_parts m rest (i - 1Z) p j r w; let s = start_of m rest (i - 1Z) in let q = Ring (hole_tag s (s + 1Z + j) r) in hole_tag_def s (s + 1Z + j) r; fits_def q g; same_tag_def (hole_tag s (s + 1Z + j) r) g;
      walls_told q g k.outer.pieces (of_holes n (n + 1Z) k.holes after) w; is_beyond_def q (n + 1Z + amount k.holes); no_such_hole q n (n + 1Z) k.holes after w ())

(* {1 The walls by the height at which they begin}  Those that begin at one height stand from the west to the east, so that the sweep puts each at the front of its row. *)
let[@def] starts_first (a : marked) (b : marked) : bool = before a.line.from b.line.from && (not (before b.line.from a.line.from) || is_west a.line.wall.along b.line.wall.along a.line.from)
let[@def] rec in_one (k : marked list) (l : marked list) : marked list =
  match k with
  | [] -> l
  | a :: k_later -> (match l with [] -> k | b :: l_later -> ghost_ (how_many_def k; how_many_def l; Sweep_check.many_up k_later; Sweep_check.many_up l_later); if starts_first a b then a :: in_one k_later (b :: l_later) else b :: in_one (a :: k_later) l_later)
[@@decreases how_many k + how_many l]
let[@def] rec in_one_by_two (l : marked list list) : marked list list = match l with [] -> [] | k :: later -> (match later with [] -> [ k ] | m :: rest -> in_one k m :: in_one_by_two rest)
let[@def] rec all_in_one (l : marked list list) : marked list = match l with [] -> [] | k :: later -> in_one k (all_in_one later)
let[@def] rec in_one_in (rounds : t) (l : marked list list) : marked list = if 0Z < rounds then in_one_in (rounds - 1Z) (in_one_by_two l) else all_in_one l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec one_by_one (l : marked list) : marked list list = match l with [] -> [] | a :: later -> [ a ] :: one_by_one later
let[@def] by_height (l : marked list) : marked list = in_one_in 32Z (one_by_one l)
let[@def] rec turns_in (q : asked) (l : marked list list) (w : height_spot) : t = match l with [] -> 0Z | k :: later -> all_turns q k w + turns_in q later w
let rec (in_one_kept @ total) (q : asked) (k : marked list) (l : marked list) (w : height_spot) : {u : unit | all_turns q (in_one k l) w = all_turns q k w + all_turns q l w} =
  in_one_def k l; all_turns_def q k w; all_turns_def q l w; all_turns_def q (in_one k l) w; how_many_def k; how_many_def l; 
  match k with [] -> () | a :: k_later -> (match l with [] -> () | b :: l_later -> Sweep_check.many_up k_later; Sweep_check.many_up l_later; if starts_first a b then in_one_kept q k_later l w else in_one_kept q k l_later w)
[@@decreases how_many k + how_many l]
let rec (by_two_kept @ total) (q : asked) (l : marked list list) (w : height_spot) : {u : unit | turns_in q (in_one_by_two l) w = turns_in q l w} =
  in_one_by_two_def l; turns_in_def q l w; turns_in_def q (in_one_by_two l) w; match l with [] -> () | k :: later -> turns_in_def q later w; (match later with [] -> () | m :: rest -> in_one_kept q k m w; by_two_kept q rest w)
let rec (all_kept @ total) (q : asked) (l : marked list list) (w : height_spot) : {u : unit | all_turns q (all_in_one l) w = turns_in q l w} =
  all_in_one_def l; turns_in_def q l w; all_turns_def q (all_in_one l) w; match l with [] -> () | k :: later -> all_kept q later w; in_one_kept q k (all_in_one later) w
let rec (rounds_kept @ total) (q : asked) (rounds : t) (l : marked list list) (w : height_spot) : {u : unit | all_turns q (in_one_in rounds l) w = turns_in q l w} =
  in_one_in_def rounds l; if 0Z < rounds then (by_two_kept q l w; rounds_kept q (rounds - 1Z) (in_one_by_two l) w) else all_kept q l w
[@@decreases if 0Z < rounds then rounds else 0Z]
let rec (one_by_one_kept @ total) (q : asked) (l : marked list) (w : height_spot) : {u : unit | turns_in q (one_by_one l) w = all_turns q l w} =
  one_by_one_def l; all_turns_def q l w; turns_in_def q (one_by_one l) w; match l with [] -> () | a :: later -> let e : marked list = [] in all_turns_def q [ a ] w; all_turns_def q e w; one_by_one_kept q later w
let (by_height_kept @ total) (q : asked) (l : marked list) (w : height_spot) : {u : unit | all_turns q (by_height l) w = all_turns q l w} = by_height_def l; one_by_one_kept q l w; rounds_kept q 32Z (one_by_one l) w

(* {1 The check, and what it says of the edges}  [heights] is a help that is not believed. *)
let[@def] rec one_deeper (d : t) (l : loop list) : bool = match l with [] -> true | r :: rest -> r.deep = d + 1Z && one_deeper d rest
let[@def] rec all_deeper (l : loops list) : bool = match l with [] -> true | p :: rest -> one_deeper p.outer.deep p.holes && all_deeper rest
let[@def] nested (heights : item list) (l : loops list) : bool = right_parts l && all_deeper l && without_fault heights (by_height (of_parts 0Z l))
let rec (deeper_told @ total) (l : {l : loops list | all_deeper l}) (i : t) (p : {p : loops | part_no l i === Some p}) : {u : unit | one_deeper p.outer.deep p.holes} = all_deeper_def l; part_no_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else deeper_told rest (i - 1Z) p
let rec (hole_deeper @ total) (d : t) (l : {l : loop list | one_deeper d l}) (j : t) (r : {r : loop | hole_no l j === Some r}) : {u : unit | r.deep = d + 1Z} = one_deeper_def d l; hole_no_def l j; match l with [] -> () | _ :: rest -> if j = 0Z then () else hole_deeper d rest (j - 1Z) r
let (from_check @ total) (heights : item list) (l : {l : loops list | nested heights l}) (q : asked) (w : location) : {u : unit | let s = rings_around heights (by_height (of_parts 0Z l)) w in well s && right_parts l && all_deeper l && all_turns q (of_parts 0Z l) w = goes_round q s} =
  nested_def heights l; pass_told heights q (by_height (of_parts 0Z l)) w; by_height_kept q (of_parts 0Z l) w

(* Condition 7. *)
let (outer_once @ total) (heights : item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (w : location) : {u : unit | ring_at p.outer w = 0Z || ring_at p.outer w = 1Z} =
  let g = outer_tag (start_of 0Z l i) p.outer in outer_tag_def (start_of 0Z l i) p.outer; from_check heights l (Ring g) w; one_of_parts 0Z l i p w; once_each g (rings_around heights (by_height (of_parts 0Z l)) w)
let (hole_once @ total) (heights : item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (j : {j : t | 0Z <= j}) (r : {r : loop | hole_no p.holes j === Some r}) (w : location) :
    {u : unit | (ring_at r w = 0Z || ring_at r w = -1Z) && (ring_at r w = 0Z || ring_at p.outer w = 1Z)} =
  let s = start_of 0Z l i in let g = hole_tag s (s + 1Z + j) r in hole_tag_def s (s + 1Z + j) r; let a = rings_around heights (by_height (of_parts 0Z l)) w in from_check heights l (Ring g) w; hole_of_parts 0Z l i p j r w; once_each g a;
  deeper_told l i p; hole_deeper p.outer.deep p.holes j r; let o = outer_tag s p.outer in outer_tag_def s p.outer; from_check heights l (Ring o) w; one_of_parts 0Z l i p w; if goes_round (Ring g) a <> 0Z then hole_in_outer g a else ()
(* Condition 8: no other hole of the part, and no other part. *)
let (one_hole_only @ total) (heights : item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) (j : {j : t | 0Z <= j}) (k : {k : t | 0Z <= k && k <> j})
    (r : {r : loop | hole_no p.holes j === Some r}) (v : {v : loop | hole_no p.holes k === Some v}) (w : location) : {u : unit | ring_at r w = 0Z || ring_at v w = 0Z} =
  let s = start_of 0Z l i in let g = hole_tag s (s + 1Z + j) r in let h = hole_tag s (s + 1Z + k) v in hole_tag_def s (s + 1Z + j) r; hole_tag_def s (s + 1Z + k) v; from_check heights l (Ring g) w; from_check heights l (Ring h) w;
  hole_of_parts 0Z l i p j r w; hole_of_parts 0Z l i p k v w; deeper_told l i p; hole_deeper p.outer.deep p.holes j r; hole_deeper p.outer.deep p.holes k v; same_tag_def g h; no_two_of_rank g h (rings_around heights (by_height (of_parts 0Z l)) w)
let rec (none_there @ total) (l : loop list) (w : location) : {u : unit | not (no_hole_at l w) || holes_at l w = 0Z} = no_hole_at_def l w; holes_at_def l w; match l with [] -> () | _ :: rest -> none_there rest w
let rec (starts_up @ total) (n : t) (l : loops list) (i : {i : t | 0Z <= i}) (p : {p : loops | part_no l i === Some p}) : {u : unit | n <= start_of n l i} =
  part_no_def l i; start_of_def n l i; match l with [] -> () | a :: rest -> amount_up a.holes; if i = 0Z then () else starts_up (n + 1Z + amount a.holes) rest (i - 1Z) p
let rec (starts_apart @ total) (n : t) (l : loops list) (i : {i : t | 0Z <= i}) (k : {k : t | i < k}) (p : {p : loops | part_no l i === Some p}) (q : {q : loops | part_no l k === Some q}) : {u : unit | n <= start_of n l i && start_of n l i < start_of n l k} =
  part_no_def l i; part_no_def l k; start_of_def n l i; start_of_def n l k;
  match l with [] -> () | a :: rest -> amount_up a.holes; let m = n + 1Z + amount a.holes in if i = 0Z then starts_up m rest (k - 1Z) q else starts_apart m rest (i - 1Z) (k - 1Z) p q
let (no_two_parts @ total) (heights : item list) (l : {l : loops list | nested heights l}) (i : {i : t | 0Z <= i}) (k : {k : t | i < k}) (p : {p : loops | part_no l i === Some p}) (v : {v : loops | part_no l k === Some v}) (w : location) :
    {u : unit | not (lies_in p w && lies_in v w)} =
  let s = start_of 0Z l i in let e = start_of 0Z l k in starts_apart 0Z l i k p v; from_check heights l (Part s) w; from_check heights l (Part e) w; one_of_parts 0Z l i p w; one_of_parts 0Z l k v w;
  outer_once heights l i p w; outer_once heights l k v w; lies_in_def p w; lies_in_def v w; none_there p.holes w; none_there v.holes w; part_turns_def p w; part_turns_def v w;
  let a = rings_around heights (by_height (of_parts 0Z l)) w in one_part s a; one_part e a
