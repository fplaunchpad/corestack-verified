(* All rows, from the south to the north: the walls in the row are kept, those that end are left out and those that begin are put in. The heights are given with
   the question, and nothing is taken from them without a look. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Border_spec
open Count_laws
open Row_check

(* {1 What a wall counts for at any point} *)
let[@def] up_to (y : item) (w : height_spot) : bool = y.above * w.n_ <= w.y_ * y.below
let[@def] one_turn (g : asked) (m : marked) (w : height_spot) : t =
  if fits g m.tag && up_to m.line.from w && not (up_to m.upto w) && west_of_side m.line.wall.along w then sign m.line.wall.north else 0Z
let[@def] rec all_turns (g : asked) (l : marked list) (w : height_spot) : t = match l with [] -> 0Z | m :: rest -> one_turn g m w + all_turns g rest w

(* {1 Lists} *)
let[@def] rec not_ended (a : item) (l : marked list) : marked list = match l with [] -> [] | m :: rest -> if before m.upto a then not_ended a rest else m :: not_ended a rest
let[@def] rec how_many (l : marked list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let rec (many_up @ total) (l : marked list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: rest -> many_up rest
(* At the height [a], or where both begin there a little above it, the wall [m] is east of [k], or at the same place. *)
let[@def] goes_first (a : item) (b : item) (m : marked) (k : marked) : bool =
  let e = m.line.wall.along in let f = k.line.wall.along in is_west f e a || (not (is_west e f a) && not (is_west e f b))
let[@def] rec put_in (a : item) (b : item) (m : marked) (l : marked list) : marked list = match l with [] -> [ m ] | k :: rest -> if goes_first a b m k then m :: l else k :: put_in a b m rest
type taken = { row : marked list; later : marked list }
let[@def] rec begun (a : item) (b : item) (row : marked list) (l : marked list) : taken =
  match l with [] -> { row; later = [] } | m :: rest -> if before m.line.from a then begun a b (put_in a b m row) rest else { row; later = l }
let[@def] rec in_time (a : item) (b : item) (l : marked list) : bool = match l with [] -> true | m :: rest -> before m.line.from a && before b m.upto && in_time a b rest
let[@def] rec by_begin (l : marked list) : bool = match l with [] -> true | m :: rest -> (match rest with [] -> true | k :: _ -> before m.line.from k.line.from) && by_begin rest
let[@def] rec right_items (l : marked list) : bool = match l with [] -> true | m :: rest -> 0Z < m.line.from.below && 0Z < m.upto.below && right_items rest
let[@def] is_empty (l : marked list) : bool = match l with [] -> true | _ :: _ -> false
let[@def] begins_from (b : item) (l : marked list) : bool = match l with [] -> true | m :: _ -> before b m.line.from

(* {1 The check} *)
let[@def] rec sweep (a : item) (heights : item list) (row : marked list) (later : marked list) : bool =
  let still = not_ended a row in
  match heights with
  | [] -> is_empty still && is_empty later
  | b :: more -> let r = begun a b still later in 0Z < b.below && in_time a b r.row && begins_from b r.later && ordered a b r.row && walk [] r.row && sweep b more r.row r.later
let[@def] without_fault (heights : item list) (l : marked list) : bool =
  match heights with [] -> is_empty l | a :: more -> 0Z < a.below && right_items l && by_begin l && begins_from a l && sweep a more [] l
(* The rings around a point at the height [a] or above it. *)
let[@def] rec rings_at (a : item) (heights : item list) (row : marked list) (later : marked list) (w : height_spot) : tag list =
  match heights with [] -> [] | b :: more -> let r = begun a b (not_ended a row) later in if up_to b w then rings_at b more r.row r.later w else around [] r.row w

(* {1 Heights} *)
let (no_lower @ total) (p : {p : item | 0Z < p.below}) (q : {q : item | 0Z < q.below && before p q}) (w : height_spot) : {u : unit | not (up_to q w) || up_to p w} =
  before_def p q; up_to_def p w; up_to_def q w; if up_to q w then (scaled p.below (q.above * w.n_) (w.y_ * q.below); scaled w.n_ (p.above * q.below) (q.above * p.below); scaled q.below (p.above * w.n_) (w.y_ * p.below);
    let _ : {u : unit | w.n_ * (p.above * q.below) = q.below * (p.above * w.n_) && w.n_ * (q.above * p.below) = p.below * (q.above * w.n_) && p.below * (w.y_ * q.below) = q.below * (w.y_ * p.below)} = () in ()) else ()

(* {1 The turns stay} *)
let rec (ended_kept @ total) (a : {a : item | 0Z < a.below}) (g : asked) (l : {l : marked list | right_items l}) (w : {w : height_spot | up_to a w}) : {u : unit | right_items (not_ended a l) && all_turns g (not_ended a l) w = all_turns g l w} =
  right_items_def l; let k = not_ended a l in not_ended_def a l; right_items_def k; all_turns_def g l w; all_turns_def g k w;
  match l with [] -> () | m :: rest -> ended_kept a g rest w; if before m.upto a then (no_lower m.upto a w; one_turn_def g m w) else ()
let rec (put_kept @ total) (a : item) (b : item) (g : asked) (m : {m : marked | 0Z < m.line.from.below && 0Z < m.upto.below}) (l : {l : marked list | right_items l}) (w : height_spot) :
    {u : unit | right_items (put_in a b m l) && all_turns g (put_in a b m l) w = one_turn g m w + all_turns g l w} =
  let r = put_in a b m l in put_in_def a b m l; right_items_def l; right_items_def r; all_turns_def g l w; all_turns_def g r w; let e : marked list = [] in right_items_def e; all_turns_def g e w;
  match l with [] -> () | k :: rest -> if goes_first a b m k then () else put_kept a b g m rest w
let rec (begun_kept @ total) (a : item) (b : item) (g : asked) (row : {l : marked list | right_items l}) (l : {l : marked list | right_items l && by_begin l}) (w : height_spot) :
    {u : unit | let r = begun a b row l in right_items r.row && right_items r.later && by_begin r.later && all_turns g r.row w + all_turns g r.later w = all_turns g row w + all_turns g l w} =
  begun_def a b row l; right_items_def l; by_begin_def l; all_turns_def g l w; match l with [] -> () | m :: rest -> if before m.line.from a then (put_kept a b g m row w; begun_kept a b g (put_in a b m row) rest w) else ()
let rec (not_yet @ total) (b : {b : item | 0Z < b.below}) (g : asked) (l : {l : marked list | right_items l && by_begin l && begins_from b l}) (w : {w : height_spot | not (up_to b w)}) : {u : unit | all_turns g l w = 0Z} =
  right_items_def l; by_begin_def l; begins_from_def b l; all_turns_def g l w;
  match l with [] -> () | m :: rest -> no_lower b m.line.from w; one_turn_def g m w; begins_from_def b rest; (match rest with [] -> () | k :: _ -> right_items_def rest; Slab_laws.reach_over b m.line.from k.line.from); not_yet b g rest w
let rec (as_in_row @ total) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below}) (g : asked) (l : {l : marked list | right_items l && in_time a b l}) (w : {w : height_spot | up_to a w && not (up_to b w)}) : {u : unit | all_turns g l w = ring_turns g l w} =
  right_items_def l; in_time_def a b l; all_turns_def g l w; ring_turns_def g l w;
  match l with [] -> () | m :: rest -> no_lower m.line.from a w; no_lower b m.upto w; one_turn_def g m w; as_in_row a b g rest w
let (row_of_point @ total) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below}) (w : {w : height_spot | up_to a w && not (up_to b w)}) : {u : unit | in_row a b w} =
  in_row_def a b w; up_to_def a w; up_to_def b w; beneath_def a w; beneath_def b w; level_def a w

(* {1 What a pass means}  The turns of each ring are those of the rings around the point, each once, and these lie one in the other. *)
let rec (sweep_told @ total) (a : {a : item | 0Z < a.below}) (heights : item list) (g : asked) (row : {l : marked list | right_items l})
    (later : {l : marked list | right_items l && by_begin l && sweep a heights row l}) (w : {w : height_spot | up_to a w}) :
    {u : unit | let s = rings_at a heights row later w in well s && all_turns g row w + all_turns g later w = goes_round g s} =
  sweep_def a heights row later; rings_at_def a heights row later w; let still = not_ended a row in ended_kept a g row w; let none : tag list = [] in well_def none; goes_round_def g none;
  match heights with
  | [] -> is_empty_def still; is_empty_def later; all_turns_def g still w; all_turns_def g later w
  | b :: more ->
    let r = begun a b still later in begun_kept a b g still later w;
    if up_to b w then sweep_told b more g r.row r.later w
    else (not_yet b g r.later w; as_in_row a b g r.row w; row_of_point a b w; row_told a b g none r.row w)
let[@def] rings_around (heights : item list) (l : marked list) (w : height_spot) : tag list = match heights with [] -> [] | a :: more -> if up_to a w then rings_at a more [] l w else []
let (pass_told @ total) (heights : item list) (g : asked) (l : {l : marked list | without_fault heights l}) (w : height_spot) : {u : unit | let s = rings_around heights l w in well s && all_turns g l w = goes_round g s} =
  without_fault_def heights l; rings_around_def heights l w; let none : tag list = [] in well_def none; goes_round_def g none; let e : marked list = [] in right_items_def e; all_turns_def g e w;
  match heights with [] -> is_empty_def l; all_turns_def g l w | a :: more -> if up_to a w then sweep_told a more g e l w else not_yet a g l w

