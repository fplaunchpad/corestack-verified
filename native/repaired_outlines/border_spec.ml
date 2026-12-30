(* The border between the points of a shape and the rest: section 6 of rule_3.md. Definition. The outline is cut at heights between which none of its sides
   begins, ends or crosses another. Between two of them the sides are gone through from the east to the west, and where the shape begins or ends there is a
   wall. Level pieces lie at the heights. Walls of neighbouring rows are one piece where they are in one line and nothing else is at their common corner.
   border_laws.ml proves what the pieces are together. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec

(* {1 Walls}  A wall lies on the line of a side. [north] says that the points of the shape are to the west of it: the piece then goes north, and has them on
   its left. Else it goes south. *)

type wall = { along : side; north : bool }
(* What was passed is [held], and [inside] says whether the points just west of it are in the shape. Sides at one place are passed together. *)
let[@def] rec walls_of (fill : fill) (held : passed) (inside : bool) (l : item list) : wall list =
  match l with
  | [] -> []
  | e :: rest ->
    let past = pass held e.of_ in
    if (match rest with [] -> false | f :: _ -> before f e) then walls_of fill past inside rest
    else
      let next = is_in fill past in
      let more = walls_of fill past next rest in if differ next inside then { along = e.of_; north = next } :: more else more

(* The walls from the height [base] to the height [upto]. *)
type row = { base : item; upto : item; walls : wall list }
let[@def] row_of (fill : fill) (l : side list) (a : item) (b : item) : row =
  { base = a; upto = b; walls = walls_of fill (start ()) false (sorted (at_height (mid_above a b) (mid_below a b) l)) }
let[@def] rec rows_at (fill : fill) (l : side list) (a : item) (heights : item list) (more : row list) : row list =
  match heights with [] -> more | b :: later -> let next = rows_at fill l b later more in if before b a then next else row_of fill l a b :: next
let[@def] strip_rows (fill : fill) (l : side list) (bottom : t) (top : t) (more : row list) : row list =
  let here = passing bottom top l in
  rows_at fill here (height bottom 1Z) (sorted (side_ends bottom top here (crossings bottom top here [ height top 1Z ]))) more
let[@def] rec all_rows (fill : fill) (l : side list) (u : t) (bottom : t) (top : t) : row list =
  if 0Z < u && bottom < top then strip_rows fill l bottom (bottom + u) (all_rows fill l u (bottom + u) top) else []
[@@decreases if bottom < top then top - bottom else 0Z]

(* {1 Pieces} *)

(* A wall whose upper end is not known: it begins at the height [from]. *)
type opened = { wall : wall; from : item }
(* A wall up to a height; and a level piece at a height, from the line of the first side to the line of the second. *)
type piece = Slanted of opened * item | Level of item * side * side

(* At the height [y] the line of [e] is strictly west of the line of [f]. *)
let[@def] place (e : side) (y : item) : t = e.cut * y.below + y.above * e.lean
let[@def] is_west (e : side) (f : side) (y : item) : bool = place e y * f.rise < place f y * e.rise
let[@def] one_line (e : side) (f : side) : bool = e.cut * f.rise = f.cut * e.rise && e.lean * f.rise = f.lean * e.rise

(* {1 One height}  The walls [below] end at the height [y] and the walls [above] begin there, both from the east to the west. [last] is the side that was met
   last. West of it, the points just above [y] are in the shape when [up] says so, and those just below when [down] does. *)

let[@def] past (e : side) (last : side option) (y : item) : bool = match last with None -> true | Some f -> is_west e f y
(* The level piece between [last] and [e]: when the shape is above it, it goes east, and when it is below, west. *)
let[@def] across (y : item) (up : bool) (down : bool) (last : side option) (e : side) (more : piece list) : piece list =
  match last with None -> more | Some f -> if differ up down && is_west e f y then (if up then Level (y, e, f) :: more else Level (y, f, e) :: more) else more

let[@def] next_below (e : side) (l : opened list) (y : item) : bool = match l with [] -> true | o :: _ -> is_west o.wall.along e y
let[@def] next_above (e : side) (l : wall list) (y : item) : bool = match l with [] -> true | w :: _ -> is_west w.along e y
(* The first of both are one piece: they are in one line, and nothing else is at this corner. *)
let[@def] goes_on (y : item) (up : bool) (down : bool) (last : side option) (o : opened) (below : opened list) (w : wall) (above : wall list) : bool =
  not (differ up down) && one_line o.wall.along w.along && past w.along last y && next_below w.along below y && next_above w.along above y

type met = { pieces : piece list; opens : opened list }
let[@def] rec amount_below (l : opened list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + amount_below rest
let[@def] rec amount_above (l : wall list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + amount_above rest
let rec (below_up @ total) (l : opened list) : {u : unit | 0Z <= amount_below l} = amount_below_def l; match l with [] -> () | _ :: rest -> below_up rest
let rec (above_up @ total) (l : wall list) : {u : unit | 0Z <= amount_above l} = amount_above_def l; match l with [] -> () | _ :: rest -> above_up rest

let[@def] rec meet_at (y : item) (up : bool) (down : bool) (last : side option) (below : opened list) (above : wall list) : met =
  ghost_ (amount_below_def below; amount_above_def above; below_up below; above_up above);
  match below with
  | [] ->
    (match above with
     | [] -> { pieces = []; opens = [] }
     | w :: above_later ->
       ghost_ (above_up above_later);
       let r = meet_at y w.north down (Some w.along) below above_later in
       { pieces = across y up down last w.along r.pieces; opens = { wall = w; from = y } :: r.opens })
  | o :: below_later ->
    ghost_ (below_up below_later);
    (match above with
     | [] ->
       let r = meet_at y up o.wall.north (Some o.wall.along) below_later above in
       { pieces = across y up down last o.wall.along (Slanted (o, y) :: r.pieces); opens = r.opens }
     | w :: above_later ->
       ghost_ (above_up above_later);
       if goes_on y up down last o below_later w above_later then
         let r = meet_at y w.north o.wall.north (Some w.along) below_later above_later in { pieces = r.pieces; opens = { wall = w; from = o.from } :: r.opens }
       else if is_west o.wall.along w.along y then
         let r = meet_at y w.north down (Some w.along) below above_later in
         { pieces = across y up down last w.along r.pieces; opens = { wall = w; from = y } :: r.opens }
       else
         let r = meet_at y up o.wall.north (Some o.wall.along) below_later above in
         { pieces = across y up down last o.wall.along (Slanted (o, y) :: r.pieces); opens = r.opens })
[@@decreases amount_below below + amount_above above]

(* {1 All heights}  [y] is the height at which the rows begin, or end when there is none. *)

let[@def] rec pieces_and (l : piece list) (more : piece list) : piece list = match l with [] -> more | p :: rest -> p :: pieces_and rest more
let[@def] rec pieces_from (y : item) (below : opened list) (rows : row list) : piece list =
  match rows with
  | [] -> (meet_at y false false None below []).pieces
  | r :: later -> let m = meet_at r.base false false None below r.walls in pieces_and m.pieces (pieces_from r.upto m.opens later)
let[@def] border (fill : fill) (o : outline) : piece list =
  let l = outline_sides 0Z 1Z o [] in
  match l with
  | [] -> []
  | e :: rest ->
    let bottom = lowest e.low rest in let top = highest e.high rest in
    pieces_from (height bottom 1Z) [] (all_rows fill l (strip_height (passing bottom top l) bottom top) bottom top)
