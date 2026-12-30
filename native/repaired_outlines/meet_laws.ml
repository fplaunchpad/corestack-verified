(* What the walls that meet at one height leave there, for each point: below the height, at it, and above it. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Sort_laws
open Border_spec
open Count_laws
open Spot_laws

(* {1 Walls in order}  At the height [y] no wall is east of the one before it. The walls begin and end the shape in turn, and west of the last the shape is
   not there. [now] says whether it is there west of [last]. *)

let[@def] not_east_at (y : item) (last : side option) (e : side) : bool = match last with None -> true | Some f -> 0Z < f.rise && not (is_west f e y)
let[@def] rec fine (y : item) (now : bool) (last : side option) (l : wall list) : bool =
  match l with [] -> not now | v :: rest -> 0Z < v.along.rise && differ v.north now && not_east_at y last v.along && fine y v.north (Some v.along) rest
let[@def] rec walls_in (l : opened list) : wall list = match l with [] -> [] | o :: rest -> o.wall :: walls_in rest
(* All began at the height [y] or below it. *)
let[@def] rec began (y : item) (l : opened list) : bool = match l with [] -> true | o :: rest -> 0Z < o.from.below && before o.from y && began y rest

(* How many walls go through the point, and how many of them in one direction; and the turns of those to the east of it. *)
let[@def] rec through (w : height_spot) (l : wall list) : t = match l with [] -> 0Z | v :: rest -> through w rest + one_if (on_line_of v.along w)
let[@def] rec through_so (w : height_spot) (dx : t) (dy : t) (l : wall list) : t = match l with [] -> 0Z | v :: rest -> through_so w dx dy rest + one_if (on_line_of v.along w && along_way v.along dx dy)
let[@def] rec wall_turns (w : height_spot) (l : wall list) : t = match l with [] -> 0Z | v :: rest -> wall_turns w rest + (if west_of_side v.along w then sign v.north else 0Z)

let rec (through_least @ total) (w : height_spot) (dx : t) (dy : t) (l : wall list) : {u : unit | 0Z <= through_so w dx dy l && through_so w dx dy l <= through w l && (dy <> 0Z || through_so w dx dy l = 0Z)} =
  through_def w l; through_so_def w dx dy l; match l with [] -> () | v :: rest -> along_way_def v.along dx dy; through_least w dx dy rest

(* Two walls that are one line and one piece carry the same. *)
let (carried_on @ total) (q : query) (w : height_spot) (o : {o : opened | 0Z < o.wall.along.rise}) (v : {v : wall | 0Z < v.along.rise && one_line o.wall.along v.along && v.north === o.wall.north}) :
    {u : unit | carried q w { wall = v; from = o.from } = carried q w o} =
  let r = { wall = v; from = o.from } in carried_def q w o; carried_def q w r; same_line o.wall.along v.along w; same_corner o.wall.along v.along o.from w; on_line_of_def o.wall.along w; on_line_of_def v.along w;
  match q with Ends_along (dx, dy) -> same_way o.wall.along v.along dx dy | _ -> ()

(* {1 Below the height}  nothing changes: what comes in is what goes out or ends here. *)

let[@def transparent] below_it (y : item) (w : height_spot) : bool = not (beneath y w) && not (level y w)
let (across_low @ total) (q : query) (y : item) (w : {w : height_spot | not (level y w)}) (up : bool) (down : bool) (last : side option) (e : side) (more : piece list) :
    {u : unit | total q w (across y up down last e more) = total q w more} =
  let r = across y up down last e more in across_def y up down last e more; total_def q w r;
  match last with None -> () | Some f -> measure_def q w (Level (y, e, f)); measure_def q w (Level (y, f, e))
let rec (met_low @ total) (q : query) (y : item) (w : {w : height_spot | below_it y w}) (up : bool) (down : bool) (last : side option) (below : {l : opened list | fine y down last (walls_in l)}) (above : {l : wall list | fine y up last l}) :
    {u : unit | in_all q w (meet_at y up down last below above) = all_carried q w below} =
  let m = meet_at y up down last below above in
  meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above;
  let ins = walls_in below in walls_in_def below; fine_def y down last ins; fine_def y up last above; in_all_def q w m; all_carried_def q w below; all_carried_def q w m.opens; total_def q w m.pieces;
  let opened_here (v : wall) : {u : unit | carried q w { wall = v; from = y } = 0Z} = carried_def q w { wall = v; from = y }; is_corner_def v.along y w in
  match below with
  | [] ->
    (match above with
     | [] -> ()
     | v :: above_later ->
       above_up above_later; let s = Some v.along in fine_def y down s ins;
       let r = meet_at y v.north down s below above_later in met_low q y w v.north down s below above_later; in_all_def q w r; across_low q y w up down last v.along r.pieces; opened_here v)
  | o :: below_later ->
    below_up below_later;
    let ends (more : piece list) : {u : unit | total q w (Slanted (o, y) :: more) = carried q w o + total q w more} = total_def q w (Slanted (o, y) :: more); measure_def q w (Slanted (o, y)) in
    (match above with
     | [] -> let s = Some o.wall.along in fine_def y up s above; let r = meet_at y up o.wall.north s below_later above in met_low q y w up o.wall.north s below_later above; in_all_def q w r; across_low q y w up down last o.wall.along (Slanted (o, y) :: r.pieces); ends r.pieces
     | v :: above_later ->
       above_up above_later;
       if goes_on y up down last o below_later v above_later then begin
         goes_on_def y up down last o below_later v above_later; let s = Some v.along in next_below_def v.along below_later y; next_above_def v.along above_later y;
         let later = walls_in below_later in walls_in_def below_later; fine_def y o.wall.north (Some o.wall.along) later; fine_def y o.wall.north s later;
         (match below_later with [] -> () | o2 :: _ -> not_east_at_def y s o2.wall.along; is_west_def v.along o2.wall.along y; is_west_def o2.wall.along v.along y);
         let r = meet_at y v.north o.wall.north s below_later above_later in met_low q y w v.north o.wall.north s below_later above_later; in_all_def q w r; carried_on q w o v end
       else if is_west o.wall.along v.along y then begin
         let s = Some v.along in fine_def y down s ins; not_east_at_def y s o.wall.along; is_west_def v.along o.wall.along y; is_west_def o.wall.along v.along y;
         let r = meet_at y v.north down s below above_later in met_low q y w v.north down s below above_later; in_all_def q w r; across_low q y w up down last v.along r.pieces; opened_here v end
       else begin
         let s = Some o.wall.along in fine_def y up s above; not_east_at_def y s v.along; 
         let r = meet_at y up o.wall.north s below_later above in met_low q y w up o.wall.north s below_later above; in_all_def q w r; across_low q y w up down last o.wall.along (Slanted (o, y) :: r.pieces); ends r.pieces end)
[@@decreases amount_below below + amount_above above]

(* {1 Above the height}  the walls that begin or go on there are all that counts, and for the turns this holds at the height itself. *)

let[@def] at_or_over (q : query) (y : item) (w : height_spot) : bool = beneath y w || (level y w && (match q with Turns -> true | _ -> false))
let[@def] by_walls (q : query) (w : height_spot) (l : wall list) : t = match q with Turns -> wall_turns w l | Inside -> through w l | Touching -> through w l | Net -> 0Z | Ends -> 0Z | Ends_along _ -> 0Z
let (from_under @ total) (y : {y : item | 0Z < y.below}) (z : {z : item | 0Z < z.below && before z y}) (w : height_spot) : {u : unit | (not (beneath y w) || beneath z w) && (not (level y w) || beneath z w || level z w)} =
  before_def z y; beneath_def y w; beneath_def z w; level_def y w; level_def z w; let n = w.n_ in
  Point_laws.scaled n (z.above * y.below) (y.above * z.below); Point_laws.scaled y.below (z.above * n) (w.y_ * z.below); Point_laws.scaled z.below (y.above * n) (w.y_ * y.below);
  let _ : {u : unit | n * (z.above * y.below) = y.below * (z.above * n) && n * (y.above * z.below) = z.below * (y.above * n) && y.below * (w.y_ * z.below) = z.below * (w.y_ * y.below)} = () in ()
let (not_both @ total) (y : item) (w : height_spot) : {u : unit | not (beneath y w && level y w)} = beneath_def y w; level_def y w
let (carried_high @ total) (q : query) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | at_or_over q y w}) (o : {o : opened | 0Z < o.from.below && before o.from y}) (rest : wall list) :
    {u : unit | by_walls q w (o.wall :: rest) = carried q w o + by_walls q w rest} =
  let l = o.wall :: rest in at_or_over_def q y w; from_under y o.from w; carried_def q w o; by_walls_def q w l; by_walls_def q w rest; wall_turns_def w l; through_def w l; is_corner_def o.wall.along o.from w; not_both o.from w; not_both y w
let (across_high @ total) (q : query) (y : item) (w : {w : height_spot | at_or_over q y w}) (up : bool) (down : bool) (last : side option) (e : side) (more : piece list) :
    {u : unit | total q w (across y up down last e more) = total q w more} =
  let r = across y up down last e more in across_def y up down last e more; total_def q w r; at_or_over_def q y w; not_both y w;
  match last with None -> () | Some f -> measure_def q w (Level (y, e, f)); measure_def q w (Level (y, f, e))
let rec (met_high @ total) (q : query) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | at_or_over q y w}) (up : bool) (down : bool) (last : side option) (below : {l : opened list | began y l}) (above : wall list) :
    {u : unit | let m = meet_at y up down last below above in total q w m.pieces = 0Z && all_carried q w m.opens = by_walls q w above} =
  let m = meet_at y up down last below above in
  meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above;
  began_def y below; all_carried_def q w m.opens; total_def q w m.pieces; before_def y y;
  let ends (o : opened) (more : piece list) : {u : unit | total q w (Slanted (o, y) :: more) = total q w more} = total_def q w (Slanted (o, y) :: more); measure_def q w (Slanted (o, y)); at_or_over_def q y w; not_both y w; is_corner_def o.wall.along y w in
  match below with
  | [] ->
    (match above with
     | [] -> by_walls_def q w []; wall_turns_def w []; through_def w []
     | v :: above_later ->
       above_up above_later; let s = Some v.along in let r = meet_at y v.north down s below above_later in met_high q y w v.north down s below above_later; across_high q y w up down last v.along r.pieces; carried_high q y w { wall = v; from = y } above_later)
  | o :: below_later ->
    below_up below_later;
    let closes (_ : unit) : {u : unit | let r = meet_at y up o.wall.north (Some o.wall.along) below_later above in total q w (across y up down last o.wall.along (Slanted (o, y) :: r.pieces)) = total q w r.pieces} =
      let r = meet_at y up o.wall.north (Some o.wall.along) below_later above in across_high q y w up down last o.wall.along (Slanted (o, y) :: r.pieces); ends o r.pieces in
    (match above with
     | [] -> met_high q y w up o.wall.north (Some o.wall.along) below_later above; closes ()
     | v :: above_later ->
       above_up above_later; let s = Some v.along in
       if goes_on y up down last o below_later v above_later then begin met_high q y w v.north o.wall.north s below_later above_later; carried_high q y w { wall = v; from = o.from } above_later end
       else if is_west o.wall.along v.along y then begin
         let r = meet_at y v.north down s below above_later in met_high q y w v.north down s below above_later; across_high q y w up down last v.along r.pieces; carried_high q y w { wall = v; from = y } above_later end
       else begin met_high q y w up o.wall.north (Some o.wall.along) below_later above; closes () end)
[@@decreases amount_below below + amount_above above]

(* What goes on to the next height are the walls above, and all began here or below. *)
let rec (met_walls @ total) (y : {y : item | 0Z < y.below}) (up : bool) (down : bool) (last : side option) (below : {l : opened list | began y l}) (above : wall list) :
    {u : unit | let m = meet_at y up down last below above in walls_in m.opens === above && began y m.opens} =
  let m = meet_at y up down last below above in
  meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above; began_def y below; began_def y m.opens; walls_in_def m.opens; before_def y y;
  match below with
  | [] -> (match above with [] -> () | v :: above_later -> above_up above_later; met_walls y v.north down (Some v.along) below above_later)
  | o :: below_later ->
    below_up below_later;
    (match above with
     | [] -> met_walls y up o.wall.north (Some o.wall.along) below_later above
     | v :: above_later ->
       above_up above_later;
       if goes_on y up down last o below_later v above_later then met_walls y v.north o.wall.north (Some v.along) below_later above_later
       else if is_west o.wall.along v.along y then met_walls y v.north down (Some v.along) below above_later
       else met_walls y up o.wall.north (Some o.wall.along) below_later above)
[@@decreases amount_below below + amount_above above]
