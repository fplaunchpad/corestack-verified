(* What meets at a point of the height itself: from the east to the west, what is there while all walls so far were east of the point, when the last was at it,
   and when it is passed. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Sort_laws
open Border_spec
open Count_laws
open Spot_laws
open Meet_laws

let[@def] head_west (w : height_spot) (l : wall list) : bool = match l with [] -> true | v :: _ -> east_of_side v.along w
let[@def] last_west (w : height_spot) (last : side option) : bool = match last with None -> false | Some f -> east_of_side f w
let[@def] last_at (w : height_spot) (last : side option) : bool = match last with None -> false | Some f -> on_line_of f w
let[@def] last_east (w : height_spot) (last : side option) : bool = match last with None -> true | Some f -> west_of_side f w

(* A point is east of a line, on it or west of it. *)
let (one_place @ total) (e : side) (w : height_spot) : {u : unit | (if west_of_side e w then not (east_of_side e w) && not (on_line_of e w) else if east_of_side e w then not (on_line_of e w) else on_line_of e w)} =
  west_of_side_def e w; east_of_side_def e w; on_line_of_def e w
(* The place of the next wall, from that of the last. *)
let (next_place @ total) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (last : side option) (e : {e : side | 0Z < e.rise && not_east_at y last e}) :
    {u : unit | (not (last_west w last) || east_of_side e w) && (not (last_at w last) || not (west_of_side e w))
      && (match last with None -> true | Some f -> 0Z < f.rise && (not (is_west e f y) || ((east_of_side e w || west_of_side f w))) && (is_west e f y || (west_of_side e w === west_of_side f w && east_of_side e w === east_of_side f w)))} =
  not_east_at_def y last e; last_west_def w last; last_at_def w last; one_place e w; match last with None -> () | Some f -> one_place f w; west_told e f y w; west_told f e y w

(* {1 Passed}  Nothing is there any more. *)

let[@def transparent] not_turns (q : query) : bool = match q with Turns -> false | _ -> true
let (opened_at @ total) (q : query) (y : item) (w : height_spot) (v : {v : wall | not (on_line_of v.along w) && not_turns q}) (from : item) (more : opened list) :
    {u : unit | all_carried q w ({ wall = v; from } :: more) = all_carried q w more && carried q w { wall = v; from } = 0Z} =
  let o = { wall = v; from } in all_carried_def q w (o :: more); carried_def q w o; is_corner_def v.along from w
let (closed_at @ total) (q : query) (y : item) (w : height_spot) (o : {o : opened | not (on_line_of o.wall.along w) && not_turns q}) (more : piece list) :
    {u : unit | total q w (Slanted (o, y) :: more) = total q w more} =
  total_def q w (Slanted (o, y) :: more); measure_def q w (Slanted (o, y)); is_corner_def o.wall.along y w; carried_def q w o; is_corner_def o.wall.along o.from w
let (none_across @ total) (q : query) (y : item) (w : {w : height_spot | not_turns q}) (up : bool) (down : bool) (last : side option) (e : side)
    (more : {l : piece list | not (differ up down) || (last_west w last && east_of_side e w) || (last_east w last && west_of_side e w)}) : {u : unit | total q w (across y up down last e more) = total q w more} =
  let r = across y up down last e more in across_def y up down last e more; total_def q w r; last_west_def w last; last_east_def w last; one_place e w;
  match last with None -> () | Some f -> one_place f w; measure_def q w (Level (y, e, f)); measure_def q w (Level (y, f, e))
let[@def] is_away (y : item) (w : height_spot) (up : bool) (down : bool) (last : side option) (below : opened list) (above : wall list) : bool =
  level y w && fine y down last (walls_in below) && fine y up last above && head_west w (walls_in below) && head_west w above && (not (differ up down) || last_west w last)
let rec (met_away @ total) (q : {q : query | not_turns q}) (y : {y : item | 0Z < y.below}) (w : height_spot) (up : bool) (down : bool) (last : side option) (below : opened list) (above : {l : wall list | is_away y w up down last below l}) :
    {u : unit | in_all q w (meet_at y up down last below above) = 0Z} =
  let m = meet_at y up down last below above in is_away_def y w up down last below above;
  meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above;
  let ins = walls_in below in walls_in_def below; fine_def y down last ins; fine_def y up last above; in_all_def q w m; all_carried_def q w m.opens; total_def q w m.pieces; head_west_def w ins; head_west_def w above;
  (* The state after a wall that is west of the point. *)
  let next (e : {e : side | 0Z < e.rise}) (up2 : bool) (down2 : bool) (b : opened list) (a : wall list) : {u : unit | is_away y w up2 down2 (Some e) b a || not (east_of_side e w && fine y down2 (Some e) (walls_in b) && fine y up2 (Some e) a)} =
    let s = Some e in is_away_def y w up2 down2 s b a; last_west_def w s; let k = walls_in b in head_west_def w k; head_west_def w a; fine_def y down2 s k; fine_def y up2 s a;
    if east_of_side e w then begin (match k with [] -> () | v :: _ -> if fine y down2 s k then next_place y w s v.along else ()); (match a with [] -> () | v :: _ -> if fine y up2 s a then next_place y w s v.along else ()) end else () in
  let after (r : met) : {u : unit | in_all q w r = total q w r.pieces + all_carried q w r.opens} = in_all_def q w r in
  match below with
  | [] ->
    (match above with
     | [] -> ()
     | v :: above_later ->
       above_up above_later; let s = Some v.along in fine_def y down s ins; next v.along v.north down below above_later; one_place v.along w;
       let r = meet_at y v.north down s below above_later in met_away q y w v.north down s below above_later; after r; none_across q y w up down last v.along r.pieces; opened_at q y w v y r.opens)
  | o :: below_later ->
    below_up below_later; one_place o.wall.along w;
    (match above with
     | [] -> let s = Some o.wall.along in fine_def y up s above; next o.wall.along up o.wall.north below_later above;
       let r = meet_at y up o.wall.north s below_later above in met_away q y w up o.wall.north s below_later above; after r; none_across q y w up down last o.wall.along (Slanted (o, y) :: r.pieces); closed_at q y w o r.pieces
     | v :: above_later ->
       above_up above_later; one_place v.along w;
       if goes_on y up down last o below_later v above_later then begin
         goes_on_def y up down last o below_later v above_later; let s = Some v.along in next_below_def v.along below_later y;
         let later = walls_in below_later in walls_in_def below_later; fine_def y o.wall.north (Some o.wall.along) later; fine_def y o.wall.north s later;
         (match below_later with [] -> () | o2 :: _ -> not_east_at_def y s o2.wall.along; is_west_def v.along o2.wall.along y; is_west_def o2.wall.along v.along y);
         next v.along v.north o.wall.north below_later above_later;
         let r = meet_at y v.north o.wall.north s below_later above_later in met_away q y w v.north o.wall.north s below_later above_later; after r; opened_at q y w v o.from r.opens end
       else if is_west o.wall.along v.along y then begin
         let s = Some v.along in fine_def y down s ins; not_east_at_def y s o.wall.along; is_west_def v.along o.wall.along y; is_west_def o.wall.along v.along y; next v.along v.north down below above_later;
         let r = meet_at y v.north down s below above_later in met_away q y w v.north down s below above_later; after r; none_across q y w up down last v.along r.pieces; opened_at q y w v y r.opens end
       else begin
         let s = Some o.wall.along in fine_def y up s above; not_east_at_def y s v.along; next o.wall.along up o.wall.north below_later above;
         let r = meet_at y up o.wall.north s below_later above in met_away q y w up o.wall.north s below_later above; after r; none_across q y w up down last o.wall.along (Slanted (o, y) :: r.pieces); closed_at q y w o r.pieces end)
[@@decreases amount_below below + amount_above above]

(* {1 The last was at the point}  Walls that begin or end there are all counted alike, but for their direction. *)

let[@def] at_wall (q : query) (w : height_spot) (v : wall) (begins : bool) : t =
  if on_line_of v.along w then (match q with Turns -> 0Z | Net -> if begins then sign v.north else 0Z - sign v.north | Inside -> 0Z | Touching -> 1Z | Ends -> 1Z | Ends_along (dx, dy) -> one_if (along_way v.along dx dy)) else 0Z
let (opened_is @ total) (q : {q : query | not_turns q}) (y : item) (w : {w : height_spot | level y w}) (v : wall) (more : opened list) :
    {u : unit | all_carried q w ({ wall = v; from = y } :: more) = all_carried q w more + at_wall q w v true} =
  let o = { wall = v; from = y } in all_carried_def q w (o :: more); carried_def q w o; is_corner_def v.along y w; at_wall_def q w v true; not_both y w
let (closed_is @ total) (q : {q : query | not_turns q}) (y : item) (w : {w : height_spot | level y w}) (o : opened) (more : piece list) :
    {u : unit | total q w (Slanted (o, y) :: more) = total q w more + at_wall q w o.wall false} =
  total_def q w (Slanted (o, y) :: more); measure_def q w (Slanted (o, y)); is_corner_def o.wall.along y w; at_wall_def q w o.wall false; not_both y w
(* The level piece west of the point, which has it as an end. *)
let[@def] at_level (q : query) (up : bool) (down : bool) : t =
  if differ up down then (match q with Turns -> 0Z | Net -> one_if down - one_if up | Inside -> 0Z | Touching -> 1Z | Ends -> 1Z | Ends_along (_, dy) -> one_if (dy = 0Z)) else 0Z
let (across_at @ total) (q : {q : query | not_turns q}) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (up : bool) (down : bool) (last : {l : side option | last_at w l}) (e : {e : side | 0Z < e.rise && not_east_at y last e}) (more : piece list) :
    {u : unit | total q w (across y up down last e more) = total q w more + (if east_of_side e w then at_level q up down else 0Z)} =
  let r = across y up down last e more in across_def y up down last e more; total_def q w r; last_at_def w last; next_place y w last e; one_place e w; at_level_def q up down;
  match last with None -> () | Some f -> one_place f w; measure_def q w (Level (y, e, f)); measure_def q w (Level (y, f, e))
let[@def] is_here (y : item) (w : height_spot) (up : bool) (down : bool) (last : side option) (below : opened list) (above : wall list) : bool =
  level y w && fine y down last (walls_in below) && fine y up last above && last_at w last
(* After the next wall [e] the last is at the point again, or the point is passed. *)
let (then_here @ total) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (e : {e : side | 0Z < e.rise && not (west_of_side e w)}) (up : bool) (down : bool) (b : {l : opened list | fine y down (Some e) (walls_in l)}) (a : {l : wall list | fine y up (Some e) l}) :
    {u : unit | if on_line_of e w then is_here y w up down (Some e) b a else is_away y w up down (Some e) b a && east_of_side e w} =
  let s = Some e in let k = walls_in b in is_here_def y w up down s b a; is_away_def y w up down s b a; last_at_def w s; last_west_def w s; one_place e w; head_west_def w k; head_west_def w a; fine_def y down s k; fine_def y up s a;
  (match k with [] -> () | v :: _ -> next_place y w s v.along); (match a with [] -> () | v :: _ -> next_place y w s v.along)

(* What is left when the last was at the point: the level piece to the west of it, and the walls that are still to come there. [k] of all are in the direction
   (dx, dy): these are the walls in this direction and, when it is level, that piece. *)
let[@def] left_here (w : height_spot) (dx : t) (dy : t) (up : bool) (down : bool) (b : wall list) (a : wall list) (m : met) : bool =
  let k = in_all (Ends_along (dx, dy)) w m - through_so w dx dy b - through_so w dx dy a in
  in_all Net w m = one_if down - one_if up && in_all Inside w m = 0Z && (k = 0Z || (k = 1Z && dy = 0Z)) && through w b + through w a + k <= in_all Ends w m
let (at_wall_all @ total) (w : height_spot) (dx : t) (dy : t) (v : wall) (begins : bool) :
    {u : unit | let on = on_line_of v.along w in at_wall Net w v begins = (if on then (if begins then sign v.north else 0Z - sign v.north) else 0Z) && at_wall Inside w v begins = 0Z && at_wall Touching w v begins = one_if on && at_wall Ends w v begins = one_if on
      && at_wall (Ends_along (dx, dy)) w v begins = one_if (on && along_way v.along dx dy) && (dy <> 0Z || not (along_way v.along dx dy))} =
  at_wall_def Net w v begins; at_wall_def Inside w v begins; at_wall_def Touching w v begins; at_wall_def Ends w v begins; at_wall_def (Ends_along (dx, dy)) w v begins; along_way_def v.along dx dy
let (at_level_all @ total) (dx : t) (dy : t) (up : bool) (down : bool) :
    {u : unit | let on = differ up down in at_level Net up down = (if on then one_if down - one_if up else 0Z) && at_level Inside up down = 0Z && at_level Ends up down = one_if on && at_level (Ends_along (dx, dy)) up down = one_if (on && dy = 0Z)} =
  at_level_def Net up down; at_level_def Inside up down; at_level_def Ends up down; at_level_def (Ends_along (dx, dy)) up down
let rec (none_through @ total) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (now : bool) (last : side option) (l : {l : wall list | fine y now last l && head_west w l}) : {u : unit | through w l = 0Z} =
  through_def w l; fine_def y now last l; head_west_def w l;
  match l with [] -> () | v :: rest -> one_place v.along w; fine_def y v.north (Some v.along) rest; head_west_def w rest; last_west_def w (Some v.along);
    (match rest with [] -> () | x :: _ -> next_place y w (Some v.along) x.along); none_through y w v.north (Some v.along) rest
let (nothing_through @ total) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (now : bool) (last : side option) (dx : t) (dy : t) (l : {l : wall list | fine y now last l && head_west w l}) : {u : unit | through w l = 0Z && through_so w dx dy l = 0Z} =
  none_through y w now last l; through_least w dx dy l
(* The two ways in which a wall is taken alone. *)
type taken = { met : met; next : met }
let (takes_above @ total) (q : {q : query | not_turns q}) (y : item) (w : {w : height_spot | level y w}) (up : bool) (down : bool) (last : side option) (v : wall) (r : met) :
    {u : unit | in_all q w { pieces = across y up down last v.along r.pieces; opens = { wall = v; from = y } :: r.opens } = total q w (across y up down last v.along r.pieces) + all_carried q w r.opens + at_wall q w v true && in_all q w r = total q w r.pieces + all_carried q w r.opens} =
  in_all_def q w { pieces = across y up down last v.along r.pieces; opens = { wall = v; from = y } :: r.opens }; in_all_def q w r; opened_is q y w v r.opens
let (takes_below @ total) (q : {q : query | not_turns q}) (y : item) (w : {w : height_spot | level y w}) (up : bool) (down : bool) (last : side option) (o : opened) (r : met) :
    {u : unit | in_all q w { pieces = across y up down last o.wall.along (Slanted (o, y) :: r.pieces); opens = r.opens } = total q w (across y up down last o.wall.along (Slanted (o, y) :: r.pieces)) + all_carried q w r.opens
      && total q w (Slanted (o, y) :: r.pieces) = total q w r.pieces + at_wall q w o.wall false && in_all q w r = total q w r.pieces + all_carried q w r.opens} =
  in_all_def q w { pieces = across y up down last o.wall.along (Slanted (o, y) :: r.pieces); opens = r.opens }; in_all_def q w r; closed_is q y w o r.pieces

let rec (met_here @ total) (dx : t) (dy : t) (y : {y : item | 0Z < y.below}) (w : height_spot) (up : bool) (down : bool) (last : side option) (below : opened list) (above : {l : wall list | is_here y w up down last below l}) :
    {u : unit | left_here w dx dy up down (walls_in below) above (meet_at y up down last below above)} =
  let m = meet_at y up down last below above in is_here_def y w up down last below above;
  let ins = walls_in below in left_here_def w dx dy up down ins above m;
  meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above; walls_in_def below; fine_def y down last ins; fine_def y up last above;
  through_def w ins; through_def w above; through_so_def w dx dy ins; through_so_def w dx dy above;
  let along = Ends_along (dx, dy) in at_level_all dx dy up down;
  (* What holds for the walls that are left, for what is left. *)
  let later (e : {e : side | 0Z < e.rise && not (west_of_side e w)}) (up2 : bool) (down2 : bool) (b : {l : opened list | amount_below l + amount_above above <= amount_below below + amount_above above && fine y down2 (Some e) (walls_in l)})
      (a : {l : wall list | fine y up2 (Some e) l && amount_below b + amount_above l < amount_below below + amount_above above}) (r : {r : met | r === meet_at y up2 down2 (Some e) b a}) :
      {u : unit | if on_line_of e w then is_here y w up2 down2 (Some e) b a else (in_all Net w r = 0Z && in_all Inside w r = 0Z && in_all Ends w r = 0Z && in_all along w r = 0Z && east_of_side e w
        && through w (walls_in b) = 0Z && through w a = 0Z && through_so w dx dy (walls_in b) = 0Z && through_so w dx dy a = 0Z)} =
    then_here y w e up2 down2 b a; let s = Some e in
    if on_line_of e w then () else begin
      is_away_def y w up2 down2 s b a; met_away Net y w up2 down2 s b a; met_away Inside y w up2 down2 s b a; met_away Ends y w up2 down2 s b a; met_away along y w up2 down2 s b a;
      nothing_through y w down2 s dx dy (walls_in b); nothing_through y w up2 s dx dy a end in
  let above_alone (v : {v : wall | not_east_at y last v.along && 0Z < v.along.rise}) (r : met) : {u : unit | let m2 = { pieces = across y up down last v.along r.pieces; opens = { wall = v; from = y } :: r.opens } in let on = on_line_of v.along w in let far = east_of_side v.along w && differ up down in
      in_all Net w m2 = in_all Net w r + (if on then sign v.north else 0Z) + (if far then one_if down - one_if up else 0Z) && in_all Inside w m2 = in_all Inside w r && in_all Ends w m2 = in_all Ends w r + one_if on + one_if far
      && in_all along w m2 = in_all along w r + one_if (on && along_way v.along dx dy) + one_if (far && dy = 0Z) && (dy <> 0Z || not (along_way v.along dx dy))} =
    at_wall_all w dx dy v true; takes_above Net y w up down last v r; takes_above Inside y w up down last v r; takes_above Ends y w up down last v r; takes_above along y w up down last v r;
    let e = v.along in across_at Net y w up down last e r.pieces; across_at Inside y w up down last e r.pieces; across_at Ends y w up down last e r.pieces; across_at along y w up down last e r.pieces in
  let below_alone (o : {o : opened | not_east_at y last o.wall.along && 0Z < o.wall.along.rise}) (r : met) : {u : unit | let e = o.wall.along in let m2 = { pieces = across y up down last e (Slanted (o, y) :: r.pieces); opens = r.opens } in let on = on_line_of e w in let far = east_of_side e w && differ up down in
      in_all Net w m2 = in_all Net w r + (if on then 0Z - sign o.wall.north else 0Z) + (if far then one_if down - one_if up else 0Z) && in_all Inside w m2 = in_all Inside w r && in_all Ends w m2 = in_all Ends w r + one_if on + one_if far
      && in_all along w m2 = in_all along w r + one_if (on && along_way e dx dy) + one_if (far && dy = 0Z) && (dy <> 0Z || not (along_way e dx dy))} =
    at_wall_all w dx dy o.wall false; takes_below Net y w up down last o r; takes_below Inside y w up down last o r; takes_below Ends y w up down last o r; takes_below along y w up down last o r;
    let e = o.wall.along in let k = Slanted (o, y) :: r.pieces in across_at Net y w up down last e k; across_at Inside y w up down last e k; across_at Ends y w up down last e k; across_at along y w up down last e k in
  match below with
  | [] ->
    (match above with
     | [] -> in_all_def Net w m; in_all_def Inside w m; in_all_def Ends w m; in_all_def along w m; total_def Net w []; total_def Inside w []; total_def Ends w []; total_def along w []; all_carried_def Net w []; all_carried_def Inside w []; all_carried_def Ends w []; all_carried_def along w []
     | v :: above_later ->
       above_up above_later; let s = Some v.along in fine_def y down s ins; next_place y w last v.along; one_place v.along w;
       let r = meet_at y v.north down s below above_later in later v.along v.north down below above_later r; above_alone v r;
       if on_line_of v.along w then begin is_here_def y w v.north down s below above_later; met_here dx dy y w v.north down s below above_later; left_here_def w dx dy v.north down ins above_later r end else ())
  | o :: below_later ->
    below_up below_later; let e = o.wall.along in let k = walls_in below_later in
    let closes (_ : {u : unit | match above with [] -> true | v :: _ -> not (is_west e v.along y)}) : {u : unit | let r = meet_at y up o.wall.north (Some e) below_later above in
        left_here w dx dy up down ins above { pieces = across y up down last e (Slanted (o, y) :: r.pieces); opens = r.opens }} =
      let s = Some e in fine_def y up s above; (match above with [] -> () | v :: _ -> not_east_at_def y s v.along); next_place y w last e; one_place e w;
      let r = meet_at y up o.wall.north s below_later above in later e up o.wall.north below_later above r; below_alone o r;
      left_here_def w dx dy up down ins above { pieces = across y up down last e (Slanted (o, y) :: r.pieces); opens = r.opens };
      if on_line_of e w then begin is_here_def y w up o.wall.north s below_later above; met_here dx dy y w up o.wall.north s below_later above; left_here_def w dx dy up o.wall.north k above r end else () in
    (match above with
     | [] -> closes ()
     | v :: above_later ->
       above_up above_later; let s = Some v.along in next_place y w last v.along; one_place v.along w;
       if goes_on y up down last o below_later v above_later then begin
         goes_on_def y up down last o below_later v above_later; next_below_def v.along below_later y; past_def v.along last y; last_at_def w last; (match last with None -> () | Some f -> one_place f w); same_line e v.along w; one_place e w;
         walls_in_def below_later; fine_def y o.wall.north (Some e) k; fine_def y o.wall.north s k;
         (match below_later with [] -> () | o2 :: _ -> not_east_at_def y s o2.wall.along; is_west_def v.along o2.wall.along y; is_west_def o2.wall.along v.along y);
         let r = meet_at y v.north o.wall.north s below_later above_later in later v.along v.north o.wall.north below_later above_later r;
         let all (q : {q : query | not_turns q}) : {u : unit | in_all q w { pieces = r.pieces; opens = { wall = v; from = o.from } :: r.opens } = in_all q w r} =
           in_all_def q w r; in_all_def q w { pieces = r.pieces; opens = { wall = v; from = o.from } :: r.opens }; opened_at q y w v o.from r.opens in
         all Net; all Inside; all Ends; all along end
       else if is_west e v.along y then begin
         fine_def y down s ins; not_east_at_def y s e; is_west_def v.along e y; is_west_def e v.along y;
         let r = meet_at y v.north down s below above_later in later v.along v.north down below above_later r; above_alone v r;
         if on_line_of v.along w then begin is_here_def y w v.north down s below above_later; met_here dx dy y w v.north down s below above_later; left_here_def w dx dy v.north down ins above_later r end else () end
       else closes ())
[@@decreases amount_below below + amount_above above]

(* {1 All walls so far were east of the point} *)

let[@def transparent] is_some (last : side option) : bool = match last with None -> false | Some _ -> true
let[@def] is_east (y : item) (w : height_spot) (up : bool) (down : bool) (last : side option) (below : opened list) (above : wall list) : bool =
  level y w && fine y down last (walls_in below) && fine y up last above && last_east w last && (is_some last || not (differ up down))
(* All began strictly below the height. *)
let[@def] rec began_under (y : item) (l : opened list) : bool = match l with [] -> true | o :: rest -> 0Z < o.from.below && not (before y o.from) && began_under y rest
(* The level piece from the last wall to [e], for a point on the line of [e], and for one between them. *)
let[@def] at_right (q : query) (up : bool) (down : bool) (e : side) (w : height_spot) : t =
  if not (differ up down) || west_of_side e w then 0Z
  else if on_line_of e w then (match q with Turns -> 0Z | Net -> one_if up - one_if down | Inside -> 0Z | Touching -> 1Z | Ends -> 1Z | Ends_along (_, dy) -> one_if (dy = 0Z))
  else (match q with Inside -> 1Z | Touching -> 1Z | _ -> 0Z)
let (across_right @ total) (q : {q : query | not_turns q}) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (up : bool) (down : bool) (last : {l : side option | last_east w l && (is_some l || not (differ up down))}) (e : {e : side | 0Z < e.rise && not_east_at y last e}) (more : piece list) :
    {u : unit | total q w (across y up down last e more) = total q w more + at_right q up down e w} =
  let r = across y up down last e more in across_def y up down last e more; total_def q w r; last_east_def w last; next_place y w last e; one_place e w; at_right_def q up down e w;
  match last with None -> () | Some f -> one_place f w; measure_def q w (Level (y, e, f)); measure_def q w (Level (y, f, e))
let[@def] good_corner (w : height_spot) (dx : t) (dy : t) (m : met) : bool =
  in_all Net w m = 0Z && (in_all Inside w m = 0Z || in_all Touching w m = 1Z) && (in_all (Ends_along (dx, dy)) w m <= 1Z || 3Z <= in_all Ends w m)
(* A wall that goes on through the point. *)
let (goes_through @ total) (q : {q : query | not_turns q}) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (v : wall) (from : {z : item | 0Z < z.below && not (before y z)}) :
    {u : unit | carried q w { wall = v; from } = (if on_line_of v.along w then (match q with Inside -> 1Z | Touching -> 1Z | _ -> 0Z) else 0Z)} =
  let o = { wall = v; from } in carried_def q w o; is_corner_def v.along from w; not_both from w; before_def y from; beneath_def from w; level_def y w;
  let n = w.n_ in Point_laws.scaled n (from.above * y.below) (y.above * from.below); Point_laws.scaled y.below (from.above * n) (w.y_ * from.below);
  let _ : {u : unit | n * (from.above * y.below) = y.below * (from.above * n) && n * (y.above * from.below) = (y.above * n) * from.below && y.below * (w.y_ * from.below) = (w.y_ * y.below) * from.below} = () in ()
(* The point is on two walls in one direction, one from below and one from above, and on no other: then they go on as one. *)
let (would_go_on @ total) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (dx : t) (dy : t) (up : bool) (down : {d : bool | not (differ up d)}) (last : {l : side option | last_east w l}) (o : {o : opened | 0Z < o.wall.along.rise && on_line_of o.wall.along w && along_way o.wall.along dx dy})
    (below : {l : opened list | fine y o.wall.north (Some o.wall.along) (walls_in l) && through w (walls_in l) = 0Z}) (v : {v : wall | 0Z < v.along.rise && not_east_at y last v.along && on_line_of v.along w && along_way v.along dx dy}) (above : {l : wall list | fine y v.north (Some v.along) l && through w l = 0Z}) :
    {u : unit | goes_on y up down last o below v above} =
  goes_on_def y up down last o below v above; one_way o.wall.along v.along w dx dy; past_def v.along last y; last_east_def w last; not_east_at_def y last v.along; one_place v.along w; one_place o.wall.along w;
  (match last with None -> () | Some f -> one_place f w; west_told v.along f y w);
  next_below_def v.along below y; next_above_def v.along above y; walls_in_def below; let k = walls_in below in through_def w k; through_def w above; fine_def y o.wall.north (Some o.wall.along) k; fine_def y v.north (Some v.along) above;
  let least (l : wall list) : {u : unit | 0Z <= through w l} = through_least w 0Z 1Z l in
  (match below with [] -> () | o2 :: rest -> least (walls_in rest); let e = o2.wall.along in one_place e w; next_place y w (Some o.wall.along) e; last_at_def w (Some o.wall.along); west_told e v.along y w; west_told v.along e y w);
  (match above with [] -> () | v2 :: rest -> least rest; let e = v2.along in one_place e w; next_place y w (Some v.along) e; last_at_def w (Some v.along); west_told e v.along y w; west_told v.along e y w)

let (then_east @ total) (y : {y : item | 0Z < y.below}) (w : {w : height_spot | level y w}) (e : {e : side | 0Z < e.rise && west_of_side e w}) (up : bool) (down : bool) (b : {l : opened list | fine y down (Some e) (walls_in l)}) (a : {l : wall list | fine y up (Some e) l}) :
    {u : unit | is_east y w up down (Some e) b a} = is_east_def y w up down (Some e) b a; last_east_def w (Some e)
let (sum_of @ total) (q : query) (w : height_spot) (r : met) : {u : unit | in_all q w r = total q w r.pieces + all_carried q w r.opens} = in_all_def q w r
let (at_right_all @ total) (dx : t) (dy : t) (up : bool) (down : bool) (e : side) (w : height_spot) :
    {u : unit | let some = differ up down && not (west_of_side e w) in let on = some && on_line_of e w in at_right Net up down e w = (if on then one_if up - one_if down else 0Z) && at_right Inside up down e w = one_if (some && not on) && at_right Touching up down e w = one_if some
      && at_right Ends up down e w = one_if on && at_right (Ends_along (dx, dy)) up down e w = one_if (on && dy = 0Z)} =
  at_right_def Net up down e w; at_right_def Inside up down e w; at_right_def Touching up down e w; at_right_def Ends up down e w; at_right_def (Ends_along (dx, dy)) up down e w
let rec (met_east @ total) (dx : t) (dy : t) (y : {y : item | 0Z < y.below}) (w : height_spot) (up : bool) (down : bool) (last : side option) (below : {l : opened list | began_under y l && through_so w dx dy (walls_in l) <= 1Z})
    (above : {l : wall list | is_east y w up down last below l && through_so w dx dy l <= 1Z}) : {u : unit | good_corner w dx dy (meet_at y up down last below above)} =
  let m = meet_at y up down last below above in is_east_def y w up down last below above; good_corner_def w dx dy m;
  let ins = walls_in below in meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above; walls_in_def below; fine_def y down last ins; fine_def y up last above; began_under_def y below;
  through_def w ins; through_def w above; through_so_def w dx dy ins; through_so_def w dx dy above; through_least w dx dy ins; through_least w dx dy above;
  let along = Ends_along (dx, dy) in
  (* The point is passed: what is left is nothing. *)
  let passed_by (e : {e : side | 0Z < e.rise && east_of_side e w}) (up2 : bool) (down2 : bool) (b : {l : opened list | fine y down2 (Some e) (walls_in l)}) (a : {l : wall list | fine y up2 (Some e) l}) :
      {u : unit | let r = meet_at y up2 down2 (Some e) b a in in_all Net w r = 0Z && in_all Inside w r = 0Z && in_all Touching w r = 0Z && in_all Ends w r = 0Z && in_all along w r = 0Z} =
    one_place e w; then_here y w e up2 down2 b a; let s = Some e in met_away Net y w up2 down2 s b a; met_away Inside y w up2 down2 s b a; met_away Touching y w up2 down2 s b a; met_away Ends y w up2 down2 s b a; met_away along y w up2 down2 s b a in
  let above_alone (v : {v : wall | not_east_at y last v.along && 0Z < v.along.rise}) (r : met) : {u : unit | let e = v.along in let m2 = { pieces = across y up down last e r.pieces; opens = { wall = v; from = y } :: r.opens } in
      let on = on_line_of e w in let some = differ up down && not (west_of_side e w) in
      in_all Net w m2 = in_all Net w r + (if on then sign v.north else 0Z) + (if some && on then one_if up - one_if down else 0Z) && in_all Inside w m2 = in_all Inside w r + one_if (some && not on) && in_all Touching w m2 = in_all Touching w r + one_if on + one_if some
      && in_all Ends w m2 = in_all Ends w r + one_if on + one_if (some && on) && in_all along w m2 = in_all along w r + one_if (on && along_way e dx dy) + one_if (some && on && dy = 0Z) && (dy <> 0Z || not (along_way e dx dy))} =
    at_wall_all w dx dy v true; let e = v.along in at_right_all dx dy up down e w;
    takes_above Net y w up down last v r; takes_above Inside y w up down last v r; takes_above Touching y w up down last v r; takes_above Ends y w up down last v r; takes_above along y w up down last v r;
    let k = r.pieces in across_right Net y w up down last e k; across_right Inside y w up down last e k; across_right Touching y w up down last e k; across_right Ends y w up down last e k; across_right along y w up down last e k in
  let below_alone (o : {o : opened | not_east_at y last o.wall.along && 0Z < o.wall.along.rise}) (r : met) : {u : unit | let e = o.wall.along in let m2 = { pieces = across y up down last e (Slanted (o, y) :: r.pieces); opens = r.opens } in
      let on = on_line_of e w in let some = differ up down && not (west_of_side e w) in
      in_all Net w m2 = in_all Net w r + (if on then 0Z - sign o.wall.north else 0Z) + (if some && on then one_if up - one_if down else 0Z) && in_all Inside w m2 = in_all Inside w r + one_if (some && not on) && in_all Touching w m2 = in_all Touching w r + one_if on + one_if some
      && in_all Ends w m2 = in_all Ends w r + one_if on + one_if (some && on) && in_all along w m2 = in_all along w r + one_if (on && along_way e dx dy) + one_if (some && on && dy = 0Z) && (dy <> 0Z || not (along_way e dx dy))} =
    at_wall_all w dx dy o.wall false; let e = o.wall.along in at_right_all dx dy up down e w;
    takes_below Net y w up down last o r; takes_below Inside y w up down last o r; takes_below Touching y w up down last o r; takes_below Ends y w up down last o r; takes_below along y w up down last o r;
    let k = Slanted (o, y) :: r.pieces in across_right Net y w up down last e k; across_right Inside y w up down last e k; across_right Touching y w up down last e k; across_right Ends y w up down last e k; across_right along y w up down last e k in
  (* [v] is taken alone. *)
  let opens_one (v : wall) (above_later : {l : wall list | above === v :: l && (match below with [] -> true | o :: _ -> is_west o.wall.along v.along y)}) : {u : unit | let e = v.along in let r = meet_at y v.north down (Some e) below above_later in
      good_corner w dx dy { pieces = across y up down last e r.pieces; opens = { wall = v; from = y } :: r.opens }} =
    above_up above_later; let e = v.along in let s = Some e in next_place y w last e; one_place e w; through_least w dx dy above_later; fine_def y down s ins;
    (match below with [] -> () | o :: _ -> not_east_at_def y s o.wall.along; is_west_def e o.wall.along y; is_west_def o.wall.along e y; west_told o.wall.along e y w; one_place o.wall.along w);
    let r = meet_at y v.north down s below above_later in above_alone v r; good_corner_def w dx dy { pieces = across y up down last e r.pieces; opens = { wall = v; from = y } :: r.opens };
    if west_of_side e w then begin then_east y w e v.north down below above_later; met_east dx dy y w v.north down s below above_later; good_corner_def w dx dy r end
    else if east_of_side e w then passed_by e v.north down below above_later
    else begin then_here y w e v.north down below above_later; met_here dx dy y w v.north down s below above_later; left_here_def w dx dy v.north down ins above_later r;
      (match below with [] -> () | o :: _ -> head_west_def w ins; nothing_through y w down s dx dy ins) end in
  match below with
  | [] -> (match above with
     | [] -> sum_of Net w m; sum_of Inside w m; sum_of along w m; total_def Net w []; total_def Inside w []; total_def along w []; all_carried_def Net w []; all_carried_def Inside w []; all_carried_def along w []
     | v :: above_later -> opens_one v above_later)
  | o :: below_later ->
    below_up below_later; let e = o.wall.along in let k = walls_in below_later in through_least w dx dy k;
    let closes (_ : {u : unit | match above with [] -> true | v :: later -> not (is_west e v.along y) && not (goes_on y up down last o below_later v later)}) : {u : unit | let r = meet_at y up o.wall.north (Some e) below_later above in
        good_corner w dx dy { pieces = across y up down last e (Slanted (o, y) :: r.pieces); opens = r.opens }} =
      let s = Some e in fine_def y up s above; (match above with [] -> () | v :: _ -> not_east_at_def y s v.along); next_place y w last e; one_place e w;
      let r = meet_at y up o.wall.north s below_later above in below_alone o r; good_corner_def w dx dy { pieces = across y up down last e (Slanted (o, y) :: r.pieces); opens = r.opens };
      if west_of_side e w then begin then_east y w e up o.wall.north below_later above; met_east dx dy y w up o.wall.north s below_later above; good_corner_def w dx dy r end
      else if east_of_side e w then passed_by e up o.wall.north below_later above
      else begin
        then_here y w e up o.wall.north below_later above; met_here dx dy y w up o.wall.north s below_later above; left_here_def w dx dy up o.wall.north k above r;
        match above with [] -> () | v :: later ->
          through_least w dx dy later; let a = v.along in one_place a w; next_place y w s a;
          if on_line_of a w then begin if not (differ up down) && along_way e dx dy && along_way a dx dy && through w k = 0Z && through w later = 0Z then would_go_on y w dx dy up down last o below_later v later else () end
          else begin head_west_def w above; nothing_through y w up s dx dy above end end in
    (match above with
     | [] -> closes ()
     | v :: above_later ->
       above_up above_later; let s = Some v.along in next_place y w last v.along; one_place v.along w;
       if goes_on y up down last o below_later v above_later then begin
         goes_on_def y up down last o below_later v above_later; next_below_def v.along below_later y; next_above_def v.along above_later y; same_line e v.along w; one_place e w; through_least w dx dy above_later;
         walls_in_def below_later; fine_def y o.wall.north (Some e) k; fine_def y o.wall.north s k; fine_def y v.north s above_later;
         (match below_later with [] -> () | o2 :: _ -> not_east_at_def y s o2.wall.along; is_west_def v.along o2.wall.along y; is_west_def o2.wall.along v.along y; west_told o2.wall.along v.along y w; one_place o2.wall.along w);
         (match above_later with [] -> () | v2 :: _ -> west_told v2.along v.along y w; one_place v2.along w);
         let r = meet_at y v.north o.wall.north s below_later above_later in
         let all (q : {q : query | not_turns q}) : {u : unit | in_all q w { pieces = r.pieces; opens = { wall = v; from = o.from } :: r.opens } = in_all q w r + (if on_line_of v.along w then (match q with Inside -> 1Z | Touching -> 1Z | _ -> 0Z) else 0Z)} =
           let l = { wall = v; from = o.from } :: r.opens in in_all_def q w r; in_all_def q w { pieces = r.pieces; opens = l }; all_carried_def q w l; goes_through q y w v o.from in
         all Net; all Inside; all Touching; all Ends; all along;
         if west_of_side v.along w then begin then_east y w v.along v.north o.wall.north below_later above_later; met_east dx dy y w v.north o.wall.north s below_later above_later; good_corner_def w dx dy r end
         else if east_of_side v.along w then passed_by v.along v.north o.wall.north below_later above_later
         else begin head_west_def w k; head_west_def w above_later; is_away_def y w v.north o.wall.north s below_later above_later;
           met_away Net y w v.north o.wall.north s below_later above_later; met_away Inside y w v.north o.wall.north s below_later above_later; met_away Touching y w v.north o.wall.north s below_later above_later;
           met_away Ends y w v.north o.wall.north s below_later above_later; met_away along y w v.north o.wall.north s below_later above_later end end
       else if is_west e v.along y then opens_one v above_later
       else closes ())
[@@decreases amount_below below + amount_above above]
