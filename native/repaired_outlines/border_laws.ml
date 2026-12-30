(* What the pieces of the border are together, for every point: they turn once around it when it is in the shape and else not at all; as many begin there as
   end; when it is an inner point of one, it is on no other; and when two of them end there in one direction or its opposite, a third one does. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Cell_laws
open Side_laws
open Held_laws
open Border_spec
open Count_laws
open Spot_laws
open Meet_laws
open Corner_laws
open Wall_laws
open Seen_laws
open Rows_laws

(* {1 Points and two heights} *)

let (two_heights @ total) (a : item) (b : {b : item | 0Z < a.below && 0Z < b.below && a.above * b.below < b.above * a.below}) (w : height_spot) :
    {u : unit | (not (level a w) || below_it b w) && (not (level b w) || beneath a w) && (not (below_it a w) || below_it b w) && (not (beneath b w) || beneath a w)} =
  beneath_def a w; beneath_def b w; level_def a w; level_def b w; let n = w.n_ in let y = w.y_ in
  scaled n (a.above * b.below) (b.above * a.below); scaled b.below (a.above * n) (y * a.below); scaled a.below (b.above * n) (y * b.below); scaled b.below (y * a.below) (a.above * n); scaled a.below (y * b.below) (b.above * n);
  let _ : {u : unit | n * (a.above * b.below) = b.below * (a.above * n) && n * (b.above * a.below) = a.below * (b.above * n) && b.below * (y * a.below) = a.below * (y * b.below)} = () in ()
let (one_height @ total) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below && same_height a b}) (w : height_spot) : {u : unit | level a w === level b w && beneath a w === beneath b w} =
  from_under a b w; from_under b a w; before_def a b; before_def b a; not_both a w; not_both b w
let rec (began_same @ total) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below && same_height a b}) (l : {l : opened list | began_under a l}) : {u : unit | began_under b l && began b l} =
  began_under_def a l; began_under_def b l; began_def b l; match l with [] -> () | o :: rest -> (if before b o.from then reach_over a b o.from else ()); before_def b o.from; before_def o.from b; began_same a b rest
let rec (began_before @ total) (a : {a : item | 0Z < a.below}) (b : {b : item | 0Z < b.below && not (before b a)}) (l : {l : opened list | began a l}) : {u : unit | began_under b l} =
  began_def a l; began_under_def b l; match l with [] -> () | o :: rest -> (if before b o.from then reach_over b o.from a else ()); began_before a b rest

(* {1 What comes from below}  the walls of a row that ends at the height [b]. *)

let[@def] arrives (a : item) (b : item) (l : opened list) : bool = good_slab a b && good_walls false (walls_in l) a b && began_under b l
let (goes_up @ total) (y : {y : item | 0Z < y.below}) (below : {l : opened list | began y l}) (r : {r : row | r.base === y && good_slab r.base r.upto && good_walls false r.walls r.base r.upto}) :
    {u : unit | let m = meet_at y false false None below r.walls in arrives r.base r.upto m.opens && walls_in m.opens === r.walls} =
  let m = meet_at y false false None below r.walls in met_walls y false false None below r.walls; before_def r.upto r.base; began_before r.base r.upto m.opens; arrives_def r.base r.upto m.opens
(* What is known at the height at which the next row begins. *)
let (comes_in @ total) (a : item) (b : item) (below : {l : opened list | arrives a b l}) (y : {y : item | 0Z < y.below && same_height b y}) : {u : unit | fine y false None (walls_in below) && began_under y below && began y below} =
  arrives_def a b below; began_same b y below; at_heights_def a b y; before_def b y; before_def y b; let n = b.below in
  scaled n (a.above * y.below) (y.above * a.below); scaled y.below (a.above * b.below) (b.above * a.below); let _ : {u : unit | n * (a.above * y.below) = y.below * (a.above * b.below) && n * (y.above * a.below) = a.below * (y.above * b.below) && y.below * (b.above * a.below) = a.below * (b.above * y.below)} = () in
  walls_fine false None (walls_in below) a b y
let (goes_out @ total) (r : {r : row | good_slab r.base r.upto && good_walls false r.walls r.base r.upto}) : {u : unit | fine r.base false None r.walls} = at_heights_def r.base r.upto r.base; walls_fine false None r.walls r.base r.upto r.base

(* {1 Below the rows} *)

let rec (border_low @ total) (q : query) (fill : fill) (o : outline) (w : height_spot) (a : item) (y : {y : item | below_it y w}) (below : {l : opened list | arrives a y l}) (rows : row list) (upto : {t_ : item | rows_right fill o w rows y t_}) :
    {u : unit | total q w (pieces_from y below rows) = all_carried q w below} =
  pieces_from_def y below rows; rows_right_def fill o w rows y upto; arrives_def a y below; before_def y y;
  match rows with
  | [] -> comes_in a y below y; let e : wall list = [] in let m = meet_at y false false None below e in fine_def y false None e; met_low q y w false false None below e; in_all_def q w m; met_walls y false false None below e; walls_in_def m.opens; all_carried_def q w m.opens
  | r :: later ->
    row_right_def fill o w r; one_height r.base y w; comes_in a y below r.base; goes_out r; goes_up r.base below r; let m = meet_at r.base false false None below r.walls in met_low q r.base w false false None below r.walls; in_all_def q w m;
    two_heights r.base r.upto w; border_low q fill o w r.base r.upto m.opens later upto; total_and q w m.pieces (pieces_from r.upto m.opens later)

(* {1 At the rows and above them} *)

let[@def] right_at (fill : fill) (o : outline) (w : height_spot) (dx : t) (dy : t) (l : piece list) : bool =
  total Turns w l = one_if (fills fill o w) && total Net w l = 0Z && (total Inside w l = 0Z || total Touching w l = 1Z) && (total (Ends_along (dx, dy)) w l <= 1Z || 3Z <= total Ends w l)
let rec (border_told @ total) (fill : fill) (o : outline) (w : height_spot) (dx : t) (dy : t) (a : item) (y : {y : item | not (below_it y w)}) (below : {l : opened list | arrives a y l}) (rows : row list)
    (upto : {t_ : item | rows_right fill o w rows y t_ && 0Z < t_.below && (below_it t_ w || not (fills fill o w))}) : {u : unit | right_at fill o w dx dy (pieces_from y below rows)} =
  let all = pieces_from y below rows in let along = Ends_along (dx, dy) in
  pieces_from_def y below rows; rows_right_def fill o w rows y upto; arrives_def a y below; right_at_def fill o w dx dy all; before_def y y; one_in_line (walls_in below) false a y dx dy w;
  let at (h : {h : item | 0Z < h.below && level h w && fine h false None (walls_in below) && began_under h below}) (above : {l : wall list | fine h false None l && through_so w dx dy l <= 1Z}) : {u : unit | good_corner w dx dy (meet_at h false false None below above)} =
    is_east_def h w false false None below above; last_east_def w None; met_east dx dy h w false false None below above in
  match rows with
  | [] ->
    comes_in a y below y; let e : wall list = [] in let m = meet_at y false false None below e in fine_def y false None e; met_walls y false false None below e; walls_in_def m.opens; through_so_def w dx dy e; one_height y upto w;
    let none (q : query) : {u : unit | in_all q w m = total q w m.pieces} = in_all_def q w m; all_carried_def q w m.opens in none Net; none Inside; none Touching; none Ends; none along;
    let high (q : {q : query | at_or_over q y w}) : {u : unit | total q w m.pieces = 0Z} = met_high q y w false false None below e in
    at_or_over_def Turns y w; high Turns;
    if level y w then begin at y e; good_corner_def w dx dy m end
    else begin at_or_over_def Net y w; at_or_over_def Inside y w; at_or_over_def Touching y w; at_or_over_def Ends y w; at_or_over_def along y w; high Net; high Inside; high Touching; high Ends; high along end
  | r :: later ->
    let b = r.base in row_right_def fill o w r; one_height b y w; comes_in a y below b; goes_out r; goes_up b below r; let m = meet_at b false false None below r.walls in let next = pieces_from r.upto m.opens later in
    let both (q : query) : {u : unit | total q w all = total q w m.pieces + total q w next} = total_and q w m.pieces next in both Turns; both Net; both Inside; both Touching; both Ends; both along;
    let high (q : {q : query | at_or_over q b w}) : {u : unit | total q w m.pieces = 0Z && all_carried q w m.opens = by_walls q w r.walls} = met_high q b w false false None below r.walls in
    let highs (_ : {u : unit | beneath b w}) : {u : unit | total Net w m.pieces = 0Z && total Inside w m.pieces = 0Z && total Touching w m.pieces = 0Z && total Ends w m.pieces = 0Z && total along w m.pieces = 0Z
        && all_carried Net w m.opens = 0Z && all_carried Inside w m.opens = through w r.walls && all_carried Touching w m.opens = through w r.walls && all_carried Ends w m.opens = 0Z && all_carried along w m.opens = 0Z} =
      at_or_over_def Net b w; at_or_over_def Inside b w; at_or_over_def Touching b w; at_or_over_def Ends b w; at_or_over_def along b w; high Net; high Inside; high Touching; high Ends; high along;
      by_walls_def Net w r.walls; by_walls_def Inside w r.walls; by_walls_def Touching w r.walls; by_walls_def Ends w r.walls; by_walls_def along w r.walls in
    at_or_over_def Turns b w; high Turns; by_walls_def Turns w r.walls; from_base_def b r.upto w; beneath_def b w; level_def b w; beneath_def r.upto w; level_def r.upto w;
    if below_it r.upto w then begin
      let low (q : query) : {u : unit | total q w next = all_carried q w m.opens} = border_low q fill o w b r.upto m.opens later upto in low Turns; low Net; low Inside; low Touching; low Ends; low along;
      if level b w then begin
        one_in_line r.walls false b r.upto dx dy w; at b r.walls; good_corner_def w dx dy m; in_all_def Net w m; in_all_def Inside w m; in_all_def Touching w m; in_all_def Ends w m; in_all_def along w m end
      else begin highs (); in_row_def b r.upto w; one_wall r.walls false b r.upto w end end
    else begin two_heights b r.upto w; highs (); border_told fill o w dx dy b r.upto m.opens later upto; right_at_def fill o w dx dy next end

(* {1 The whole border} *)

let rec (all_below_sides @ total) (v : t) (l : side list) (w : {w : height_spot | w.y_ < lowest v l * w.n_}) : {u : unit | all_east l w} =
  all_east_def l w; lowest_is v l w; match l with [] -> () | e :: rest -> spans_def e w; all_below_sides v rest w
let rec (all_above_sides @ total) (v : t) (l : side list) (w : {w : height_spot | highest v l * w.n_ <= w.y_}) : {u : unit | all_east l w} =
  all_east_def l w; highest_is v l w; match l with [] -> () | e :: rest -> spans_def e w; all_above_sides v rest w
let (out_there @ total) (fill : fill) (o : outline) (w : {w : height_spot | all_east (all_sides o) w}) : {u : unit | not (fills fill o w)} = sees_def o West w; seen_told fill o West w; what_held_def o West w; start_is_out fill
let rec (lowest_first @ total) (v : t) (l : side list) : {u : unit | lowest v l <= v} = lowest_def v l; match l with [] -> () | e :: rest -> lowest_first v rest; least_def e.low (lowest v rest)
let rec (highest_first @ total) (v : t) (l : side list) : {u : unit | v <= highest v l} = highest_def v l; match l with [] -> () | e :: rest -> highest_first v rest; most_def e.high (highest v rest)
let (border_right @ total) (fill : fill) (o : outline) (w : height_spot) (dx : t) (dy : t) : {u : unit | right_at fill o w dx dy (border fill o)} =
  let l = all_sides o in border_def fill o; let along = Ends_along (dx, dy) in right_at_def fill o w dx dy (border fill o);
  match l with
  | [] -> all_east_def l w; out_there fill o w; total_def Turns w []; total_def Net w []; total_def Inside w []; total_def Touching w []; total_def Ends w []; total_def along w []
  | e :: rest ->
    let bottom = lowest e.low rest in let top = highest e.high rest in let u = strip_height (passing bottom top l) bottom top in let rows = all_rows fill l u bottom top in
    (* The lowest side has a height, so the outline has one. *)
    sides_right o; right_sides_def l; right_side_def e; lowest_first e.low rest; highest_first e.high rest; height_above_0 (passing bottom top l) bottom top;
    all_rows_told fill o w u bottom top; let y = height bottom 1Z in let k = strips_end u bottom top in let upto = height k 1Z in height_def bottom 1Z; height_def k 1Z;
    let a = height (bottom - 1Z) 1Z in height_def (bottom - 1Z) 1Z; arrives_def a y []; walls_in_def []; good_walls_def false [] a y; began_under_def y [];
    beneath_def y w; level_def y w; beneath_def upto w; level_def upto w; all_east_def l w; spans_def e w; scaled w.n_ bottom e.low; scaled w.n_ e.high top;
    if below_it y w then begin
      all_below_sides e.low rest w; out_there fill o w; let zero (q : query) : {u : unit | total q w (pieces_from y [] rows) = 0Z} = border_low q fill o w a y [] rows upto; all_carried_def q w [] in
      zero Turns; zero Net; zero Inside; zero Touching; zero Ends; zero along end
    else begin
      (if below_it upto w then () else begin scaled w.n_ top k; all_above_sides e.high rest w; out_there fill o w end);
      border_told fill o w dx dy a y [] rows upto end

(* {1 No piece is a point} *)

let[@def] sound_piece (p : piece) : bool =
  match p with Slanted (o, y) -> 0Z < o.wall.along.rise && 0Z < o.from.below && 0Z < y.below && not (before y o.from) | Level (y, e, f) -> 0Z < y.below && 0Z < e.rise && 0Z < f.rise && (is_west e f y || is_west f e y)
let[@def] rec sound_pieces (l : piece list) : bool = match l with [] -> true | p :: rest -> sound_piece p && sound_pieces rest
let (across_sound @ total) (y : {y : item | 0Z < y.below}) (up : bool) (down : bool) (last : side option) (e : {e : side | 0Z < e.rise && not_east_at y last e}) (more : {l : piece list | sound_pieces l}) : {u : unit | sound_pieces (across y up down last e more)} =
  across_def y up down last e more; not_east_at_def y last e; sound_pieces_def (across y up down last e more); match last with None -> () | Some f -> sound_piece_def (Level (y, e, f)); sound_piece_def (Level (y, f, e))
let rec (meet_sound @ total) (y : {y : item | 0Z < y.below}) (up : bool) (down : bool) (last : side option) (below : {l : opened list | began_under y l && fine y down last (walls_in l)}) (above : {l : wall list | fine y up last l}) :
    {u : unit | sound_pieces (meet_at y up down last below above).pieces} =
  let m = meet_at y up down last below above in
  meet_at_def y up down last below above; amount_below_def below; amount_above_def above; below_up below; above_up above;
  let ins = walls_in below in walls_in_def below; fine_def y down last ins; fine_def y up last above; began_under_def y below; sound_pieces_def m.pieces;
  match below with
  | [] ->
    (match above with
     | [] -> ()
     | v :: above_later -> above_up above_later; let s = Some v.along in fine_def y down s ins; let r = meet_at y v.north down s below above_later in meet_sound y v.north down s below above_later; across_sound y up down last v.along r.pieces)
  | o :: below_later ->
    below_up below_later; let e = o.wall.along in let k = walls_in below_later in
    let ends (r : {r : met | sound_pieces r.pieces}) : {u : unit | sound_pieces (across y up down last e (Slanted (o, y) :: r.pieces))} = let l = Slanted (o, y) :: r.pieces in sound_pieces_def l; sound_piece_def (Slanted (o, y)); across_sound y up down last e l in
    (match above with
     | [] -> let s = Some e in fine_def y up s above; meet_sound y up o.wall.north s below_later above; ends (meet_at y up o.wall.north s below_later above)
     | v :: above_later ->
       above_up above_later; let s = Some v.along in
       if goes_on y up down last o below_later v above_later then begin
         goes_on_def y up down last o below_later v above_later; next_below_def v.along below_later y;
         walls_in_def below_later; fine_def y o.wall.north (Some e) k; fine_def y o.wall.north s k;
         (match below_later with [] -> () | o2 :: _ -> not_east_at_def y s o2.wall.along; is_west_def v.along o2.wall.along y; is_west_def o2.wall.along v.along y);
         meet_sound y v.north o.wall.north s below_later above_later end
       else if is_west e v.along y then begin
         fine_def y down s ins; not_east_at_def y s e; is_west_def v.along e y; is_west_def e v.along y;
         let r = meet_at y v.north down s below above_later in meet_sound y v.north down s below above_later; across_sound y up down last v.along r.pieces end
       else begin let s = Some e in fine_def y up s above; not_east_at_def y s v.along; meet_sound y up o.wall.north s below_later above; ends (meet_at y up o.wall.north s below_later above) end)
[@@decreases amount_below below + amount_above above]
let rec (sound_and @ total) (l : {l : piece list | sound_pieces l}) (more : {l : piece list | sound_pieces l}) : {u : unit | sound_pieces (pieces_and l more)} = pieces_and_def l more; sound_pieces_def l; sound_pieces_def (pieces_and l more); match l with [] -> () | _ :: rest -> sound_and rest more
let rec (from_sound @ total) (fill : fill) (o : outline) (w : height_spot) (a : item) (y : item) (below : {l : opened list | arrives a y l}) (rows : row list) (upto : {t_ : item | rows_right fill o w rows y t_}) : {u : unit | sound_pieces (pieces_from y below rows)} =
  pieces_from_def y below rows; rows_right_def fill o w rows y upto; arrives_def a y below; before_def y y;
  match rows with
  | [] -> comes_in a y below y; fine_def y false None []; meet_sound y false false None below []
  | r :: later ->
    row_right_def fill o w r; comes_in a y below r.base; goes_out r; goes_up r.base below r; let m = meet_at r.base false false None below r.walls in meet_sound r.base false false None below r.walls;
    from_sound fill o w r.base r.upto m.opens later upto; sound_and m.pieces (pieces_from r.upto m.opens later)
let (border_sound @ total) (fill : fill) (o : outline) : {u : unit | sound_pieces (border fill o)} =
  let l = all_sides o in border_def fill o; sound_pieces_def []; let w = { x_ = 0Z; y_ = 0Z; n_ = 1Z } in
  match l with
  | [] -> ()
  | e :: rest ->
    let bottom = lowest e.low rest in let top = highest e.high rest in let u = strip_height (passing bottom top l) bottom top in let rows = all_rows fill l u bottom top in
    sides_right o; right_sides_def l; right_side_def e; lowest_first e.low rest; highest_first e.high rest; height_above_0 (passing bottom top l) bottom top;
    all_rows_told fill o w u bottom top; let y = height bottom 1Z in let upto = height (strips_end u bottom top) 1Z in height_def bottom 1Z; height_def (strips_end u bottom top) 1Z;
    let a = height (bottom - 1Z) 1Z in height_def (bottom - 1Z) 1Z; arrives_def a y []; walls_in_def []; good_walls_def false [] a y; began_under_def y []; from_sound fill o w a y [] rows upto
