(* Whether outlines meet, quickly: what is not near the frame of the other one is left out. *)
open Bigint
open Shape_spec
open Cell_spec
open Meet_spec
open Point_laws
open Sort_laws
open Frame_laws
open Area_laws

(* An outline with its edges and its frame, which are worked out once. *)
type ready = { of_o : outline; edges : edge list; frame : box option }
let[@def] is_ready (r : ready) : bool @ ghost = ghost_ (r.edges === all_edges r.of_o && (match r.frame with None -> r.edges === [] | Some f -> frames_all f r.edges))
let (make_ready @ total) (o : outline) : {r : ready | is_ready r && r.of_o === o} = let edges = all_edges o in let r = { of_o = o; edges; frame = frame_of edges } in ghost_ (is_ready_def r); r

(* {1 With [touch]} *)

let[@def] close_to (f : box) (e : edge) : bool =
  least e.a.x e.b.x <= f.east && f.west <= most e.a.x e.b.x && least e.a.y e.b.y <= f.north && f.south <= most e.a.y e.b.y
let[@def] rec close_ones (f : box) (l : edge list) : edge list = match l with [] -> [] | e :: rest -> if close_to f e then e :: close_ones f rest else close_ones f rest
let (sides_apart @ total) (f : box) (e : {e : edge | not (close_to f e)}) (g : {g : edge | frames f g}) : {u : unit | not (share_point e g) && not (share_point g e)} =
  close_to_def f e; share_point_def e g; share_point_def g e; frames_def f g; least_def g.a.x g.b.x; most_def g.a.x g.b.x; least_def g.a.y g.b.y; most_def g.a.y g.b.y
let rec (none_met @ total) (f : box) (e : {e : edge | not (close_to f e)}) (l : {l : edge list | frames_all f l}) : {u : unit | not (meets_one e l)} =
  meets_one_def e l; frames_all_def f l; match l with [] -> () | g :: rest -> sides_apart f e g; none_met f e rest
let rec (first_close @ total) (f : box) (k : edge list) (l : {l : edge list | frames_all f l}) : {u : unit | edges_meet (close_ones f k) l === edges_meet k l} =
  close_ones_def f k; edges_meet_def k l; edges_meet_def (close_ones f k) l; match k with [] -> () | e :: rest -> first_close f rest l; if close_to f e then () else none_met f e l
let rec (one_edge_close @ total) (f : box) (e : {e : edge | frames f e}) (l : edge list) : {u : unit | meets_one e (close_ones f l) === meets_one e l} =
  close_ones_def f l; meets_one_def e l; meets_one_def e (close_ones f l); match l with [] -> () | g :: rest -> one_edge_close f e rest; if close_to f g then () else sides_apart f g e
let rec (second_close @ total) (f : box) (k : {k : edge list | frames_all f k}) (l : edge list) : {u : unit | edges_meet k (close_ones f l) === edges_meet k l} =
  edges_meet_def k l; edges_meet_def k (close_ones f l); frames_all_def f k; match k with [] -> () | e :: rest -> one_edge_close f e l; second_close f rest l
let rec (still_framed @ total) (f : box) (g : box) (k : {k : edge list | frames_all f k}) : {u : unit | frames_all f (close_ones g k)} =
  close_ones_def g k; frames_all_def f k; frames_all_def f (close_ones g k); match k with [] -> () | _ :: rest -> still_framed f g rest
let rec (corners_close @ total) (f : box) (k : edge list) (o : {o : outline | frames_all f (all_edges o)}) : {u : unit | corner_in (close_ones f k) o === corner_in k o} =
  close_ones_def f k; corner_in_def k o; corner_in_def (close_ones f k) o;
  match k with [] -> () | e :: rest -> corners_close f rest o; if close_to f e then () else begin close_to_def f e; least_def e.a.x e.b.x; most_def e.a.x e.b.x; least_def e.a.y e.b.y; most_def e.a.y e.b.y; if belongs o e.a.x e.a.y then belongs_in_frame o f e.a.x e.a.y else () end
let rec (no_edges @ total) (k : edge list) (o : {o : outline | all_edges o === []}) : {u : unit | not (edges_meet k []) && not (corner_in k o)} =
  edges_meet_def k []; corner_in_def k o; match k with [] -> () | e :: rest -> meets_one_def e []; nothing_there o e.a.x e.a.y; no_edges rest o
let (quick_touches @ total) (r : {r : ready | is_ready r}) (s : {s : ready | is_ready s}) : {b : bool | b === touches r.of_o s.of_o} =
  ghost_ (is_ready_def r; is_ready_def s; touches_def r.of_o s.of_o);
  match r.frame, s.frame with
  | Some f, Some g ->
    let k = close_ones g r.edges in let l = close_ones f s.edges in
    ghost_ (first_close g r.edges s.edges; still_framed f g r.edges; second_close f k s.edges; corners_close g r.edges s.of_o; corners_close f s.edges r.of_o);
    edges_meet k l || corner_in k s.of_o || corner_in l r.of_o
  | None, _ -> ghost_ (no_edges s.edges r.of_o; edges_meet_def [] s.edges; corner_in_def [] s.of_o); false
  | _, None -> ghost_ (no_edges r.edges s.of_o; corner_in_def [] r.of_o); false

(* {1 With [area]}  Frames that are apart, or have only a side in common, have no point in both. *)

(* A frame that is empty: its west side is east of its east side. It frames a list without edges. *)
let[@def] empty (u : unit) : box = { west = 1Z; east = 0Z; south = 0Z; north = 0Z }
let (not_in_empty @ total) (o : {o : outline | all_edges o === []}) (w : height_spot) : {u : unit | not (Parity_laws.outline_at w.n_ o w.x_ w.y_)} =
  let f = empty () in empty_def (); frames_all_def f []; if Parity_laws.outline_at w.n_ o w.x_ w.y_ then in_frame o f w else ()
let (quick_share @ total) (r : {r : ready | is_ready r}) (s : {s : ready | is_ready s}) : {b : bool | b === share_area r.of_o s.of_o} =
  let o = r.of_o in let p = s.of_o in ghost_ (is_ready_def r; is_ready_def s);
  match r.frame, s.frame with
  | Some f, Some g ->
    if f.west < g.east && g.west < f.east && f.south < g.north && g.south < f.north then share_area o p
    else begin
      ghost_ (if share_area o p then begin
        let w = (shared_told o p).at_spot in In_laws.outline_in w o; In_laws.outline_in w p; in_frame o f w; in_frame p g w; let n = w.n_ in
        scaled n g.east f.west; scaled n f.east g.west; scaled n g.north f.south; scaled n f.north g.south end else ()); false end
  | _ ->
    ghost_ (if share_area o p then begin
      let w = (shared_told o p).at_spot in In_laws.outline_in w o; In_laws.outline_in w p;
      (match r.frame with None -> not_in_empty o w | Some _ -> not_in_empty p w) end else ()); false
let (quick_meets @ total) (how : meet) (r : {r : ready | is_ready r}) (s : {s : ready | is_ready s}) : {b : bool | b === meets how r.of_o s.of_o} =
  ghost_ (meets_def how r.of_o s.of_o); match how with Touch -> quick_touches r s | Area -> quick_share r s
