(* A free square that has a given point: one is found, or there is none. A square has the side [s] and its south-west corner at (a / n, b / n). An edge has
   no point in common with it exactly when one of six lines parts them, so the squares without an edge are those whose corner is on the right side of one of
   six lines for each edge. *)
open Bigint
open Land_spec
open Half_planes

(* {1 The six lines of an edge}  The square is wholly to the east of the edge, to the west, to the north, to the south, to the left of its line, or to the
   right of it. *)

let[@def transparent] line (p : t) (q : t) (r : t) : line = { p; q; r; strict = true }
let[@def] east (e : edge) : line = line 1Z 0Z (0Z - most e.a.x e.b.x)
let[@def] west (s : t) (e : edge) : line = line (-1Z) 0Z (least e.a.x e.b.x - s)
let[@def] north (e : edge) : line = line 0Z 1Z (0Z - most e.a.y e.b.y)
let[@def] south (s : t) (e : edge) : line = line 0Z (-1Z) (least e.a.y e.b.y - s)
(* dx (y - a.y) - dy (x - a.x) at the corner of the square where it is least, and where it is most. *)
let[@def] to_left (s : t) (e : edge) : line =
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  line (0Z - dy) dx (dy * (if 0Z < dy then e.a.x - s else e.a.x) - dx * (if dx < 0Z then e.a.y - s else e.a.y))
let[@def] to_right (s : t) (e : edge) : line =
  let dx = e.b.x - e.a.x in let dy = e.b.y - e.a.y in
  line dy (0Z - dx) (dx * (if 0Z < dx then e.a.y - s else e.a.y) - dy * (if dy < 0Z then e.a.x - s else e.a.x))
let[@def] misses (s : t) (e : edge) (w : spot) : bool =
  holds (east e) w || holds (west s e) w || holds (north e) w || holds (south s e) w || holds (to_left s e) w || holds (to_right s e) w

(* {1 The search}  [c] are lines that the corner has to be on the right side of. When the corner that is found has an edge in its square, the other corners
   are tried in six groups that have no corner in common, one for each line of this edge. *)

let[@def] other (l : line) : line = { p = 0Z - l.p; q = 0Z - l.q; r = 0Z - l.r; strict = not l.strict }
let[@def] rec count (l : edge list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + count rest
let rec (count_up @ total) (l : edge list) : {o : unit | 0Z <= count l} = count_def l; match l with [] -> () | _ :: rest -> count_up rest
(* An edge that the square has a point in common with, and all others. *)
type hit = { edge_ : edge; others : edge list }
let[@def] rec first_hit (s : t) (l : edge list) (w : spot) : hit option =
  match l with
  | [] -> None
  | e :: rest -> if misses s e w then (match first_hit s rest w with None -> None | Some h -> Some { h with others = e :: h.others }) else Some { edge_ = e; others = rest }
let rec (fewer @ total) (s : t) (l : edge list) (w : spot) : {o : unit | match first_hit s l w with None -> true | Some h -> count l = 1Z + count h.others} =
  first_hit_def s l w; count_def l; match l with [] -> () | e :: rest -> fewer s rest w; (match first_hit s l w with None -> () | Some h -> count_def h.others)
let[@def] rec search (s : t) (c : line list) (l : edge list) : spot option =
  match solve c with
  | None -> None
  | Some w ->
    ghost_ (fewer s l w; count_up l);
    (match first_hit s l w with
     | None -> Some w
     | Some h ->
       ghost_ (count_up h.others);
       let l = h.others in let e = h.edge_ in
       let a1 = east e in
       (match search s (a1 :: c) l with Some w -> Some w | None ->
         let c = other a1 :: c in let a2 = west s e in
         (match search s (a2 :: c) l with Some w -> Some w | None ->
           let c = other a2 :: c in let a3 = north e in
           (match search s (a3 :: c) l with Some w -> Some w | None ->
             let c = other a3 :: c in let a4 = south s e in
             (match search s (a4 :: c) l with Some w -> Some w | None ->
               let c = other a4 :: c in
               (match search s (to_left s e :: c) l with Some w -> Some w | None -> search s (to_right s e :: c) l))))))
[@@decreases count l]

(* {1 What is found, and what it means that nothing is} *)

let[@def] rec misses_all (s : t) (l : edge list) (w : spot) : bool = match l with [] -> true | e :: rest -> misses s e w && misses_all s rest w
let rec (hit_is @ total) (s : t) (l : edge list) (w : spot) (z : spot) :
    {o : unit | match first_hit s l w with None -> misses_all s l w | Some h -> not (misses s h.edge_ w) && misses_all s l z === (misses s h.edge_ z && misses_all s h.others z)} =
  first_hit_def s l w; misses_all_def s l w; misses_all_def s l z;
  match l with [] -> () | e :: rest -> hit_is s rest w z; (match first_hit s l w with None -> () | Some h -> misses_all_def s h.others z)
let (other_is @ total) (l : line) (w : spot) : {o : unit | holds (other l) w === not (holds l w)} =
  other_def l; holds_def l w; holds_def (other l) w;
  let _ : {o : unit | (0Z - l.p) * w.a + (0Z - l.q) * w.b + (0Z - l.r) * w.n = 0Z - (l.p * w.a + l.q * w.b + l.r * w.n)} = () in ()

(* [found] says what the corner is that is found, and [none_found] that when none is, every corner on the right side of [c] has an edge in its square. *)
let rec (found @ total) (s : t) (c : line list) (l : edge list) : {o : unit | match search s c l with None -> true | Some w -> 0Z < w.n && all_hold c w && misses_all s l w} =
  search_def s c l; solved c;
  match solve c with
  | None -> ()
  | Some w ->
    fewer s l w; count_up l; hit_is s l w w;
    (match first_hit s l w with
     | None -> ()
     | Some h ->
       count_up h.others; let r = h.others in let e = h.edge_ in
       let say (a : line) (c' : line list) : {o : unit | match search s (a :: c') r with None -> true | Some w -> 0Z < w.n && holds a w && all_hold c' w && misses_all s r w} =
         found s (a :: c') r; (match search s (a :: c') r with None -> () | Some w -> all_hold_def (a :: c') w) in
       (match search s c l with None -> () | Some z -> hit_is s l w z; misses_def s e z);
       let a1 = east e in say a1 c;
       let c1 = other a1 :: c in let a2 = west s e in say a2 c1;
       let c2 = other a2 :: c1 in let a3 = north e in say a3 c2;
       let c3 = other a3 :: c2 in let a4 = south s e in say a4 c3;
       let c4 = other a4 :: c3 in say (to_left s e) c4; say (to_right s e) c4;
       (match search s c l with None -> () | Some z -> all_hold_def c1 z; all_hold_def c2 z; all_hold_def c3 z; all_hold_def c4 z))
[@@decreases count l]
let rec (none_found @ total) (s : t) (c : line list) (l : {l : edge list | match search s c l with None -> true | Some _ -> false}) (z : {z : spot | 0Z < z.n && all_hold c z}) : {o : unit | not (misses_all s l z)} =
  search_def s c l;
  match solve c with
  | None -> none_solved c z
  | Some w ->
    fewer s l w; count_up l; hit_is s l w z;
    (match first_hit s l w with
     | None -> ()
     | Some h ->
       count_up h.others; let r = h.others in let e = h.edge_ in
       if misses s e z then begin
         misses_def s e z;
         let a1 = east e in let c1 = other a1 :: c in let a2 = west s e in let c2 = other a2 :: c1 in let a3 = north e in let c3 = other a3 :: c2 in let a4 = south s e in let c4 = other a4 :: c3 in
         other_is a1 z; other_is a2 z; other_is a3 z; other_is a4 z;
         all_hold_def c1 z; all_hold_def c2 z; all_hold_def c3 z; all_hold_def c4 z;
         all_hold_def (a1 :: c) z; all_hold_def (a2 :: c1) z; all_hold_def (a3 :: c2) z; all_hold_def (a4 :: c3) z; all_hold_def (to_left s e :: c4) z; all_hold_def (to_right s e :: c4) z;
         if holds a1 z then none_found s (a1 :: c) r z else if holds a2 z then none_found s (a2 :: c1) r z else if holds a3 z then none_found s (a3 :: c2) r z
         else if holds a4 z then none_found s (a4 :: c3) r z else if holds (to_left s e) z then none_found s (to_left s e :: c4) r z else none_found s (to_right s e :: c4) r z
       end else ())
[@@decreases count l]
