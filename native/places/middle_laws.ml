(* The two statements of section 7 say the same. *)
open Form_spec
open Shapes_plain
open Middle_plain
open Level_laws
open Sort_laws
open Piece_laws
module A = Area_spec
module S = Shape_spec
module T = Middle_spec
module P = Plain_shapes

(* {1 Widths} *)

let[@def] sound_piece (p : piece) : bool = real p.west && real p.east && is_more p.east p.west
let (width_told @ total) (p : {p : piece | real p.west && real p.east}) : {u : unit | real (width p) && Bigint.( < ) 0Z (width p).A.n = is_more p.east p.west} =
  width_def p; real_def p.west; real_def p.east; real_def (width p); order_told p.east p.west
(* With one end the same, the widths are the same exactly when the other ends are. *)
let (east_told @ total) (wn : Bigint.t) (wd : {d : Bigint.t | Bigint.( < ) 0Z d}) (en : Bigint.t) (ed : {d : Bigint.t | Bigint.( < ) 0Z d}) (vn : Bigint.t) (vd : {d : Bigint.t | Bigint.( < ) 0Z d && Bigint.mul vn wd = Bigint.mul wn d}) (fn : Bigint.t) (fd : {d : Bigint.t | Bigint.( < ) 0Z d}) :
    {u : unit | let m = Bigint.mul in let s = Bigint.sub in (m (s (m fn vd) (m vn fd)) (m wd ed) = m (s (m en wd) (m wn ed)) (m vd fd)) = (m fn ed = m en fd)} =
  let m = Bigint.mul in let s = Bigint.sub in let k = m wd vd in
  let _ : {u : unit | m (s (m fn vd) (m vn fd)) (m wd ed) = s (m k (m fn ed)) (m (m vn wd) (m fd ed)) && m (s (m en wd) (m wn ed)) (m vd fd) = s (m k (m en fd)) (m (m wn vd) (m fd ed)) && Bigint.( < ) 0Z k} = () in
  let cancel (k : {k : Bigint.t | Bigint.( < ) 0Z k}) (x : Bigint.t) (y : Bigint.t) : {u : unit | (m k x = m k y) = (x = y)} = () in cancel k (m fn ed) (m en fd)
let (width_same @ total) (p : {p : piece | real p.west && real p.east}) (q : {q : piece | real q.west && real q.east && same p.west q.west}) : {u : unit | same (width p) (width q) = same p.east q.east} =
  width_def p; width_def q; real_def p.west; real_def p.east; real_def q.west; real_def q.east; order_told p.west q.west; order_told (width p) (width q); order_told p.east q.east;
  east_told p.west.A.n p.west.A.d p.east.A.n p.east.A.d q.west.A.n q.west.A.d q.east.A.n q.east.A.d

(* {1 Choosing} *)

let[@def] sturdy (p : piece option) : bool = match p with None -> true | Some p -> sound_piece p
let[@def] alike (p : piece option) (q : piece option) : bool =
  match p with None -> (match q with None -> true | Some _ -> false) | Some p -> (match q with None -> false | Some q -> same p.west q.west && same p.east q.east && p.twice = q.twice)
let (widths @ total) (p : {p : piece | sound_piece p}) (q : {p : piece | sound_piece p}) (r : {p : piece | sound_piece p}) : {u : unit | real (width p) && real (width q) && real (width r)} =
  sound_piece_def p; sound_piece_def q; sound_piece_def r; width_told p; width_told q; width_told r
let (three_parts @ total) (p : {p : piece option | sturdy p}) (q : {p : piece option | sturdy p}) (r : {p : piece option | sturdy p}) : {u : unit | of_parts (of_parts p q) r === of_parts p (of_parts q r) && sturdy (of_parts p q)} =
  sturdy_def p; sturdy_def q; sturdy_def r; of_parts_def p q; of_parts_def q r; of_parts_def p (of_parts q r); of_parts_def (of_parts p q) r; sturdy_def (of_parts p q); of_parts_def None r;
  match p with None -> () | Some a -> (match q with None -> () | Some b -> (match r with None -> () | Some c -> widths a b c; three_ways (width a) (width b) (width c)))
let (alike_parts @ total) (p : {p : piece option | sturdy p}) (p' : {q : piece option | sturdy q && alike p q}) (q : {p : piece option | sturdy p}) (q' : {r : piece option | sturdy r && alike q r}) : {u : unit | alike (of_parts p q) (of_parts p' q')} =
  sturdy_def p; sturdy_def p'; sturdy_def q; sturdy_def q'; alike_def p p'; alike_def q q'; of_parts_def p q; of_parts_def p' q'; alike_def (of_parts p q) (of_parts p' q');
  let equal (a : {p : piece | sound_piece p}) (b : {b : piece | sound_piece b && same a.west b.west && same a.east b.east}) : {u : unit | real (width a) && real (width b) && same (width a) (width b)} = widths a b b; sound_piece_def a; sound_piece_def b; width_same a b in
  match p with None -> () | Some a -> (match p' with None -> () | Some a' -> (match q with None -> () | Some b -> (match q' with None -> () | Some b' ->
    equal a a'; equal b b'; alike_order (width a) (width a') (width b); alike_order (width b) (width b') (width a'))))

(* {1 The pieces of a sorted list} *)

(* What has no width is not wider than what has one. *)
let (no_width @ total) (a : {f : A.fraction | real f}) (b : {f : A.fraction | real f && Bigint.( < ) 0Z f.A.n}) : {u : unit | not (is_more a b) || Bigint.( < ) 0Z a.A.n} = real_def a; real_def b; order_told a b

let[@def] rec by_pairs (at : Bigint.t) (l : A.place list) : piece option =
  match l with [] -> None | x :: later -> (match later with [] -> None | y :: rest -> of_parts (if is_more (cut y) (cut x) then Some { west = cut x; east = cut y; twice = at } else None) (by_pairs at rest))
let[@def] seen (p : T.piece) : piece = { west = cut p.T.west; east = cut p.T.east; twice = p.T.at }
let[@def] seen_one (p : T.piece option) : piece option = match p with None -> None | Some p -> Some (seen p)
let (seen_told @ total) (p : T.piece) : {u : unit | let w = width (seen p) in w.A.n = T.wide_above p && w.A.d = T.wide_below p} = seen_def p; cut_def p.T.west; cut_def p.T.east; width_def (seen p); T.wide_above_def p; T.wide_below_def p
let rec (pairs_sound @ total) (at : Bigint.t) (l : {l : A.place list | fine l}) : {u : unit | sturdy (by_pairs at l)} =
  by_pairs_def at l; fine_def l; sturdy_def None;
  match l with [] -> () | x :: later -> fine_def later; (match later with [] -> () | y :: rest ->
    pairs_sound at rest; let p = { west = cut x; east = cut y; twice = at } in sound_piece_def p; let o = if is_more (cut y) (cut x) then Some p else None in sturdy_def o; three_parts o (by_pairs at rest) None)
let rec (widest_told @ total) (at : Bigint.t) (l : {l : A.place list | fine l}) (s : {s : T.piece option | sturdy (seen_one s)}) : {u : unit | seen_one (T.widest at l s) === of_parts (seen_one s) (by_pairs at l) && sturdy (seen_one (T.widest at l s))} =
  T.widest_def at l s; by_pairs_def at l; fine_def l; let v = seen_one s in of_parts_def v None; sturdy_def None;
  match l with
  | [] -> ()
  | x :: later ->
    fine_def later;
    (match later with
     | [] -> ()
     | y :: rest ->
       let p = { T.west = x; east = y; at } in let w = seen p in seen_def p; seen_told p; T.takes_def p s; seen_one_def s; seen_one_def (Some p); width_told w; sound_piece_def w; let o = if is_more (cut y) (cut x) then Some w else None in sturdy_def o; of_parts_def v o; sturdy_def v;
       (match s with None -> () | Some q -> seen_told q; T.wider_def p q; is_more_def (width w) (width (seen q)); sound_piece_def (seen q); widths (seen q) (seen q) (seen q); width_told (seen q); real_def (width w); real_def (width (seen q));
         no_width (width w) (width (seen q)));
       let n = if T.takes p s then Some p else s in three_parts v o None; pairs_sound at rest; three_parts v o (by_pairs at rest); widest_told at rest n)

let rec (amid_from @ total) (x : {x : A.fraction | real x}) (w : {w : A.fraction | real w}) (l : {l : A.place list | fine l && from x l && amid w (cuts l)}) : {u : unit | not (is_more x w)} =
  fine_def l; from_def x l; cuts_def l; amid_def w (cuts l); match l with [] -> () | z :: later -> three_ways x w (cut z); if same w (cut z) then () else amid_from x w later
let (same_width @ total) (p : {p : piece | sound_piece p}) (q : {q : piece | sound_piece q && same p.west q.west && same p.east q.east}) : {u : unit | same (width p) (width q)} = sound_piece_def p; sound_piece_def q; width_same p q
let[@def] some_pair_in (p : piece option) (at : Bigint.t) (l : A.place list) : bool = match p with None -> true | Some p -> sound_piece p && pair_in p.west p.east l && p.twice = at
let rec (pairs_in @ total) (at : Bigint.t) (l : {l : A.place list | fine l}) : {u : unit | some_pair_in (by_pairs at l) at l} =
  by_pairs_def at l; fine_def l; some_pair_in_def (by_pairs at l) at l;
  match l with [] -> () | x :: later -> fine_def later; (match later with [] -> () | y :: rest ->
    pairs_in at rest; let b = by_pairs at rest in some_pair_in_def b at rest; let p = { west = cut x; east = cut y; twice = at } in sound_piece_def p; three_ways (cut x) (cut x) (cut y); three_ways (cut y) (cut y) (cut x); pair_in_def (cut x) (cut y) l;
    let o = if is_more (cut y) (cut x) then Some p else None in of_parts_def o b; (match b with None -> () | Some q -> pair_in_def q.west q.east l))
(* No pair is better than the one that is taken: none is wider, and none as wide is in the west of it. *)
let rec (pairs_best @ total) (at : Bigint.t) (l : {l : A.place list | fine l && ordered l}) (q : {q : piece | sound_piece q && pair_in q.west q.east l}) :
    {u : unit | match by_pairs at l with None -> false | Some p -> not (is_more (width q) (width p)) && (not (same (width q) (width p)) || not (is_more p.west q.west))} =
  by_pairs_def at l; fine_def l; ordered_def l; pair_in_def q.west q.east l; sound_piece_def q;
  match l with [] -> () | x :: later -> fine_def later; ordered_def later; from_def (cut x) later; (match later with [] -> () | y :: rest ->
    pairs_sound at rest; pairs_in at rest; let b = by_pairs at rest in some_pair_in_def b at rest; sturdy_def b;
    let p = { west = cut x; east = cut y; twice = at } in sound_piece_def p; let o = if is_more (cut y) (cut x) then Some p else None in of_parts_def o b; three_ways (cut x) (cut y) q.west;
    (if pair_in q.west q.east rest then begin pairs_best at rest q; pair_told q.west q.east rest; amid_from (cut x) q.west rest end else begin same_width q p end);
    (match b with None -> (if is_more (cut y) (cut x) then begin widths p p q; three_ways (width p) (width p) (width q) end else ()) | Some r -> if is_more (cut y) (cut x) then begin widths p q r; three_ways (width p) (width q) (width r) end else ()))

(* {1 The pieces that are known by counting} *)

let[@def] sound_in (p : piece option) (at : Bigint.t) (c : A.fraction list) : bool = match p with None -> true | Some p -> real p.west && real p.east && amid p.west c && amid p.east c && is_piece c p.west p.east && p.twice = at
let[@def] rec all_real (l : A.fraction list) : bool = match l with [] -> true | x :: later -> real x && all_real later
let (chosen_sound @ total) (p : piece option) (q : piece option) (at : Bigint.t) (c : A.fraction list) : {u : unit | not (sound_in p at c && sound_in q at c) || sound_in (in_part p q) at c} = in_part_def p q; sound_in_def p at c; sound_in_def q at c; sound_in_def (in_part p q) at c
(* [amid] for the crossings that are gone through: they are some of [c]. *)
let rec (west_sound @ total) (at : Bigint.t) (c : A.fraction list) (w : {w : A.fraction | real w && amid w c}) (l : {l : A.fraction list | all_real l}) (fact : ((x : {x : A.fraction | amid x l}) -> {u : unit | amid x c})) : {u : unit | sound_in (from_west at c w l) at c} =
  from_west_def at c w l; all_real_def l; sound_in_def None at c;
  match l with [] -> () | e :: later ->
    three_ways e e e; amid_def e l; fact e; west_sound at c w later (fun x -> amid_def x l; fact x); let o = if is_piece c w e then Some { west = w; east = e; twice = at } else None in sound_in_def o at c; chosen_sound o (from_west at c w later) at c
let rec (best_sound @ total) (at : Bigint.t) (c : {c : A.fraction list | all_real c}) (l : {l : A.fraction list | all_real l}) (fact : ((x : {x : A.fraction | amid x l}) -> {u : unit | amid x c})) : {u : unit | sound_in (best_piece at c l) at c} =
  best_piece_def at c l; all_real_def l; sound_in_def None at c;
  match l with [] -> () | w :: later -> three_ways w w w; amid_def w l; fact w; west_sound at c w c (fun x -> ()); best_sound at c later (fun x -> amid_def x l; fact x); chosen_sound (from_west at c w c) (best_piece at c later) at c

(* [p] is there and [q] does not go before it. *)
let[@def] stays (p : piece option) (q : piece) : bool = match p with None -> false | Some p -> not (goes_before q p)
let (order_of_pieces @ total) (a : {p : piece | sound_piece p}) (b : {p : piece | sound_piece p}) (c : {p : piece | sound_piece p}) : {u : unit | goes_before b a || goes_before c b || not (goes_before c a)} =
  goes_before_def b a; goes_before_def c b; goes_before_def c a; widths a b c; three_ways (width a) (width b) (width c); sound_piece_def a; sound_piece_def b; sound_piece_def c; three_ways a.west b.west c.west
let (chosen_stays @ total) (p : {p : piece option | sturdy p}) (q : {p : piece option | sturdy p}) (x : {p : piece | sound_piece p}) : {u : unit | not (stays p x || stays q x) || stays (in_part p q) x} =
  in_part_def p q; stays_def p x; stays_def q x; stays_def (in_part p q) x; sturdy_def p; sturdy_def q;
  match p with None -> () | Some a -> (match q with None -> () | Some b -> order_of_pieces a b x; order_of_pieces b a x; goes_before_def a b; goes_before_def b a; widths a b b; three_ways (width a) (width b) (width b); sound_piece_def a; sound_piece_def b; three_ways a.west b.west b.west)
let (sturdy_in @ total) (p : piece option) (at : Bigint.t) (c : {c : A.fraction list | sound_in p at c}) : {u : unit | sturdy p} = sound_in_def p at c; sturdy_def p; match p with None -> () | Some p -> is_piece_def c p.west p.east; sound_piece_def p
let (piece_alike @ total) (w : {w : A.fraction | real w}) (w' : {x : A.fraction | real x && same w x}) (e : {e : A.fraction | real e}) (e' : {x : A.fraction | real x && same e x}) (c : {c : A.fraction list | all_real c}) : {u : unit | is_piece c w e = is_piece c w' e'} =
  is_piece_def c w e; is_piece_def c w' e'; alike_order w w' e; alike_order e e' w';
  let rec (same_counts @ total) (l : {l : A.fraction list | all_real l}) : {u : unit | up_to w l = up_to w' l && some_between w e l = some_between w' e' l} =
    all_real_def l; up_to_def w l; up_to_def w' l; some_between_def w e l; some_between_def w' e' l; match l with [] -> () | y :: later -> alike_order w w' y; alike_order e e' y; same_counts later in same_counts c
let (before_alike @ total) (q : {p : piece | sound_piece p}) (r : {r : piece | sound_piece r && same q.west r.west && same q.east r.east}) (p : {p : piece | sound_piece p}) : {u : unit | goes_before q p = goes_before r p} =
  goes_before_def q p; goes_before_def r p; same_width q r; widths q r p; alike_order (width q) (width r) (width p); sound_piece_def q; sound_piece_def r; sound_piece_def p; alike_order q.west r.west p.west
let rec (west_best @ total) (at : Bigint.t) (c : {c : A.fraction list | all_real c}) (w : {w : A.fraction | real w && amid w c}) (l : {l : A.fraction list | all_real l}) (fact : ((x : {x : A.fraction | amid x l}) -> {u : unit | amid x c}))
    (q : {q : piece | sound_piece q && same w q.west && amid q.east l && is_piece c q.west q.east}) : {u : unit | stays (from_west at c w l) q} =
  from_west_def at c w l; all_real_def l; amid_def q.east l; sound_piece_def q;
  match l with [] -> () | e :: later ->
    let o = if is_piece c w e then Some { west = w; east = e; twice = at } else None in let r = from_west at c w later in
    three_ways e e q.east; three_ways w w q.west; amid_def e l; fact e; west_sound at c w later (fun x -> amid_def x l; fact x); sound_in_def o at c; sturdy_in o at c; sturdy_in r at c; chosen_stays o r q;
    if same q.east e then begin
      piece_alike w q.west e q.east c; let p = { west = w; east = e; twice = at } in is_piece_def c w e; sound_piece_def p; before_alike q p p; goes_before_def p p; widths p p p; three_ways (width p) (width p) (width p); stays_def o q end
    else west_best at c w later (fun x -> amid_def x l; fact x) q
let rec (best_best @ total) (at : Bigint.t) (c : {c : A.fraction list | all_real c}) (l : {l : A.fraction list | all_real l}) (fact : ((x : {x : A.fraction | amid x l}) -> {u : unit | amid x c}))
    (q : {q : piece | sound_piece q && amid q.west l && amid q.east c && is_piece c q.west q.east}) : {u : unit | stays (best_piece at c l) q} =
  best_piece_def at c l; all_real_def l; amid_def q.west l; sound_piece_def q;
  match l with [] -> () | w :: later ->
    let o = from_west at c w c in let r = best_piece at c later in
    three_ways w w q.west; amid_def w l; fact w; west_sound at c w c (fun x -> ()); best_sound at c later (fun x -> amid_def x l; fact x); sturdy_in o at c; sturdy_in r at c; chosen_stays o r q;
    if same q.west w then west_best at c w c (fun x -> ()) q else best_best at c later (fun x -> amid_def x l; fact x) q

(* {1 Both choose alike} *)

let rec (one_between @ total) (w : {w : A.fraction | real w}) (e : {e : A.fraction | real e}) (l : {l : A.fraction list | all_real l && some_between w e l}) : {y : A.fraction | real y && amid y l && is_more y w && is_more e y} =
  all_real_def l; some_between_def w e l; match l with [] -> w | y :: later -> if some_between w e later then begin let z = one_between w e later in amid_def z l; z end else begin amid_def y l; three_ways y y y; y end
let rec (between_there @ total) (w : {w : A.fraction | real w}) (e : {e : A.fraction | real e}) (l : {l : A.fraction list | all_real l}) (y : {y : A.fraction | real y && amid y l && is_more y w && is_more e y}) : {u : unit | some_between w e l} =
  all_real_def l; some_between_def w e l; amid_def y l; match l with [] -> () | z :: later -> if same y z then begin alike_order y z w; alike_order y z e end else between_there w e later y
let rec (cuts_real @ total) (l : {l : A.place list | fine l}) : {u : unit | all_real (cuts l)} = fine_def l; cuts_def l; all_real_def (cuts l); match l with [] -> () | _ :: later -> cuts_real later
let (piece_sorted @ total) (x : {x : A.place list | fine x}) (w : {w : A.fraction | real w}) (e : {e : A.fraction | real e}) :
    {u : unit | let c = cuts x in let d = cuts (A.sorted x) in is_piece c w e = is_piece d w e && amid w c = amid w d && amid e c = amid e d} =
  let c = cuts x in let t = A.sorted x in sorted_told w x; sorted_told e x; let d = cuts t in cuts_real x; cuts_real t; is_piece_def c w e; is_piece_def d w e;
  (if some_between w e c then begin let y = one_between w e c in sorted_told y x; between_there w e d y end else ());
  (if some_between w e d then begin let y = one_between w e d in sorted_told y x; between_there w e c y end else ())
let (layer_told @ total) (at : Bigint.t) (x : {x : A.place list | fine x}) : {u : unit | let p = by_pairs at (A.sorted x) in let c = cuts x in let q = best_piece at c c in sturdy p && sturdy q && alike p q} =
  let t = A.sorted x in let c = cuts x in let p = by_pairs at t in let q = best_piece at c c in
  cuts_real x; sorted_told { A.n = 0Z; d = 1Z } x; pairs_sound at t; pairs_in at t; best_sound at c c (fun x -> ()); sturdy_in q at c; some_pair_in_def p at t; sound_in_def q at c; sturdy_def p; sturdy_def q; alike_def p q;
  (match q with None -> () | Some b -> sound_piece_def b; piece_sorted x b.west b.east; pair_told b.west b.east t; pairs_best at t b);
  (match p with
   | None -> ()
   | Some a ->
     sound_piece_def a; piece_sorted x a.west a.east; pair_told a.west a.east t; best_best at c c (fun x -> ()) a; stays_def q a;
     (match q with None -> () | Some b -> goes_before_def a b; widths a b b; three_ways (width a) (width b) (width b); three_ways a.west b.west b.west; width_same a b))
let (alike_self @ total) (p : {p : piece option | sturdy p}) : {u : unit | alike p p} = alike_def p p; sturdy_def p; match p with None -> () | Some a -> sound_piece_def a; three_ways a.west a.west a.west; three_ways a.east a.east a.east
let (alike_chain @ total) (p : {p : piece option | sturdy p}) (q : {q : piece option | sturdy q && alike p q}) (r : {r : piece option | sturdy r && alike q r}) : {u : unit | alike p r} =
  alike_def p q; alike_def q r; alike_def p r; sturdy_def p; sturdy_def q; sturdy_def r;
  match p with None -> () | Some a -> (match q with None -> () | Some b -> (match r with None -> () | Some c -> sound_piece_def a; sound_piece_def b; sound_piece_def c; alike_order a.west b.west c.west; alike_order a.east b.east c.east))
let rec (widest_of_told @ total) (o : outline) (s : {s : T.piece option | sturdy (seen_one s)}) : {u : unit | sturdy (widest o) && sturdy (seen_one (T.widest_of o s)) && alike (seen_one (T.widest_of o s)) (of_parts (seen_one s) (widest o))} =
  T.widest_of_def o s; widest_def o; let v = seen_one s in of_parts_def v None; sturdy_def None; sturdy_def v; alike_def v v;
  match o with
  | [] -> (match v with None -> () | Some a -> sound_piece_def a; three_ways a.west a.east a.east; three_ways a.west a.west a.west; three_ways a.east a.east a.east)
  | p :: later ->
    let l = ring_sides p [] in let m = S.part_edges p [] in P.same_sides_def [] []; P.rings_sides p [] []; level_told l m; let w = widest later in
    (match T.level m with
     | None -> of_parts_def None w; widest_of_told later s
     | Some at ->
       crossed_told at l m; let x = T.crossings at m in crossings_fine at m; let t = A.sorted x in sorted_told { A.n = 0Z; d = 1Z } x; widest_told at t s; layer_told at x; let n = T.widest at t s in widest_of_told later n;
       let a = by_pairs at t in let c = cuts x in let b = best_piece at c c in three_parts v a w; three_parts b w None; three_parts a w None; three_parts v (of_parts a w) None; three_parts v (of_parts b w) None; alike_self v; alike_self w; alike_parts a b w w; alike_parts v v (of_parts a w) (of_parts b w); alike_chain (seen_one (T.widest_of later n)) (of_parts v (of_parts a w)) (of_parts v (of_parts b w)))

(* {1 The middle} *)

(* a / b and c / d are the same, so the nearest whole number is. *)
let (cross_told @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : {d : Bigint.t | Bigint.mul a d = Bigint.mul c b}) (v : Bigint.t) :
    {u : unit | let m = Bigint.mul in m (m 2Z (m b v)) d = m (m 2Z (m d v)) b && m (Bigint.add (m 2Z a) b) d = m (Bigint.add (m 2Z c) d) b && m (Bigint.add (m 2Z (m b v)) (m 2Z b)) d = m (Bigint.add (m 2Z (m d v)) (m 2Z d)) b} =
  let m = Bigint.mul in let _ : {u : unit | m (m b v) d = m (m d v) b} = () in ()
let (up_told @ total) (x : Bigint.t) (y : Bigint.t) (k : {k : Bigint.t | Bigint.( < ) 0Z k}) : {u : unit | Bigint.( <= ) x y = Bigint.( <= ) (Bigint.mul x k) (Bigint.mul y k) && Bigint.( < ) x y = Bigint.( < ) (Bigint.mul x k) (Bigint.mul y k)} = ()
let (is_nearest_alike @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (c : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d && Bigint.mul a d = Bigint.mul c b}) (v : Bigint.t) : {u : unit | is_nearest a b v = is_nearest c d v} =
  is_nearest_def a b v; is_nearest_def c d v; cross_told a b c d v; let m = Bigint.mul in
  up_told (m 2Z (m b v)) (Bigint.add (m 2Z a) b) d; up_told (Bigint.add (m 2Z a) b) (Bigint.add (m 2Z (m b v)) (m 2Z b)) d;
  up_told (m 2Z (m d v)) (Bigint.add (m 2Z c) d) b; up_told (Bigint.add (m 2Z c) d) (Bigint.add (m 2Z (m d v)) (m 2Z d)) b
let (nearest_alike @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (c : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d && Bigint.mul a d = Bigint.mul c b}) : {u : unit | S.nearest a b = S.nearest c d} =
  let v = S.nearest a b in P.nearest_one a b v; P.nearest_one c d v; is_nearest_alike a b c d v
let (above_0 @ total) (a : {a : Bigint.t | Bigint.( < ) 0Z a}) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) : {u : unit | Bigint.( < ) 0Z (Bigint.mul 2Z (Bigint.mul a b))} = ()
let (regroup @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) (d : Bigint.t) :
    {u : unit | let m = Bigint.mul in m (m a b) (m c d) = m (m a c) (m b d) && m (m a b) (m d c) = m (m a c) (m b d) && m (m a c) (m b d) = m (m a c) (m d b)} = ()
let (double @ total) (a : Bigint.t) (b : Bigint.t) (r : Bigint.t) : {u : unit | let m = Bigint.mul in m (Bigint.add a b) (m 2Z r) = Bigint.mul 2Z (Bigint.add (m a r) (m b r))} = ()
let (sum_alike @ total) (wn : Bigint.t) (wd : Bigint.t) (en : Bigint.t) (ed : Bigint.t) (vn : Bigint.t) (vd : {d : Bigint.t | Bigint.mul vn wd = Bigint.mul wn d}) (fn : Bigint.t) (fd : {d : Bigint.t | Bigint.mul fn ed = Bigint.mul en d}) :
    {u : unit | let m = Bigint.mul in m (Bigint.add (m wn ed) (m en wd)) (m 2Z (m vd fd)) = m (Bigint.add (m vn fd) (m fn vd)) (m 2Z (m wd ed))} =
  let m = Bigint.mul in
  regroup wn ed vd fd; regroup en wd fd vd; regroup vn fd wd ed; regroup fn vd ed wd;
  let a = m wn ed in let b = m en wd in let r = m vd fd in let c = m vn fd in let d = m fn vd in let t = m wd ed in double a b r; double c d t
let (row_told @ total) (o : outline) (r : cell list) : {u : unit | row_says o r = (r === (match T.widest_of o None with None -> [ S.M; S.M ] | Some p -> T.middle p))} =
  row_says_def o r; seen_one_def None; sturdy_def None; widest_of_told o None; of_parts_def None (widest o); let p = T.widest_of o None in seen_one_def p; sturdy_def (seen_one p); sturdy_def (widest o); alike_def (seen_one p) (widest o);
  match r with
  | x :: y :: _ ->
    Site_laws.says_told x 0Z; Site_laws.says_told y 0Z;
    (match p with
     | None -> ()
     | Some p ->
       (match widest o with
        | None -> ()
        | Some q ->
          T.middle_def p; let s = seen p in seen_def p; sound_piece_def s; sound_piece_def q; cut_def p.T.west; cut_def p.T.east; T.wide_below_def p; real_def s.west; real_def s.east; real_def q.west; real_def q.east; order_told s.west q.west; order_told s.east q.east;
          let m = Bigint.mul in
          let qs = Bigint.add (m q.west.A.n q.east.A.d) (m q.east.A.n q.west.A.d) in let qt = m 2Z (m q.west.A.d q.east.A.d) in
          let ss = Bigint.add (m s.west.A.n s.east.A.d) (m s.east.A.n s.west.A.d) in let st = m 2Z (m s.west.A.d s.east.A.d) in
          sum_alike q.west.A.n q.west.A.d q.east.A.n q.east.A.d s.west.A.n s.west.A.d s.east.A.n s.east.A.d;
          above_0 q.west.A.d q.east.A.d; above_0 s.west.A.d s.east.A.d; nearest_alike qs qt ss st; near_to_def x qs qt; near_to_def y q.twice 2Z;
          (match x with S.M -> () | S.N v -> P.nearest_one qs qt v); (match y with S.M -> () | S.N v -> P.nearest_one q.twice 2Z v)))
  | _ -> (match p with None -> () | Some p -> T.middle_def p)
let[@def] size_is_one (l : line list) : bool = match l with [] -> false | _ :: more -> (match more with [] -> true | _ -> false)
let (answers_told @ total) (q : question) (a : cell list list) : {u : unit | not (size_is_one q.one) || answers q.one a = (a === T.answer q)} =
  answers_def q.one a; T.answer_def q; size_is_one_def q.one; match q.one with [] -> () | h :: _ -> Plain_regions.parts_told h; (match a with [] -> () | r :: _ -> row_told (parts_of h) r)
