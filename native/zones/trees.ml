(* The code that makes the trees of forest.ml, in place. Each function gives what its definition there says. *)
open Walk_spec
open Forest
open Borrow_iarray

let[@inline] (read @ total) (a : int Owned_array.t @ local) (i : {i : int | 0 <= i && i < Iarray.length (Owned_array.contents a)}) : {v : int | v = at (Owned_array.contents a) i} =
  ghost_ (at_def (Owned_array.contents a) i; Vox_iarray.at_get (Owned_array.contents a) i);
  Owned_array.get_int a i

let rec (find @ total) (a : int Owned_array.t @ local) (i : {i : int | 0 <= i && i < Iarray.length (Owned_array.contents a)}) : {r : int | r = root (Owned_array.contents a) i} =
  ghost_ (root_def (Owned_array.contents a) i);
  let v = read a i in if 0 <= v && v < i then find a v else i
[@@decreases let i : int = i in if 0 < i then i else 0]

let rec (squash @ total) (n : int) (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n} @ unique) (i : {i : int | 0 <= i && i < n}) (r : int) :
    {b : int Owned_array.t | Owned_array.contents b === squashed (Owned_array.contents a) i r && Iarray.length (Owned_array.contents b) = n} @ unique =
  ghost_ (squashed_def (Owned_array.contents (borrow_ a)) i r; at_put (Owned_array.contents (borrow_ a)) i r i);
  let v = read (borrow_ a) i in
  if 0 <= v && v < i then squash n (Owned_array.set_int a i r) v r else a
[@@decreases let i : int = i in if 0 < i then i else 0]

(* The array after a step, and the root of the pixel that is looked at. *)
type state = { trees : int Owned_array.t; r : int @@ aliased }

(* [r] is the root of [x]. *)
let (hang @ total) (m : map @ ghost) (j : join) (w : width) (k : few @ ghost) (n : {n : int | n = Iarray.length m})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && good m j w k (Owned_array.contents a) n} @ unique)
    (x : {x : int | 0 <= x && x < n}) (y : {y : int | 0 <= y && y < n && tied m j w x y}) (r : {r : int | r = root (Owned_array.contents a) x}) :
    {s : state | Owned_array.contents s.trees === tie (Owned_array.contents a) x y && Iarray.length (Owned_array.contents s.trees) = n && s.r = root (Owned_array.contents s.trees) x} @ unique =
  let c = ghost_ (Owned_array.contents (borrow_ a)) in
  let s = find (borrow_ a) y in
  ghost_ (tie_def c x y; tie_root m j w k c n x y x; larger_def r s; smaller_def r s; tied_def m j w x y; root_is m j w k c n x; root_is m j w k c n y);
  let b = squash n a y s in
  if r = s then { trees = b; r }
  else if r < s then { trees = Owned_array.set_int b s r; r }
  else { trees = Owned_array.set_int b r s; r = s }

(* [on] says that [y] is a wet neighbour. *)
let[@inline] (hang_if @ total) (m : map @ ghost) (j : join) (w : width) (k : few @ ghost) (n : {n : int | n = Iarray.length m}) (x : {x : int | 0 <= x && x < n})
    (y : {y : int | y < x}) (on : bool)
    (s : {s : state | Iarray.length (Owned_array.contents s.trees) = n && good m j w k (Owned_array.contents s.trees) n && s.r = root (Owned_array.contents s.trees) x
      && on = tied m j w x y} @ unique) :
    {t : state | Owned_array.contents t.trees === tie_if m j w (Owned_array.contents s.trees) x y && Iarray.length (Owned_array.contents t.trees) = n
      && good m j w (Many.both k) (Owned_array.contents t.trees) n && t.r = root (Owned_array.contents t.trees) x} @ unique =
  let { trees = a; r } = s in
  let c = ghost_ (Owned_array.contents (borrow_ a)) in
  ghost_ (tie_if_def m j w c x y; tie_if_is m j w k c x y; tied_def m j w x y; wet_inside m y);
  if on then hang m j w k n a x y r else { trees = a; r }

let (is_wet @ total) (m : map @ ghost) (j : join) (w : width) (k : few @ ghost) (a : int Owned_array.t @ local) (y : {y : int | 0 <= y && y < Iarray.length (Owned_array.contents a)
    && good m j w k (Owned_array.contents a) (Iarray.length (Owned_array.contents a)) && Iarray.length m = Iarray.length (Owned_array.contents a)}) : {b : bool | b = wet m y} =
  ghost_ (let c = Owned_array.contents a in good_at m j w k c (Iarray.length c) y; link_def m j w k y (at c y));
  0 <= read a y

(* The pixel [x] in column [c]. *)
let (one @ total) (m : map @ ghost) (j : join) (w : width) (k : few @ ghost) (n : {n : int | n = Iarray.length m}) (x : {x : int | 0 <= x && x < n}) (c : {c : int | c = col w x})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && good m j w k (Owned_array.contents a) n && at (Owned_array.contents a) x = at m x
      && (not (wet m x) || at m x = x)} @ unique) :
    {b : int Owned_array.t | Owned_array.contents b === pixel m j w (Owned_array.contents a) x && Iarray.length (Owned_array.contents b) = n
      && good m j w (four k) (Owned_array.contents b) n} @ unique =
  let corner = (match j with Corner -> true | Side -> false) in
  let k1 = ghost_ (Many.both k) in let k2 = ghost_ (Many.both k1) in let k3 = ghost_ (Many.both k2) in
  ghost_ (pixel_def m j w (Owned_array.contents (borrow_ a)) x; four_def k; Many.more k; Many.more k1; Many.more k2; Many.more k3;
    wet_inside m x; tied_def m j w x (x - 1); tied_def m j w x (x - w - 1); tied_def m j w x (x - w); tied_def m j w x (x - w + 1);
    wet_inside m (x - 1); wet_inside m (x - w - 1); wet_inside m (x - w); wet_inside m (x - w + 1); near_def j w x x;
    root_def (Owned_array.contents (borrow_ a)) x);
  let here = 0 <= read (borrow_ a) x in
  if not here then begin
    ghost_ (let c = Owned_array.contents (borrow_ a) in tie_if_def m j w c x (x - 1); tie_if_def m j w c x (x - w - 1); tie_if_def m j w c x (x - w); tie_if_def m j w c x (x - w + 1);
      four_more k; good_more m j w k (four k) c n);
    a end
  else begin
    ghost_ ((if w < x then north_west j w x else ()); (if w <= x then begin north j w x; if w <> 1 then north_east j w x else () end
      else if w <> 1 && 0 <= x - w + 1 then north_east_early j w x else ()); place_is w x; if 0 < x then west j w x else ());
    let w1 = 0 < x && (0 < c || w = 1 || (w = 2 && corner)) && is_wet m j w k (borrow_ a) (x - 1) in
    let s = hang_if m j w k n x (x - 1) w1 { trees = a; r = x } in
    let w2 = corner && 0 < c && w < x && is_wet m j w k1 (borrow_ s.trees) (x - w - 1) in
    let s = hang_if m j w k1 n x (x - w - 1) w2 s in
    let w3 = w <= x && is_wet m j w k2 (borrow_ s.trees) (x - w) in
    let s = hang_if m j w k2 n x (x - w) w3 s in
    if w = 1 then begin
      ghost_ (let c = Owned_array.contents (borrow_ s.trees) in tie_if_def m j w c x (x - w + 1); good_more m j w k3 (four k) c n);
      s.trees end
    else begin
      let w4 = w - 1 <= x && ((corner && c < w - 1 && w <= x) || (w = 2 && c = 1)) && is_wet m j w k3 (borrow_ s.trees) (x - w + 1) in
      let s = hang_if m j w k3 n x (x - w + 1) w4 s in s.trees end
  end

(* A map as it is given: the number of a wet pixel is its own place, and that of any other is -1. *)
let[@def] own_places (m : int iarray) (j : join) (w : int) = good m j w 0Z m (Iarray.length m)

let rec (scan @ total) (m : map @ ghost) (j : join) (w : width) (n : {n : int | n = Iarray.length m && good m j w 0Z m n}) (x : {x : int | 0 <= x && x <= n}) (c : {c : int | x = n || c = col w x})
    (a : {a : int Owned_array.t | Owned_array.contents a === after m j w x} @ unique) :
    {b : int Owned_array.t | Owned_array.contents b === after m j w n} @ unique =
  if x = n then a
  else begin
    let k = ghost_ (bound x) in
    ghost_ (after_is m j w x; all_well_def m j w k (after m j w x) x; after_later m j w x x; good_at m j w 0Z m n x; link_def m j w 0Z x (at m x); after_def m j w (x + 1);
      place_is w x; let _ : {u : unit | not (wet m x) || at m x = x} = (if wet m x && at m x <> x then reach_def m j w 0Z x (at m x) else ()) in
      if c < w - 1 then beside w x else turn w x);
    let b = one m j w k n x c a in
    scan m j w n (x + 1) (if c = w - 1 then 0 else c + 1) b
  end
[@@decreases let n : int = n in let x : int = x in n - x]

let rec (flatten @ total) (m : map @ ghost) (j : join) (w : width) (k : few @ ghost) (n : {n : int | n = Iarray.length m}) (o : {o : int iarray | Iarray.length o = n && good m j w k o n} @ ghost)
    (x : {x : int | 0 <= x && x <= n}) (a : {a : int Owned_array.t | Owned_array.contents a === flat o x} @ unique) :
    {b : int Owned_array.t | Owned_array.contents b === flat o n} @ unique =
  if x = n then a
  else begin
    ghost_ (flat_def o (x + 1); flat_is m j w k o x x);
    let v = read (borrow_ a) x in
    if 0 <= v && v < x then begin let r = read (borrow_ a) v in flatten m j w k n o (x + 1) (Owned_array.set_int a x r) end
    else flatten m j w k n o (x + 1) a
  end
[@@decreases let n : int = n in let x : int = x in n - x]

(* The first pixel of the body of each wet pixel, and -1 for the others. [steps] is as many as a walk to it needs at most,
   and it is there for the proof alone. *)
type found = { first : int iarray; steps : Bigint.t @@ ghost }

let (firsts @ total) (m : {m : map | true}) (j : join) (w : {w : width | good m j w 0Z m (Iarray.length m)}) : {r : found | is_first m j w r.steps r.first} =
  let n = Iarray.length m in
  ghost_ (after_def m j w 0; let c : int = 0 in place_is w c; col_def w c);
  let a = scan m j w n 0 0 (Owned_array.of_iarray m) in
  let k = ghost_ (bound n) in let o = ghost_ (after m j w n) in
  ghost_ (after_is m j w n; all_well_def m j w k o n; flat_def o 0; flat_first m j w k o);
  let b = flatten m j w k n o 0 a in
  { first = Owned_array.into_iarray b; steps = ghost_ (Many.most k) }
