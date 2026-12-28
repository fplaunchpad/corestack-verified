(* One tree for each body: every wet pixel leads to an earlier one of its body, and the first one to itself. *)
open Walk_spec

(* {1 Places} *)

module B = struct
  open Bigint
  let[@def] placed (w : int) (q : int) (c : int) (i : int) = of_int i = of_int w * of_int q + of_int c
end
type width = {w : int | 0 < w && w <= 50_000}
type index = {i : int | 0 <= i && i < 2_500_000_000}

let (place_is @ total) (w : width) (i : index) :
    {u : unit | B.placed w (row w i) (col w i) i && 0 <= col w i && col w i < w && 0 <= row w i && row w i <= i} =
  row_def w i; col_def w i; B.placed_def w (row w i) (col w i) i
let (place_of @ total) (w : width) (i : index) (q : {q : int | 0 <= q && q < 2_500_000_000}) (c : {c : int | 0 <= c && c < w && B.placed w q c i}) :
    {u : unit | row w i = q && col w i = c} =
  row_def w i; col_def w i; B.placed_def w q c i

(* The places of the neighbours. *)
let (beside @ total) (w : width) (i : {i : index | col w i < w - 1}) : {u : unit | 2_499_999_999 <= i || (row w (i + 1) = row w i && col w (i + 1) = col w i + 1)} =
  place_is w i; B.placed_def w (row w i) (col w i) i; B.placed_def w (row w i) (col w i + 1) (i + 1);
  if i + 1 < 2_500_000_000 then place_of w (i + 1) (row w i) (col w i + 1) else ()
let (turn @ total) (w : width) (i : {i : index | col w i = w - 1}) : {u : unit | 2_499_999_999 <= i || (row w (i + 1) = row w i + 1 && col w (i + 1) = 0)} =
  place_is w i; B.placed_def w (row w i) (col w i) i; B.placed_def w (row w i + 1) 0 (i + 1);
  if i + 1 < 2_500_000_000 then place_of w (i + 1) (row w i + 1) 0 else ()
let (under @ total) (w : width) (i : {i : index | i + w < 2_500_000_000}) : {u : unit | row w (i + w) = row w i + 1 && col w (i + w) = col w i} =
  place_is w i; B.placed_def w (row w i) (col w i) i; B.placed_def w (row w i + 1) (col w i) (i + w);
  place_of w (i + w) (row w i + 1) (col w i)

(* A neighbour is at one of eight places. *)
let (eight @ total) (j : join) (w : width) (a : index) (b : {b : index | near j w a b}) :
    {u : unit | b = a - w - 1 || b = a - w || b = a - w + 1 || b = a - 1 || b = a + 1 || b = a + w - 1 || b = a + w || b = a + w + 1} =
  near_def j w a b; place_is w a; place_is w b; B.placed_def w (row w a) (col w a) a; B.placed_def w (row w b) (col w b) b
let (near_back @ total) (j : join) (w : int) (a : int) (b : int) : {u : unit | near j w a b = near j w b a} =
  near_def j w a b; near_def j w b a

(* {1 Walks} *)

type map = {m : int iarray | Iarray.length m <= 2_500_000_000}

let (wet_inside @ total) (m : int iarray) (i : int) : {u : unit | (not (wet m i) || (0 <= i && i < Iarray.length m)) && wet m i = (0 <= at m i)} = wet_def m i; at_def m i

(* The next pixel of a walk that has one. *)
let (next @ total) (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int) (b : {b : int | a <> b && reach m j w k a b}) :
    {c : int | near j w a c && reach m j w (Bigint.sub k 1Z) c b && wet m a && Bigint.( < ) 0Z k} =
  reach_def m j w k a b; let l = Bigint.sub k 1Z in
  let is (c : int) : {t : bool | t = (near j w a c && reach m j w l c b)} = near j w a c && reach m j w l c b in
  if is (a - w - 1) then a - w - 1 else if is (a - w) then a - w else if is (a - w + 1) then a - w + 1 else if is (a - 1) then a - 1
  else if is (a + 1) then a + 1 else if is (a + w - 1) then a + w - 1 else if is (a + w) then a + w else a + w + 1

let (step @ total) (m : map) (j : join) (w : width) (k : {k : Bigint.t | Bigint.( < ) 0Z k}) (a : {a : int | wet m a}) (c : {c : int | wet m c && near j w a c})
    (b : {b : int | reach m j w (Bigint.sub k 1Z) c b}) : {u : unit | reach m j w k a b} =
  wet_inside m a; wet_inside m c; eight j w a c; reach_def m j w k a b

let rec (reach_ends @ total) (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int) (b : {b : int | reach m j w k a b}) : {u : unit | wet m a && wet m b} =
  reach_def m j w k a b; if a = b then () else reach_ends m j w (Bigint.sub k 1Z) (next m j w k a b) b
[@@decreases if Bigint.( < ) k 0Z then 0Z else k]

let rec (longer @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (l : {l : Bigint.t | Bigint.( <= ) k l}) (a : int) (b : {b : int | reach m j w k a b}) :
    {u : unit | reach m j w l a b} =
  reach_def m j w k a b; reach_def m j w l a b;
  if a = b then () else begin
    let c = next m j w k a b in longer m j w (Bigint.sub k 1Z) (Bigint.sub l 1Z) c b; reach_ends m j w (Bigint.sub k 1Z) c b; step m j w l a c b end
[@@decreases if Bigint.( < ) k 0Z then 0Z else k]

let rec (then_on @ total) (m : map) (j : join) (w : width) (k : {k : Bigint.t | Bigint.( <= ) 0Z k}) (l : {l : Bigint.t | Bigint.( <= ) 0Z l})
    (a : int) (b : {b : int | reach m j w k a b}) (c : {c : int | reach m j w l b c}) : {u : unit | reach m j w (Bigint.add k l) a c} =
  reach_def m j w k a b;
  if a = b then longer m j w l (Bigint.add k l) a c else begin
    let d = next m j w k a b in then_on m j w (Bigint.sub k 1Z) l d b c; reach_ends m j w (Bigint.sub k 1Z) d b; step m j w (Bigint.add k l) a d c end
[@@decreases if Bigint.( < ) k 0Z then 0Z else k]

let rec (back @ total) (m : map) (j : join) (w : width) (k : {k : Bigint.t | Bigint.( <= ) 0Z k}) (a : int) (b : {b : int | reach m j w k a b}) :
    {u : unit | reach m j w k b a} =
  reach_def m j w k a b; reach_ends m j w k a b;
  if a = b then () else begin
    let l = Bigint.sub k 1Z in let c = next m j w k a b in
    back m j w l c b; reach_ends m j w l c b; near_back j w a c; reach_def m j w 0Z a a; step m j w 1Z c a a; then_on m j w l 1Z b c a end
[@@decreases if Bigint.( < ) k 0Z then 0Z else k]

(* From the steps to a walk and back. *)
let rec (walk_of @ total) (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int) (b : {b : int | reach m j w k a b}) : {l : int list | is_walk m j w a l b} =
  reach_def m j w k a b; is_walk_def m j w a [] b;
  if a = b then [] else begin
    let c = next m j w k a b in let l = walk_of m j w (Bigint.sub k 1Z) c b in
    is_walk_def m j w a (c :: l) b; c :: l end
[@@decreases if Bigint.( < ) k 0Z then 0Z else k]
let[@def] rec steps (l : int list) = match l with [] -> 0Z | _ :: r -> Bigint.add 1Z (steps r)
let rec (reach_of @ total) (m : map) (j : join) (w : width) (a : int) (l : int list) (b : {b : int | is_walk m j w a l b}) :
    {u : unit | reach m j w (steps l) a b && Bigint.( <= ) 0Z (steps l) && wet m a} =
  is_walk_def m j w a l b; steps_def l; reach_def m j w 0Z a b;
  match l with [] -> () | c :: r -> reach_of m j w c r b; step m j w (steps l) a c b

(* {1 Trees in an array}  [a] has an earlier pixel for each wet pixel, or the pixel itself. *)

let[@def] rec root (a : int iarray) (i : int) = let v = at a i in if 0 <= v && v < i then root a v else i
[@@decreases let i : int = i in if 0 < i then i else 0]

(* [v] is right for pixel [i] of the map [m]: for a wet one an earlier wet pixel at most [k] steps away, or itself. *)
let[@def] link (m : int iarray) (j : join) (w : int) (k : Bigint.t) (i : int) (v : int) =
  if wet m i then 0 <= v && v <= i && reach m j w k i v else v = -1
let[@def] rec good (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int iarray) (n : int) =
  if 0 < n then link m j w k (n - 1) (at a (n - 1)) && good m j w k a (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let (at_put @ total) (a : int iarray) (i : int) (v : int) (x : int) :
    {u : unit | at (Vox_iarray.updated a i v) x = (if i = x && 0 <= i && i < Iarray.length a then v else at a x)
      && Iarray.length (Vox_iarray.updated a i v) = Iarray.length a} =
  let b = Vox_iarray.updated a i v in
  Vox_iarray.updated_length a i v; Vox_iarray.updated_read a i v x; at_def a x; at_def b x;
  if 0 <= x && x < Iarray.length a then begin Vox_iarray.at_get a x; Vox_iarray.at_get b x end else ()

let rec (good_at @ total) (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int iarray) (n : int) (i : {i : int | 0 <= i && i < n && good m j w k a n}) :
    {u : unit | link m j w k i (at a i)} =
  good_def m j w k a n; if i = n - 1 then () else good_at m j w k a (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (good_put @ total) (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int iarray) (n : int) (i : int)
    (v : {v : int | good m j w k a n && (link m j w k i v || n <= i)}) : {u : unit | good m j w k (Vox_iarray.updated a i v) n} =
  good_def m j w k a n; good_def m j w k (Vox_iarray.updated a i v) n; at_put a i v (n - 1);
  if 0 < n then good_put m j w k a (n - 1) i v else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (good_more @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (l : {l : Bigint.t | Bigint.( <= ) k l}) (a : int iarray)
    (n : {n : int | good m j w k a n}) : {u : unit | good m j w l a n} =
  good_def m j w k a n; good_def m j w l a n;
  if 0 < n then begin
    let i = n - 1 in let v = at a i in
    link_def m j w k i v; link_def m j w l i v; if wet m i then longer m j w k l i v else (); good_more m j w k l a i end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (good_less @ total) (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int iarray) (n : int) (i : {i : int | i <= n && good m j w k a n}) :
    {u : unit | good m j w k a i} =
  good_def m j w k a n; good_def m j w k a i; if i = n || n <= 0 then () else good_less m j w k a (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

module Many = struct
  open Bigint
  let[@def] most (k : t) = k * 2_500_000_000Z
  let[@def] times (k : t) (i : int) = k * (of_int i + 1Z)
  let (grows @ total) (k : {k : t | 0Z <= k}) (v : int) (i : {i : int | Stdlib.( < ) v i && Stdlib.( <= ) 0 v && Stdlib.( < ) i 2_500_000_000}) :
      {u : unit | k + times k v <= times k i && times k i <= most k && 0Z <= times k v && k <= most k && k <= times k i} = most_def k; times_def k v; times_def k i
  let (small @ total) (k : {k : t | 0Z <= k}) (i : {i : int | Stdlib.( <= ) 0 i && Stdlib.( < ) i 2_500_000_000}) :
      {u : unit | 0Z <= times k i && times k i <= most k && k <= most k} = most_def k; times_def k i
  (* Steps after two trees are joined. *)
  let[@def] both (k : t) = 2Z * most (most k) + 1Z
  let (more @ total) (k : {k : t | 0Z <= k}) : {u : unit | k <= most k && most k <= most (most k) && most (most k) <= both k} = most_def k; most_def (most k); both_def k
end

type few = {k : Bigint.t | Bigint.( <= ) 0Z k}

(* The root of a wet pixel: the first of its tree, itself its own root, and a walk away. *)
let rec (root_is @ total) (m : map) (j : join) (w : width) (k : few) (a : int iarray) (n : {n : int | n <= 2_500_000_000}) (i : {i : int | 0 <= i && i < n && wet m i && good m j w k a n}) :
    {u : unit | let r = root a i in 0 <= r && r <= i && at a r = r && root a r = r && wet m r && reach m j w (Many.times k i) i r} =
  let v = at a i in
  good_at m j w k a n i; link_def m j w k i v; root_def a i; Many.small k i; reach_def m j w (Many.times k i) i i; reach_ends m j w k i v;
  if v < i then begin
    root_is m j w k a n v; Many.grows k v i;
    then_on m j w k (Many.times k v) i v (root a i); longer m j w (Bigint.add k (Many.times k v)) (Many.times k i) i (root a i) end
  else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (root_near @ total) (m : map) (j : join) (w : width) (k : few) (a : int iarray) (n : {n : int | n <= 2_500_000_000}) (i : {i : int | 0 <= i && i < n && wet m i && good m j w k a n}) :
    {u : unit | reach m j w (Many.most k) i (root a i)} =
  root_is m j w k a n i; Many.small k i; longer m j w (Many.times k i) (Many.most k) i (root a i)

(* {2 What a change does to the roots} *)

let rec (root_low @ total) (a : int iarray) (x : int) : {u : unit | root a x <= x} =
  root_def a x; let v = at a x in if 0 <= v && v < x then root_low a v else ()
[@@decreases let x : int = x in if 0 < x then x else 0]

(* The tree of [hi] is hung under [lo]. *)
let rec (root_hung @ total) (a : int iarray) (hi : int) (lo : {lo : int | 0 <= lo && lo < hi && hi < Iarray.length a && at a hi = hi}) (x : int) :
    {u : unit | root (Vox_iarray.updated a hi lo) x = (if root a x = hi then root a lo else root a x)} =
  let b = Vox_iarray.updated a hi lo in
  root_def a x; root_def b x; at_put a hi lo x;
  if x = hi then begin root_hung a hi lo lo; root_low a lo end
  else let v = at a x in if 0 <= v && v < x then root_hung a hi lo v else ()
[@@decreases let x : int = x in if 0 < x then x else 0]

(* A pixel is led to its root at once. *)
let rec (root_short @ total) (a : int iarray) (i : int) (r : {r : int | r = root a i && 0 <= r && r < i && root a r = r}) (x : int) :
    {u : unit | root (Vox_iarray.updated a i r) x = root a x} =
  let b = Vox_iarray.updated a i r in
  root_def a x; root_def b x; at_put a i r x; root_def a i; at_def a i;
  if x = i then root_short a i r r
  else let v = at a x in if 0 <= v && v < x then root_short a i r v else ()
[@@decreases let x : int = x in if 0 < x then x else 0]

(* {1 Joining two trees} *)

(* Every pixel on the way from [i] to its root [r] is led to [r]. *)
let[@def] rec squashed (a : int iarray) (i : int) (r : int) : int iarray =
  let v = at a i in if 0 <= v && v < i then squashed (Vox_iarray.updated a i r) v r else a
[@@decreases let i : int = i in if 0 < i then i else 0]

let rec (squashed_root @ total) (a : int iarray) (i : int) (r : {r : int | r = root a i && 0 <= r && root a r = r && at a r = r}) (x : int) :
    {u : unit | root (squashed a i r) x = root a x && Iarray.length (squashed a i r) = Iarray.length a
      && (at a x <> x || at (squashed a i r) x = x)} =
  squashed_def a i r; root_def a i; let v = at a i in root_low a v;
  if 0 <= v && v < i then begin
    let b = Vox_iarray.updated a i r in
    root_short a i r x; root_short a i r v; root_short a i r r; at_put a i r r; at_put a i r x; squashed_root b v r x end
  else ()
[@@decreases let i : int = i in if 0 < i then i else 0]

(* [k] holds up to [i], where nothing is changed yet, and [l] for all. *)
let rec (squashed_good @ total) (m : map) (j : join) (w : width) (k : few) (l : {l : Bigint.t | Bigint.( <= ) (Many.most k) l}) (a : int iarray)
    (n : {n : int | n <= 2_500_000_000 && good m j w l a n}) (i : {i : int | 0 <= i && i < n && wet m i && good m j w k a (i + 1)}) (r : {r : int | r = root a i}) :
    {u : unit | good m j w l (squashed a i r) n} =
  squashed_def a i r; root_def a i; let v = at a i in
  root_is m j w k a (i + 1) i; good_at m j w k a (i + 1) i; link_def m j w k i v; reach_ends m j w k i v;
  if v < i then begin
    let b = Vox_iarray.updated a i r in
    root_near m j w k a (i + 1) i; longer m j w (Many.most k) l i r; link_def m j w l i r;
    good_put m j w l a n i r; good_less m j w k a (i + 1) (v + 1); good_put m j w k a (v + 1) i r;
    root_short a i r v; squashed_good m j w k l b n v r end
  else ()
[@@decreases let i : int = i in if 0 < i then i else 0]

let[@def] smaller (a : int) (b : int) = if a < b then a else b
let[@def] larger (a : int) (b : int) = if a < b then b else a

(* The bodies of [x] and [y] become one: the later root is hung under the earlier one. *)
let[@def] tie (a : int iarray) (x : int) (y : int) : int iarray =
  let r = root a x in let s = root a y in let b = squashed a y s in
  if r = s then b else Vox_iarray.updated b (larger r s) (smaller r s)

(* Both are wet, and neighbours. *)
let[@def] tied (m : int iarray) (j : join) (w : int) (x : int) (y : int) = wet m x && wet m y && near j w x y

let (tie_root @ total) (m : map) (j : join) (w : width) (k : few) (a : int iarray) (n : {n : int | n <= 2_500_000_000 && n <= Iarray.length a && good m j w k a n})
    (x : {x : int | 0 <= x && x < n}) (y : {y : int | 0 <= y && y < n && tied m j w x y}) (z : int) :
    {u : unit | root (tie a x y) z = (if root a z = larger (root a x) (root a y) then smaller (root a x) (root a y) else root a z)
      && Iarray.length (tie a x y) = Iarray.length a} =
  tied_def m j w x y; tie_def a x y; let r = root a x in let s = root a y in let b = squashed a y s in
  larger_def r s; smaller_def r s; root_is m j w k a n x; root_is m j w k a n y;
  squashed_root a y s z; squashed_root a y s r; squashed_root a y s s; squashed_root a y s (larger r s); squashed_root a y s (smaller r s);
  if r = s then () else begin
    let h = larger r s in at_put b h (smaller r s) z; root_hung b h (smaller r s) z end

let (tie_good @ total) (m : map) (j : join) (w : width) (k : few) (a : int iarray) (n : {n : int | n <= 2_500_000_000 && n <= Iarray.length a && good m j w k a n})
    (x : {x : int | 0 <= x && x < n}) (y : {y : int | 0 <= y && y < n && tied m j w x y}) :
    {u : unit | good m j w (Many.both k) (tie a x y) n} =
  let t = Many.both k in let p = Many.most k in
  tied_def m j w x y; tie_def a x y; let r = root a x in let s = root a y in let b = squashed a y s in
  larger_def r s; smaller_def r s; Many.more k; Many.more p; Many.both_def k;
  root_is m j w k a n x; root_is m j w k a n y; good_less m j w k a n (y + 1);
  good_more m j w k p a n; squashed_good m j w k p a n y s;
  if r = s then good_more m j w p t b n else begin
    root_near m j w k a n x; root_near m j w k a n y;
    reach_def m j w 0Z x x; reach_def m j w 0Z y y; near_back j w x y; step m j w 1Z x y y; step m j w 1Z y x x;
    back m j w p x r; back m j w p y s;
    then_on m j w p 1Z r x y; then_on m j w (Bigint.add p 1Z) p r y s;
    then_on m j w p 1Z s y x; then_on m j w (Bigint.add p 1Z) p s x r;
    let far = Bigint.add (Bigint.add p 1Z) p in
    longer m j w far t r s; longer m j w far t s r;
    link_def m j w t (larger r s) (smaller r s);
    good_more m j w p t b n; good_put m j w t b n (larger r s) (smaller r s) end

(* {1 All pixels, one after another} *)

(* The neighbour [y] comes before [x]. *)
let[@def] tie_if (m : int iarray) (j : join) (w : int) (a : int iarray) (x : int) (y : int) : int iarray =
  if tied m j w x y then tie a x y else a

(* The four neighbours of [x] that come before it. *)
let[@def] pixel (m : int iarray) (j : join) (w : int) (a : int iarray) (x : int) : int iarray =
  tie_if m j w (tie_if m j w (tie_if m j w (tie_if m j w a x (x - 1)) x (x - w - 1)) x (x - w)) x (x - w + 1)

let[@def] rec after (m : int iarray) (j : join) (w : int) (n : int) : int iarray =
  if 0 < n then pixel m j w (after m j w (n - 1)) (n - 1) else m
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] four (k : Bigint.t) = Many.both (Many.both (Many.both (Many.both k)))
let[@def] rec bound (n : int) = if 0 < n then four (bound (n - 1)) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]
let (four_more @ total) (k : few) : {u : unit | Bigint.( <= ) k (four k)} =
  four_def k; Many.more k; let a = Many.both k in Many.more a; let b = Many.both a in Many.more b; Many.more (Many.both b)

(* The pixels at two places have one root if they are neighbours. *)
let[@def] met (m : int iarray) (j : join) (w : int) (a : int iarray) (x : int) (y : int) = not (tied m j w x y) || root a x = root a y
let[@def] rec agree (m : int iarray) (j : join) (w : int) (a : int iarray) (n : int) =
  if 0 < n then
    let x = n - 1 in met m j w a x (x - 1) && met m j w a x (x - w - 1) && met m j w a x (x - w) && met m j w a x (x - w + 1) && agree m j w a x
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let (met_kept @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | Iarray.length a = Iarray.length m && good m j w k a (Iarray.length m)})
    (x : int) (y : {y : int | y < x}) (p : int) (q : {q : int | met m j w a p q}) :
    {u : unit | met m j w (tie_if m j w a x y) p q} =
  tie_if_def m j w a x y; met_def m j w a p q; met_def m j w (tie_if m j w a x y) p q; tied_def m j w x y; wet_inside m x; wet_inside m y;
  if tied m j w x y then begin tie_root m j w k a (Iarray.length m) x y p; tie_root m j w k a (Iarray.length m) x y q end else ()
let rec (agree_kept @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | Iarray.length a = Iarray.length m && good m j w k a (Iarray.length m)})
    (x : int) (y : {y : int | y < x}) (n : {n : int | agree m j w a n}) : {u : unit | agree m j w (tie_if m j w a x y) n} =
  let b = tie_if m j w a x y in
  agree_def m j w a n; agree_def m j w b n;
  if 0 < n then begin
    let p = n - 1 in
    met_kept m j w k a x y p (p - 1); met_kept m j w k a x y p (p - w - 1); met_kept m j w k a x y p (p - w); met_kept m j w k a x y p (p - w + 1);
    agree_kept m j w k a x y p end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (tie_if_is @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | Iarray.length a = Iarray.length m && good m j w k a (Iarray.length m)})
    (x : int) (y : {y : int | y < x}) :
    {u : unit | let b = tie_if m j w a x y in Iarray.length b = Iarray.length m && good m j w (Many.both k) b (Iarray.length m) && met m j w b x y && Bigint.( <= ) 0Z (Many.both k)} =
  let n = Iarray.length m in
  tie_if_def m j w a x y; met_def m j w (tie_if m j w a x y) x y; tied_def m j w x y; wet_inside m x; wet_inside m y; Many.more k;
  if tied m j w x y then begin
    tie_root m j w k a n x y x; tie_root m j w k a n x y y; tie_good m j w k a n x y; larger_def (root a x) (root a y); smaller_def (root a x) (root a y) end
  else good_more m j w k (Many.both k) a n

let[@def] all_well (m : int iarray) (j : join) (w : int) (k : Bigint.t) (a : int iarray) (n : int) =
  Iarray.length a = Iarray.length m && good m j w k a (Iarray.length m) && agree m j w a n && Bigint.( <= ) 0Z k

let (pixel_is @ total) (m : map) (j : join) (w : width) (k : few) (a : int iarray) (x : {x : int | 0 <= x && all_well m j w k a x}) :
    {u : unit | all_well m j w (four k) (pixel m j w a x) (x + 1)} =
  all_well_def m j w k a x; pixel_def m j w a x; four_def k;
  let k1 = Many.both k in let k2 = Many.both k1 in let k3 = Many.both k2 in let k4 = Many.both k3 in
  let y1 = x - 1 in let y2 = x - w - 1 in let y3 = x - w in let y4 = x - w + 1 in
  let a1 = tie_if m j w a x y1 in tie_if_is m j w k a x y1; agree_kept m j w k a x y1 x;
  let a2 = tie_if m j w a1 x y2 in tie_if_is m j w k1 a1 x y2; agree_kept m j w k1 a1 x y2 x; met_kept m j w k1 a1 x y2 x y1;
  if w = 1 then begin
    (* x - w + 1 is x itself, which is no neighbour of its own *)
    let a3 = tie_if m j w a2 x y3 in tie_if_is m j w k2 a2 x y3; agree_kept m j w k2 a2 x y3 x; met_kept m j w k2 a2 x y3 x y1; met_kept m j w k2 a2 x y3 x y2;
    near_def j w x x; tied_def m j w x x; tie_if_def m j w a3 x y4; met_def m j w a3 x x; Many.more k3; good_more m j w k3 k4 a3 (Iarray.length m);
    agree_def m j w a3 (x + 1); all_well_def m j w k4 a3 (x + 1) end
  else begin
    let a3 = tie_if m j w a2 x y3 in tie_if_is m j w k2 a2 x y3; agree_kept m j w k2 a2 x y3 x; met_kept m j w k2 a2 x y3 x y1; met_kept m j w k2 a2 x y3 x y2;
    let a4 = tie_if m j w a3 x y4 in tie_if_is m j w k3 a3 x y4; agree_kept m j w k3 a3 x y4 x; met_kept m j w k3 a3 x y4 x y1; met_kept m j w k3 a3 x y4 x y2;
    met_kept m j w k3 a3 x y4 x y3;
    agree_def m j w a4 (x + 1); all_well_def m j w k4 a4 (x + 1) end

(* A map as it is given: the number of a wet pixel is its own place, and that of any other is -1. *)
let rec (after_is @ total) (m : map) (j : join) (w : width) (n : {n : int | 0 <= n && good m j w 0Z m (Iarray.length m)}) :
    {u : unit | all_well m j w (bound n) (after m j w n) n} =
  after_def m j w n; bound_def n; all_well_def m j w (bound n) (after m j w n) n; agree_def m j w (after m j w n) n;
  if n = 0 then () else begin after_is m j w (n - 1); all_well_def m j w (bound (n - 1)) (after m j w (n - 1)) (n - 1);
    pixel_is m j w (bound (n - 1)) (after m j w (n - 1)) (n - 1) end
[@@decreases let n : int = n in n]

(* {1 Which of the four neighbours there are}  For the pixel [x] in column [c]. In a map with one or two columns two of
   the four places are one. *)

let (west @ total) (j : join) (w : width) (x : {x : index | 0 < x}) : {u : unit | near j w x (x - 1) = (0 < col w x || w = 1 || (w = 2 && (match j with Corner -> true | Side -> false)))} =
  let y = x - 1 in
  place_is w x; place_is w y; near_def j w x y; B.placed_def w (row w x) (col w x) x; B.placed_def w (row w y) (col w y) y;
  if col w y < w - 1 then beside w y else turn w y
let (north @ total) (j : join) (w : width) (x : {x : index | w <= x}) : {u : unit | near j w x (x - w)} =
  near_def j w x (x - w); under w (x - w)
let (north_west @ total) (j : join) (w : width) (x : {x : index | w < x}) :
    {u : unit | near j w x (x - w - 1) = (0 < col w x && (match j with Corner -> true | Side -> false))} =
  let y = x - w - 1 in
  place_is w x; under w (x - w); place_is w y; near_def j w x y; B.placed_def w (row w x) (col w x) x; B.placed_def w (row w y) (col w y) y;
  if col w y < w - 1 then beside w y else turn w y
let (north_east @ total) (j : join) (w : width) (x : {x : index | w <= x && w <> 1}) :
    {u : unit | near j w x (x - w + 1) = ((col w x < w - 1 && (match j with Corner -> true | Side -> false)) || (w = 2 && col w x = 1))} =
  let y = x - w + 1 in let z = x - w in
  place_is w x; under w z; place_is w y; near_def j w x y; B.placed_def w (row w x) (col w x) x; B.placed_def w (row w y) (col w y) y; B.placed_def w (row w z) (col w z) z;
  if col w z < w - 1 then beside w z else turn w z
let (north_east_early @ total) (j : join) (w : width) (x : {x : index | x < w && w <> 1 && 0 <= x - w + 1}) : {u : unit | near j w x (x - w + 1) = (w = 2) && col w x = w - 1} =
  let y = x - w + 1 in B.placed_def w 0 x x; place_of w x 0 x; B.placed_def w 0 y y; place_of w y 0 y; place_is w x; place_is w y; near_def j w x y; B.placed_def w (row w x) (col w x) x; B.placed_def w (row w y) (col w y) y

(* {1 Pixels that come later are as they were} *)

let rec (squashed_later @ total) (a : int iarray) (i : int) (r : int) (z : {z : int | i < z}) : {u : unit | at (squashed a i r) z = at a z} =
  squashed_def a i r; let v = at a i in at_put a i r z;
  if 0 <= v && v < i then squashed_later (Vox_iarray.updated a i r) v r z else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (tie_later @ total) (m : int iarray) (j : join) (w : int) (a : int iarray) (x : int) (y : {y : int | y < x}) (z : {z : int | x < z}) :
    {u : unit | at (tie_if m j w a x y) z = at a z} =
  tie_if_def m j w a x y; tie_def a x y; let r = root a x in let s = root a y in let b = squashed a y s in
  root_low a x; root_low a y; larger_def r s; squashed_later a y s z; at_put b (larger r s) (smaller r s) z
let rec (after_later @ total) (m : int iarray) (j : join) (w : {w : int | 1 < w || w = 1}) (n : int) (z : {z : int | n <= z}) : {u : unit | at (after m j w n) z = at m z} =
  after_def m j w n;
  if 0 < n then begin
    let x = n - 1 in let a = after m j w x in
    after_later m j w x z; pixel_def m j w a x;
    let a1 = tie_if m j w a x (x - 1) in let a2 = tie_if m j w a1 x (x - w - 1) in let a3 = tie_if m j w a2 x (x - w) in
    tie_later m j w a x (x - 1) z; tie_later m j w a1 x (x - w - 1) z; tie_later m j w a2 x (x - w) z;
    if w = 1 then begin tie_if_def m j w a3 x (x - w + 1); tied_def m j w x x; near_def j w x x end else tie_later m j w a3 x (x - w + 1) z end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 At last each pixel is led to its root}  From the first pixel to the last. *)

let[@def] rec flat (a : int iarray) (n : int) : int iarray =
  if 0 < n then
    let b = flat a (n - 1) in let i = n - 1 in let v = at b i in
    if 0 <= v && v < i then Vox_iarray.updated b i (at b v) else b
  else a
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Every number of [a] is -1 or leads to an earlier or the same place that leads to one. *)
let rec (flat_is @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | Iarray.length a = Iarray.length m && good m j w k a (Iarray.length m)})
    (n : {n : int | n <= Iarray.length m}) (z : {z : int | 0 <= z && z < Iarray.length m}) :
    {u : unit | Iarray.length (flat a n) = Iarray.length a && root (flat a n) z = root a z && at (flat a n) z = (if z < n && wet m z then root a z else at a z)} =
  flat_def a n;
  if 0 < n then begin
    let i = n - 1 in let b = flat a i in let v = at b i in
    flat_is m j w k a i z; flat_is m j w k a i i; good_at m j w k a (Iarray.length m) i; link_def m j w k i (at a i); root_def a i;
    if 0 <= v && v < i then begin
      let r = at b v in
      reach_ends m j w k i v; root_is m j w k a (Iarray.length m) i; flat_is m j w k a i v; flat_is m j w k a i r; root_low a v; root_def b i; root_short b i r z; at_put b i r z end
    else () end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 What is found}  [f] has for each wet pixel the first one of its body, and -1 for the others. *)

let[@def] rec settled (f : int iarray) (n : int) =
  if 0 < n then (let v = at f (n - 1) in v < 0 || at f v = v) && settled f (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (settled_at @ total) (f : int iarray) (n : int) (i : {i : int | 0 <= i && i < n && settled f n}) : {u : unit | at f i < 0 || at f (at f i) = at f i} =
  settled_def f n; if i = n - 1 then () else settled_at f (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_first (m : int iarray) (j : join) (w : int) (k : Bigint.t) (f : int iarray) = all_well m j w k f (Iarray.length m) && settled f (Iarray.length m)

let rec (agree_less @ total) (m : int iarray) (j : join) (w : int) (a : int iarray) (n : int) (i : {i : int | i <= n && agree m j w a n}) : {u : unit | agree m j w a i} =
  agree_def m j w a n; agree_def m j w a i; if i = n || n <= 0 then () else agree_less m j w a (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let (met_same @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | Iarray.length a = Iarray.length m && good m j w k a (Iarray.length m)}) (x : int) (y : int) :
    {u : unit | met m j w (flat a (Iarray.length m)) x y = met m j w a x y} =
  met_def m j w a x y; met_def m j w (flat a (Iarray.length m)) x y; tied_def m j w x y; wet_inside m x; wet_inside m y;
  if tied m j w x y then begin flat_is m j w k a (Iarray.length m) x; flat_is m j w k a (Iarray.length m) y end else ()

let rec (flat_good @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | all_well m j w k a (Iarray.length m)}) (n : {n : int | n <= Iarray.length m}) :
    {u : unit | good m j w (Many.most k) (flat a (Iarray.length m)) n && settled (flat a (Iarray.length m)) n && agree m j w (flat a (Iarray.length m)) n} =
  let s = Iarray.length m in let f = flat a s in let l = Many.most k in
  all_well_def m j w k a s; good_def m j w l f n; settled_def f n; agree_def m j w f n; agree_def m j w a n;
  if 0 < n then begin
    let i = n - 1 in
    agree_less m j w a s n; agree_def m j w a n;
    flat_is m j w k a s i; good_at m j w k a s i; link_def m j w k i (at a i); link_def m j w l i (at f i);
    (if wet m i then begin root_is m j w k a s i; root_near m j w k a s i; flat_is m j w k a s (root a i) end else ());
    met_same m j w k a i (i - 1); met_same m j w k a i (i - w - 1); met_same m j w k a i (i - w); met_same m j w k a i (i - w + 1);
    flat_good m j w k a i end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (flat_first @ total) (m : map) (j : join) (w : width) (k : few) (a : {a : int iarray | all_well m j w k a (Iarray.length m)}) :
    {u : unit | is_first m j w (Many.most k) (flat a (Iarray.length m))} =
  let s = Iarray.length m in let f = flat a s in
  flat_good m j w k a s; all_well_def m j w k a s; Many.more k; all_well_def m j w (Many.most k) f s; is_first_def m j w (Many.most k) f;
  if 0 < s then flat_is m j w k a s 0 else flat_def a s

(* {1 The laws}  They use nothing of [f] but [is_first]. *)

(* What is known of one pixel. *)
let (first_is @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (f : {f : int iarray | is_first m j w k f}) (i : int) :
    {u : unit | Iarray.length f = Iarray.length m && (0 <= at f i) = wet m i && (at f i < 0 || (at f i <= i && at f (at f i) = at f i && wet m (at f i) && reach m j w k i (at f i)
      && root f i = at f i && at f (at f i) = at f i)) && Bigint.( <= ) 0Z k} =
  let n = Iarray.length m in is_first_def m j w k f; all_well_def m j w k f n; wet_inside m i; at_def f i;
  if 0 <= i && i < n then begin
    good_at m j w k f n i; link_def m j w k i (at f i); settled_at f n i;
    if wet m i then begin reach_ends m j w k i (at f i); root_def f i; root_def f (at f i) end else () end
  else ()

let rec (agree_at @ total) (m : int iarray) (j : join) (w : int) (f : int iarray) (n : int) (x : {x : int | 0 <= x && x < n && agree m j w f n}) :
    {u : unit | met m j w f x (x - 1) && met m j w f x (x - w - 1) && met m j w f x (x - w) && met m j w f x (x - w + 1)} =
  agree_def m j w f n; if x = n - 1 then () else agree_at m j w f (n - 1) x
[@@decreases let n : int = n in if 0 < n then n else 0]

let (one_step @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (f : {f : int iarray | is_first m j w k f}) (a : {a : int | wet m a}) (b : {b : int | wet m b && near j w a b}) :
    {u : unit | at f a = at f b} =
  let n = Iarray.length m in is_first_def m j w k f; all_well_def m j w k f n; wet_inside m a; wet_inside m b; near_back j w a b;
  first_is m j w k f a; first_is m j w k f b;
  let x = if a < b then b else a in let y = if a < b then a else b in
  near_def j w x x; eight j w x y; agree_at m j w f n x; tied_def m j w x y; met_def m j w f x y

(* Two wet pixels with a walk between them have one first pixel. *)
let rec (same_when_walk @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (f : {f : int iarray | is_first m j w k f}) (a : int) (l : int list) (b : {b : int | is_walk m j w a l b}) :
    {u : unit | wet m a && wet m b && at f a = at f b} =
  is_walk_def m j w a l b;
  match l with [] -> () | c :: r -> same_when_walk m j w k f c r b; is_walk_def m j w c r b; one_step m j w k f a c

(* Two wet pixels with one first pixel have a walk between them. *)
let (walk_when_same @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (f : {f : int iarray | is_first m j w k f}) (a : {a : int | wet m a}) (b : {b : int | wet m b && at f a = at f b}) :
    {l : int list | is_walk m j w a l b} =
  first_is m j w k f a; first_is m j w k f b; let r = at f a in
  back m j w k b r; then_on m j w k k a r b; walk_of m j w (Bigint.add k k) a b

(* No pixel of a body comes before its first. *)
let (none_before @ total) (m : map) (j : join) (w : width) (k : Bigint.t) (f : {f : int iarray | is_first m j w k f}) (a : int) (l : int list) (b : {b : int | is_walk m j w a l b}) :
    {u : unit | at f a <= b && wet m (at f a)} =
  same_when_walk m j w k f a l b; first_is m j w k f a; first_is m j w k f b

(* A walk in one map is a walk in every other one with the same wet pixels. *)
let rec (same_walk @ total) (m : int iarray) (p : int iarray) (j : join) (w : int) (a : int) (l : int list) (b : {b : int | is_walk m j w a l b})
    (same : ((i : int) -> {u : unit | wet m i = wet p i}) @ total) : {u : unit | is_walk p j w a l b} =
  is_walk_def m j w a l b; is_walk_def p j w a l b; same a;
  match l with [] -> () | c :: r -> same_walk m p j w c r b (fun i -> same i)

(* There is one answer, and it depends on nothing but which pixels are wet. *)
let (one_answer @ total) (m : map) (p : map) (j : join) (w : width) (k : Bigint.t) (l : Bigint.t) (f : {f : int iarray | is_first m j w k f}) (g : {g : int iarray | is_first p j w l g})
    (same : ((i : int) -> {u : unit | wet m i = wet p i}) @ total) (i : int) : {u : unit | at f i = at g i} =
  first_is m j w k f i; first_is p j w l g i; same i;
  if wet m i then begin
    let a = at f i in let b = at g i in
    first_is p j w l g b; first_is m j w k f a;
    let q = walk_when_same m j w k f i a in same_walk m p j w i q a (fun i -> same i); none_before p j w l g i q a;
    let q = walk_when_same p j w l g i b in same_walk p m j w i q b (fun i -> same i); none_before m j w k f i q b end
  else begin at_def f i; at_def g i;
    let n = Iarray.length m in
    (if 0 <= i && i < n then begin is_first_def m j w k f; all_well_def m j w k f n; good_at m j w k f n i; link_def m j w k i (at f i) end else ());
    let n = Iarray.length p in
    (if 0 <= i && i < n then begin is_first_def p j w l g; all_well_def p j w l g n; good_at p j w l g n i; link_def p j w l i (at g i) end else ()) end
