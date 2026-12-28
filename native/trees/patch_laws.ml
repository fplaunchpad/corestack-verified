(* The patches a second time, entry 217. A place is a row and a column, and it may lie beyond the grid. A patch is a list of places in the
   order of the map, and the laws say which places are in it: those that a walk over trees reaches, and no others. Its area is the sum over the
   list, and its size follows. Nothing here speaks of the first pixel of a patch, of codes for the ground or of sums that are kept. *)
open Walk_spec
open Window_spec
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws

module Land = struct
  type there = Tree | Bare | Unknown
  type place = { r : int; c : int }
  let[@def] on_grid (b : bytes) (p : place) = 0 <= p.r && p.r < rows b && 0 <= p.c && p.c < cols b
  (* What is in a place, by the arguments [gaps] and [outside]. *)
  let[@def] what (b : bytes) (p : place) : there =
    if on_grid b p then
      (match pixel b 0 p.r p.c with 1 -> Tree | 0 -> Bare | _ -> if arg b 2 = 1 then Unknown else Bare)
    else if arg b 3 = 1 then Unknown else Bare

  let[@def] tree (b : bytes) (p : place) = match what b p with Tree -> true | _ -> false
  let[@def] unknown (b : bytes) (p : place) = match what b p with Unknown -> true | _ -> false

  let[@def] same (p : place) (q : place) = p.r = q.r && p.c = q.c
  let[@def] go (p : place) (down : int) (right : int) : place = { r = p.r + down; c = p.c + right }
  (* One of the four places with a common side, or of the four with a common corner. *)
  let[@def] by_side (p : place) (q : place) = same q (go p (-1) 0) || same q (go p 1 0) || same q (go p 0 (-1)) || same q (go p 0 1)
  let[@def] by_corner (p : place) (q : place) = same q (go p (-1) (-1)) || same q (go p (-1) 1) || same q (go p 1 (-1)) || same q (go p 1 1)
  let[@def] neighbours (b : bytes) (p : place) (q : place) = by_side p q || (arg b 1 = 8 && by_corner p q)

  (* From tree to tree over the places of the list. *)
  let[@def] rec walk (b : bytes) (p : place) (over : place list) (q : place) =
    on_grid b p && tree b p && (match over with [] -> same p q | n :: later -> neighbours b p n && walk b n later q)

  (* The places of the list come one after the other in the order of the map, the last one first. So none is there twice. *)
  let[@def] after (p : place) (q : place) = q.r < p.r || (q.r = p.r && q.c < p.c)
  let[@def] rec in_order (l : place list) = match l with [] -> true | p :: later -> (match later with [] -> true | q :: _ -> after p q) && in_order later
  let[@def] rec holds (l : place list) (p : place) = match l with [] -> false | q :: later -> same q p || holds later p

  let[@def] rec land_of (b : bytes) (l : place list) : Bigint.t = match l with [] -> 0Z | p :: later -> Bigint.add (Says.row b p.r 2) (land_of b later)
  (* One of the neighbours of a place is not known. *)
  let[@def] unsure (b : bytes) (p : place) =
    let not_known down right = unknown b (go p down right) in
    not_known (-1) 0 || not_known 1 0 || not_known 0 (-1) || not_known 0 1
    || (arg b 1 = 8 && (not_known (-1) (-1) || not_known (-1) 1 || not_known 1 (-1) || not_known 1 1))
  let[@def] rec any_unsure (b : bytes) (l : place list) = match l with [] -> false | p :: later -> unsure b p || any_unsure b later

  type size = Large | Small | No_trees | Not_known
  let[@def] size (b : bytes) (l : place list) : size = if Bigint.( <= ) (Says.first b 6) (land_of b l) then Large else if any_unsure b l then Not_known else Small
  let[@def] code (s : size) = match s with Large -> 1 | Small -> 0 | No_trees -> 2 | Not_known -> -1_000_000
end
open Land

type on = {b : accepted | entry b = 207 || entry b = 217}
type result = {k : known | (entry k.b = 207 || entry k.b = 217) && sizes_right k && refused k.b === None}
let[@def] num (b : bytes) (p : place) = spot (cols b) p.r p.c

let (known_of @ total) (b : on) (m : {m : made | made_from b m} @ ghost) : {k : result | k.b === b && k.i === m.inner} @ ghost = ghost_ (opened b m; made_right_def b m; { b; i = m.inner })

(* {1 The definition and these words} *)

(* A place on the grid and its pixel. *)
let (at_place @ total) (b : accepted) (p : {p : place | on_grid b p}) : {u : unit | let i = num b p in 0 <= i && i < pixels b && row (cols b) i = p.r && col (cols b) i = p.c} =
  on_grid_def b p; Program.accepted b; maps_def (entry b); num_def b p; pixel_is b 0 p.r p.c
let (place_at @ total) (b : accepted) (i : {i : int | 0 <= i && i < pixels b}) : {p : place | on_grid b p && num b p = i && p === { r = row (cols b) i; c = col (cols b) i }} =
  Program.accepted b; row_def (cols b) i; Patch.row_of b i;
  let p = { r = row (cols b) i; c = col (cols b) i } in Forest.place_is (cols b) i; Forest.B.placed_def (cols b) p.r p.c i; Window.spot_steps (cols b) p.r p.c; num_def b p; on_grid_def b p; p

let (arguments @ total) (b : on) : {u : unit | (arg b 1 = 4 || arg b 1 = 8) && (arg b 2 = 0 || arg b 2 = 1) && (arg b 3 = 0 || arg b 3 = 1) && 1 <= arg b 4 && arg b 4 <= 10_000_000_000_000_000
      && Bigint.of_int (arg b 4) = Says.first b 6 && Patch.patches_asked b} =
  Program.accepted b; arguments_right_def b; yes_no_def (arg b 2); yes_no_def (arg b 3); heads b 6; Patch.patches_asked_def b

let (what_is @ total) (k : result) (p : place) :
    {u : unit | state k.i.ground p.r p.c = (match what k.b p with Tree -> 0 | Bare -> 1 | Unknown -> 2)} =
  let b = k.b in let g = k.i.ground in
  sizes_right_def k; patches_right_def b k.i; ground_right_def b g; arguments b; Program.accepted b; maps_def (entry b);
  what_def b p; on_grid_def b p; state_def g p.r p.c;
  if on_grid b p then begin
    at_place b p; num_def b p; let i = num b p in allowed_is b 0 p.r p.c; Made.known_at (is_ground b) g.t (pixels b) i; is_ground_def b i (at g.t i); ground_def b i;
    let v = pixel b 0 p.r p.c in Rule_spec.filled_def (arg b 2) v; Rule_spec.missing_def (Rule_spec.filled (arg b 2) v); Rule_spec.missing_def v end
  else ()

(* Trees are the pixels over which the patches are looked for. *)
let (own_is @ total) (k : result) (p : {p : place | on_grid k.b p}) : {u : unit | wet k.i.own (num k.b p) = tree k.b p} =
  let b = k.b in let g = k.i.ground in let i = num b p in
  sizes_right_def k; patches_right_def b k.i; ground_right_def b g; what_is k p; tree_def b p; state_def g p.r p.c; on_grid_def b p; at_place b p; num_def b p;
  Made.known_at (is_own g.t) k.i.own (pixels b) i; is_own_def g.t i (at k.i.own i); wet_def k.i.own i

let (near_is @ total) (b : on) (p : {p : place | on_grid b p}) (q : {q : place | on_grid b q}) : {u : unit | near (join_of b) (cols b) (num b p) (num b q) = neighbours b p q} =
  at_place b p; at_place b q; join_of_def b; arguments b; near_def (join_of b) (cols b) (num b p) (num b q);
  neighbours_def b p q; by_side_def p q; by_corner_def p q;
  let to_ (d : int) (e : int) : {u : unit | same q (go p d e) = (q.r = p.r + d && q.c = p.c + e)} = go_def p d e; same_def q (go p d e) in
  to_ (-1) 0; to_ 1 0; to_ 0 (-1); to_ 0 1; to_ (-1) (-1); to_ (-1) 1; to_ 1 (-1); to_ 1 1

(* {1 The places of a patch} *)

(* Those of the first [n] pixels whose first pixel is [q], as places. *)
let[@def] rec members (b : bytes) (first : int iarray) (q : int) (n : int) : place list =
  if 0 < n then (let i = n - 1 in if at first i = q then { r = row (cols b) i; c = col (cols b) i } :: members b first q i else members b first q i) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] patch (k : known) (p : place) : place list = members k.b k.i.first (at k.i.first (num k.b p)) (pixels k.b)

let rec (members_in @ total) (b : accepted) (first : int iarray) (q : int) (n : {n : int | n <= pixels b}) (p : {p : place | on_grid b p}) :
    {u : unit | holds (members b first q n) p = (num b p < n && at first (num b p) = q)} =
  members_def b first q n; at_place b p; holds_def [] p;
  if 0 < n then begin
    let i = n - 1 in let x = place_at b i in members_in b first q i p; let l = members b first q i in holds_def (x :: l) p; same_def x p; num_def b x; num_def b p end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (members_on @ total) (b : accepted) (first : int iarray) (q : int) (n : {n : int | n <= pixels b}) (p : {p : place | holds (members b first q n) p}) : {u : unit | on_grid b p} =
  members_def b first q n; holds_def [] p;
  if 0 < n then begin
    let i = n - 1 in let x = place_at b i in let l = members b first q i in holds_def (x :: l) p; same_def x p; on_grid_def b x; on_grid_def b p;
    if at first i = q && same x p then () else members_on b first q i p end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (order_is @ total) (b : accepted) (p : {p : place | on_grid b p}) (q : {q : place | on_grid b q && num b q < num b p}) : {u : unit | after p q} =
  after_def p q; Program.accepted b; on_grid_def b p; on_grid_def b q; num_def b p; num_def b q; let d = cols b in
  Window.spot_steps d p.r p.c; Window.spot_steps d q.r q.c; Window.spot_steps d p.r 0; Window.spot_steps d q.r 0;
  if p.r < q.r then begin Window.Nearer.grows 0Z (Bigint.of_int (q.r - p.r - 1)) (Bigint.of_int d) end else ()
let rec (members_order @ total) (b : accepted) (first : int iarray) (q : int) (n : {n : int | n <= pixels b}) :
    {u : unit | let l = members b first q n in in_order l && (match l with [] -> true | x :: _ -> on_grid b x && num b x < n)} =
  members_def b first q n; in_order_def [];
  if 0 < n then begin
    let i = n - 1 in let x = place_at b i in members_order b first q i; let l = members b first q i in in_order_def (x :: l);
    match l with [] -> () | y :: _ -> order_is b x y end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (members_area @ total) (b : on) (first : int iarray) (q : int) (n : {n : int | n <= pixels b}) : {u : unit | patch_area b first q n = land_of b (members b first q n)} =
  members_def b first q n; patch_area_def b first q n; land_of_def b [];
  if 0 < n then begin
    let i = n - 1 in let x = place_at b i in members_area b first q i; let l = members b first q i in land_of_def b (x :: l);
    Program.accepted b; on_ground_def (entry b); on_grid_def b x; ground_is b x.r end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (unsure_is @ total) (k : result) (p : {p : place | on_grid k.b p}) : {u : unit | doubtful k.i.ground (join_of k.b) (num k.b p) = unsure k.b p} =
  let b = k.b in let g = k.i.ground in at_place b p; arguments b; join_of_def b; doubtful_def g (join_of b) (num b p); unsure_def b p;
  sizes_right_def k; patches_right_def b k.i; ground_right_def b g;
  let one (d : int) (e : int) : {u : unit | unknown b (go p d e) = (state g (p.r + d) (p.c + e) = 2)} = go_def p d e; let q = go p d e in unknown_def b q; what_is k q in
  one (-1) 0; one 1 0; one 0 (-1); one 0 1; one (-1) (-1); one (-1) 1; one 1 (-1); one 1 1
let rec (members_unsure @ total) (k : result) (q : int) (n : {n : int | n <= pixels k.b}) :
    {u : unit | patch_open k.i.ground (join_of k.b) k.i.first q n = any_unsure k.b (members k.b k.i.first q n)} =
  let b = k.b in let first = k.i.first in
  members_def b first q n; patch_open_def k.i.ground (join_of b) first q n; any_unsure_def b [];
  if 0 < n then begin
    let i = n - 1 in let x = place_at b i in members_unsure k q i; let l = members b first q i in any_unsure_def b (x :: l); unsure_is k x end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Walks} *)

let[@def] rec nums (b : bytes) (l : place list) : int list = match l with [] -> [] | p :: later -> num b p :: nums b later
let (same_one @ total) (p : place) (q : {q : place | same p q}) : {u : unit | p === q} = same_def p q
let (beside_on @ total) (b : bytes) (p : place) (l : place list) (q : {q : place | walk b p l q}) : {u : unit | on_grid b p && tree b p} = walk_def b p l q

let rec (walk_there @ total) (k : result) (p : place) (l : place list) (q : {q : place | walk k.b p l q}) : {u : unit | on_grid k.b p && on_grid k.b q && is_walk k.i.own (join_of k.b) (cols k.b) (num k.b p) (nums k.b l) (num k.b q)} =
  let b = k.b in walk_def b p l q; nums_def b l; is_walk_def k.i.own (join_of b) (cols b) (num b p) (nums b l) (num b q); own_is k p;
  match l with [] -> same_one p q | n :: later -> walk_there k n later q; near_is b p n

let rec (walk_back @ total) (k : result) (p : {p : place | on_grid k.b p}) (l : int list) (q : {q : place | on_grid k.b q && is_walk k.i.own (join_of k.b) (cols k.b) (num k.b p) l (num k.b q)}) :
    {o : place list | walk k.b p o q} =
  let b = k.b in let m = k.i.own in let j = join_of b in let w = cols b in is_walk_def m j w (num b p) l (num b q); own_is k p;
  match l with
  | [] -> walk_def b p [] q; at_place b p; at_place b q; same_def p q; []
  | n :: later ->
    is_walk_def m j w n later (num b q); Forest.wet_inside m n; sizes_right_def k; patches_right_def b k.i; let x = place_at b n in
    let o = walk_back k x later q in near_is b p x; walk_def b p (x :: o) q; x :: o

(* {1 The laws of a patch}  [p] is a place with a tree. *)

(* What a walk reaches from [p] is in the patch. *)
let (reached_is_in @ total) (k : result) (p : place) (l : place list) (q : {q : place | walk k.b p l q}) : {u : unit | holds (patch k p) q} =
  let b = k.b in walk_there k p l q; patch_def k p; sizes_right_def k; patches_right_def b k.i; at_place b p; at_place b q; Program.accepted b;
  Forest.same_when_walk k.i.own (join_of b) (cols b) k.i.steps k.i.first (num b p) (nums b l) (num b q);
  members_in b k.i.first (at k.i.first (num b p)) (pixels b) q
(* What is in the patch is reached by a walk from [p]. *)
let (in_is_reached @ total) (k : result) (p : {p : place | on_grid k.b p && tree k.b p}) (q : {q : place | holds (patch k p) q}) : {l : place list | walk k.b p l q} =
  let b = k.b in patch_def k p; sizes_right_def k; patches_right_def b k.i; at_place b p; Program.accepted b; let f = k.i.first in let a = at f (num b p) in
  members_on b f a (pixels b) q; members_in b f a (pixels b) q; own_is k p; at_place b q;
  Forest.first_is k.i.own (join_of b) (cols b) k.i.steps f (num b p); Forest.first_is k.i.own (join_of b) (cols b) k.i.steps f (num b q);
  let l = Forest.walk_when_same k.i.own (join_of b) (cols b) k.i.steps f (num b p) (num b q) in walk_back k p l q
(* No place is in it twice. *)
let (once @ total) (k : result) (p : place) : {u : unit | in_order (patch k p)} = patch_def k p; Program.accepted k.b; members_order k.b k.i.first (at k.i.first (num k.b p)) (pixels k.b)

(* The size of what is in a place, from its patch. *)
let[@def] size_in (k : known) (p : place) : size = match what k.b p with Tree -> size k.b (patch k p) | Bare -> No_trees | Unknown -> Not_known
let (size_is @ total) (k : result) (p : {p : place | on_grid k.b p}) : {u : unit | at k.i.sizes (num k.b p) = code (size_in k p)} =
  let b = k.b in let i = num b p in at_place b p; sizes_right_def k; patches_right_def b k.i; ground_right_def b k.i.ground; Program.accepted b;
  Made.known_at (is_size k) k.i.sizes (pixels b) i; is_size_def k i (at k.i.sizes i); size_at_def b k.i.ground k.i.first i; size_in_def k p; code_def (size_in k p);
  what_is k p; state_def k.i.ground p.r p.c; on_grid_def b p; num_def b p;
  let q = at k.i.first i in patch_def k p; members_area b k.i.first q (pixels b); members_unsure k q (pixels b); size_def b (patch k p); arguments b;
  size_of_def (arg b 4) (patch_area b k.i.first q (pixels b)) (patch_open k.i.ground (join_of b) k.i.first q (pixels b))

(* The result of the program for 217: 1, 0, 2 or -1,000,000. *)
let (size_told @ total) (b : {b : on | entry b = 217}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let k = known_of b m in out m r c = code (size_in k { r; c }) && m.h = rows b && m.d = cols b} = ghost_ (
  let k = known_of b m in let p = { r; c } in on_grid_def b p; size_is k p; opened b m; made_right_def b m; out_def m r c; num_def b p; out_rows_def b; out_cols_def b)
