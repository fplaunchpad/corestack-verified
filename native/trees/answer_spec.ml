(* What a right answer to an input file is, for each entry of the catalogue. Definition. *)
open Walk_spec
open Window_spec
open Rule_spec
open File_spec

(* {1 Entry 216}  A pixel of the new grid holds two and a half rows and columns of the old one. *)

let[@def] new_side (n : int) = Int.Refined.div (2 * n + 4) 5
(* The first old row or column of the new one [k], and in half pixels how much of the one [o] places after it is inside. *)
let[@def] old_first (k : int) = Int.Refined.div (5 * k) 2
let[@def] halves (k : int) (o : int) = if o = (if Int.Refined.rem k 2 = 0 then 2 else 0) then 1 else 2
let[@def] part_at (b : bytes) (r : int) (c : int) (i : int) (j : int) : part =
  let y = old_first r + i in let x = old_first c + j in
  { v = (if y < rows b && x < cols b then (let v = cell b 0 (spot (cols b) y x) in if arg b 2 = 1 then v else known v) else -1_000_000);
    quarters = (if halves r i = 1 then halves c j else 2 * halves c j) }
let[@def] nine (b : bytes) (r : int) (c : int) : part list =
  let at i j = part_at b r c i j in [at 0 0; at 0 1; at 0 2; at 1 0; at 1 1; at 1 2; at 2 0; at 2 1; at 2 2]

(* {1 The entries that look at one pixel, and 216} *)

let[@def] out_rows (b : bytes) = if entry b = 216 then new_side (rows b) else rows b
let[@def] out_cols (b : bytes) = if entry b = 216 then new_side (cols b) else cols b
let[@def] out_pixels (b : bytes) = if entry b = 216 then whole (Bigint.( * ) (Bigint.of_int (out_rows b)) (Bigint.of_int (out_cols b))) else pixels b

let[@def] alone (b : bytes) (p : int) =
  let e = entry b in let x = arg b 1 in let y = arg b 2 in let z = arg b 3 in
  let u = cell b 0 p in
  if e = 182 then glc u
  else if e = 206 then years x y u (cell b 1 p) (cell b 2 p)
  else if e = 210 then contexts x u (cell b 1 p) (cell b 2 p)
  else if e = 212 then canopy x y z u (cell b 1 p)
  else if e = 213 then overall x y z u (cell b 1 p) (cell b 2 p)
  else if e = 218 then change u (cell b 1 p)
  else coarser x y (nine b (row (out_cols b) p) (col (out_cols b) p))
let[@def] is_alone (b : bytes) (p : int) (v : int) = v = alone b p

(* {1 What is found on the way}

   [ground] is what is in each place; for 209 these are the shrubs. [own] is the map of the patches. [first] has the first pixel of the patch of
   each tree, to which a walk needs at most [steps]. [sizes] are those of the patches. [among] says which trees are among shrubs. *)
type inner = { ground : field; own : int iarray; first : int iarray; steps : Bigint.t; sizes : int iarray; among : field }
(* A file with what is found in it. It is there for the proof alone. *)
type known = { b : bytes; i : inner }

(* {1 Patches, entries 217 and 207} *)

let[@def] join_of (b : bytes) : join = if arg b 1 = 8 then Corner else Side

(* What is there: 0 trees, 1 no trees, 2 not known. *)
let[@def] ground (b : bytes) (p : int) = let v = filled (arg b 2) (cell b 0 p) in if missing v then 2 else if v = 1 then 0 else 1
let[@def] is_ground (b : bytes) (p : int) (v : int) = v = ground b p
let[@def] ground_right (b : bytes) (g : field) =
  g.rows = rows b && g.cols = cols b && g.out = (if arg b 3 = 0 then 1 else 2) && Iarray.length g.t = pixels b && Fill.every (is_ground b) g.t 0 (pixels b)

(* The map in which the patches are found: a tree has its own place, and any other pixel -1. *)
let[@def] is_own (t : int iarray) (p : int) (v : int) = v = (if at t p = 0 then p else -1)

(* One of the neighbours is not known. *)
let[@def] doubtful (g : field) (j : join) (p : int) =
  let r = row g.cols p in let c = col g.cols p in
  state g (r - 1) c = 2 || state g (r + 1) c = 2 || state g r (c - 1) = 2 || state g r (c + 1) = 2
  || (match j with Side -> false | Corner -> state g (r - 1) (c - 1) = 2 || state g (r - 1) (c + 1) = 2 || state g (r + 1) (c - 1) = 2 || state g (r + 1) (c + 1) = 2)

(* The area of those of the first [n] pixels whose patch begins at pixel [q], and whether one of them has a doubtful neighbour. *)
let[@def] rec patch_area (b : bytes) (first : int iarray) (q : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.( + ) (patch_area b first q (n - 1)) (if at first (n - 1) = q then Bigint.of_int (area b (row (cols b) (n - 1))) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec patch_open (g : field) (j : join) (first : int iarray) (q : int) (n : int) : bool =
  if 0 < n then patch_open g j first q (n - 1) || (at first (n - 1) = q && doubtful g j (n - 1)) else false
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] size_of (least : int) (area : Bigint.t) (doubt : bool) = if Bigint.( <= ) (Bigint.of_int least) area then 1 else if doubt then -1_000_000 else 0
let[@def] size_at (b : bytes) (g : field) (first : int iarray) (p : int) =
  let v = at g.t p in
  if v = 2 then -1_000_000 else if v = 1 then 2
  else size_of (arg b 4) (patch_area b first (at first p) (pixels b)) (patch_open g (join_of b) first (at first p) (pixels b))
let[@def] is_size (k : known) (p : int) (v : int) = v = size_at k.b k.i.ground k.i.first p

(* {1 The ring} *)

let[@def] lens_at (b : bytes) (shape : shape) (r : int) : lens = { shape; far = arg b 5; w = width b r; h = height b r }
(* What follows from the number of places that say yes and of those that are not known. *)
let[@def] some_of (yes : int) (n : int) (unknown : int) = if 0 < n then yes else if 0 < unknown then -1_000_000 else 0
let[@def] ring_at (b : bytes) (g : field) (sizes : int iarray) (p : int) =
  let r = row g.cols p in let c = col g.cols p in let e = lens_at b Near r in let s = at sizes p in
  if missing s then -1_000_000 else if s <> 1 then 0 else some_of 1 (count g e r c (Is 1)) (count g e r c (Is 2))
let[@def] is_ring (k : known) (p : int) (v : int) = v = ring_at k.b k.i.ground k.i.sizes p

(* {1 Trees among shrubs, entry 209} *)

(* What is there: 1 shrubs, 2 not known, 0 anything else. *)
let[@def] shrub (b : bytes) (p : int) = let v = known (cell b 0 p) in if missing v then (if arg b 2 = 0 then 0 else 2) else if v = 12 then 1 else 0
let[@def] is_shrub (b : bytes) (p : int) (v : int) = v = shrub b p
let[@def] beyond (b : bytes) = if arg b 3 = 0 then 0 else 2
let[@def] shrubs_right (b : bytes) (g : field) =
  g.rows = rows b && g.cols = cols b && g.out = beyond b && Iarray.length g.t = pixels b && Fill.every (is_shrub b) g.t 0 (pixels b)

(* Among shrubs: 1 yes, 0 no, 2 not known. *)
let[@def] more_than_half (n : int) (s : int) (u : int) = if n < 2 * s then 1 else if 2 * (s + u) <= n then 0 else 2
let[@def] among_at (b : bytes) (g : field) (p : int) =
  let r = row g.cols p in let c = col g.cols p in let e = lens_at b Round r in
  if at g.t p = 2 then 2 else if has_trees (cell b 0 p) then more_than_half (count g e r c All) (count g e r c (Is 1)) (count g e r c (Is 2)) else 0
let[@def] is_among (k : known) (p : int) (v : int) = v = among_at k.b k.i.ground p
let[@def] among_right (k : known) =
  let a = k.i.among in let b = k.b in a.rows = rows b && a.cols = cols b && a.out = beyond b && Iarray.length a.t = pixels b && Fill.every (is_among k) a.t 0 (pixels b)

let[@def] context_at (b : bytes) (g : field) (a : field) (p : int) =
  let r = row g.cols p in let c = col g.cols p in let e = lens_at b Round r in let v = at a.t p in
  if at g.t p = 1 then some_of 2 (count a e r c (Is 1)) (count a e r c (Is 2)) else if v = 2 then -1_000_000 else v
let[@def] is_context (k : known) (p : int) (v : int) = v = context_at k.b k.i.ground k.i.among p

(* {1 Answers} *)

type made = { h : int; d : int; out : int iarray; inner : inner @@ ghost }
type answer = Refused of reason | Made of made

let[@def] patches_right (b : bytes) (i : inner) =
  ground_right b i.ground && Iarray.length i.own = pixels b && Fill.every (is_own i.ground.t) i.own 0 (pixels b)
  && Forest.is_first i.own (join_of b) (cols b) i.steps i.first
(* The patches and their sizes. *)
let[@def] sizes_right (k : known) = patches_right k.b k.i && Iarray.length k.i.sizes = pixels k.b && Fill.every (is_size k) k.i.sizes 0 (pixels k.b)
let[@def] made_right (b : bytes) (m : made) : bool @ ghost = ghost_ (
  let e = entry b in let i = m.inner in let k = { b; i } in let n = out_pixels b in
  m.h = out_rows b && m.d = out_cols b && Iarray.length m.out = n && 0 < n && n <= 1_000_000_000
  && (if e = 217 then sizes_right k && m.out === i.sizes
      else if e = 207 then sizes_right k && Fill.every (is_ring k) m.out 0 n
      else if e = 209 then shrubs_right b i.ground && among_right k && Fill.every (is_context k) m.out 0 n
      else Fill.every (is_alone b) m.out 0 n))
let[@def] right (b : bytes) (a : answer) : bool @ ghost = ghost_ (
  match refused b, a with
  | Some why, Refused said -> why === said
  | None, Made m -> made_right b m
  | _ -> false)

(* {1 What is written} *)

(* The four bytes of a number, the lowest first. *)
let[@def] low (v : int) = Int.Refined.rem v 256
let[@def] rest (v : int) = Int.Refined.div v 256
let[@def] four (v : int) : int list =
  let v = if v < 0 then v + 4_294_967_296 else v in
  [low v; low (rest v); low (rest (rest v)); low (rest (rest (rest v)))]

(* The line of the page, as the codes of its characters: [made], the rows and the columns of the result, or [refused] and the reason. *)
let[@def] name (why : reason) : int list =
  match why with
  | Entry -> [101; 110; 116; 114; 121]  (* entry *)
  | Grid -> [103; 114; 105; 100]  (* grid *)
  | Argument -> [97; 114; 103; 117; 109; 101; 110; 116]  (* argument *)
  | Length -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Row -> [114; 111; 119]  (* row *)
  | Value -> [118; 97; 108; 117; 101]  (* value *)
let[@def] page (a : answer) : int list =
  match a with
  | Refused why -> Words.append [114; 101; 102; 117; 115; 101; 100; 32] (Words.append (name why) [10])
  | Made m -> Words.append [109; 97; 100; 101; 32] (Digits.written (Bigint.of_int m.h) (32 :: Digits.written (Bigint.of_int m.d) [10]))
