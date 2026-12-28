(* The code for the patches and their ring. *)
open Walk_spec
open Window_spec
open Rule_spec
open File_spec
open File
open Answer_spec
open Tally
open Borrow_iarray

let[@inline] (item @ total) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a}) : {v : int | v = at a i} = ghost_ (at_def a i); Iarray.Refined.get a i

type good = {b : bytes | 0 < rows b && rows b <= 1_000_000_000 && 0 < cols b && cols b <= 1_000_000_000 && 0 < pixels b && pixels b <= 1_000_000_000
  && Bigint.equal (Bigint.of_int (pixels b)) (Size.places b)}

(* The row and the column of a pixel, and the pixel as a place. *)
let (place @ total) (b : good) (g : {g : field | g.rows = rows b && g.cols = cols b && Iarray.length g.t = pixels b}) (p : {p : int | 0 <= p && p < pixels b}) :
    {u : unit | let r = row g.cols p in let c = col g.cols p in 0 <= r && r < g.rows && 0 <= c && c < g.cols && spot g.cols r c = p && Window.Grid.fits g} =
  let w = g.cols in Window.Grid.fits_def g; Size.places_def b; Forest.place_is w p; Forest.B.placed_def w (row w p) (col w p) p;
  Window.Grid.row_low (Bigint.of_int (row w p)) (Bigint.of_int w) (Bigint.of_int (col w p)) (Bigint.of_int g.rows);
  Window.spot_steps w (row w p) (col w p)

(* {1 What is in each place} *)

let (ground_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (room : {a : int iarray | Iarray.length a = pixels (View.contents s)}) : {g : field | ground_right (View.contents s) g} =
  let b = ghost_ (View.contents s) in
  ghost_ (is_job_def b j);
  let t = Made.table is_ground (ghost_ b) j.n (fun p ->
    let v = cell_of s j 0 p in ghost_ (ground_def b p; filled_def (arg b 2) v; missing_def v; missing_def (filled (arg b 2) v));
    let v = if v = -1_000_000 then (if j.y = 0 then 1 else 2) else if v = 1 then 0 else 1 in ghost_ (is_ground_def b p v); v) room in
  let g = { t; rows = j.h; cols = j.d; out = if j.z = 0 then 1 else 2 } in
  ghost_ (ground_right_def b g); g

let (own_of @ total) (g : field) (n : {n : int | n = Iarray.length g.t}) (room : {a : int iarray | Iarray.length a = n}) :
    {m : int iarray | Iarray.length m = n && Fill.every (is_own g.t) m 0 n} =
  Made.table is_own (ghost_ g.t) n (fun p -> let v = if item g.t p = 0 then p else -1 in ghost_ (is_own_def g.t p v); v) room

let rec (own_good @ total) (t : int iarray) (m : {m : int iarray | Iarray.length m = Iarray.length t && Iarray.length t <= 1_000_000_000 && Fill.every (is_own t) m 0 (Iarray.length t)}) (j : join) (w : int)
    (n : {n : int | n <= Iarray.length t}) : {u : unit | Forest.good m j w 0Z m n} =
  Forest.good_def m j w 0Z m n;
  if 0 < n then begin
    let i = n - 1 in Made.known_at (is_own t) m (Iarray.length t) i; is_own_def t i (at m i);
    Forest.wet_inside m i; Forest.link_def m j w 0Z i (at m i); reach_def m j w 0Z i i; own_good t m j w i end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The areas}  See tally.ml. *)

let[@inline] (state_of @ total) (g : {g : field | 0 < g.cols && g.cols <= 1_000_000_000 && 0 < g.rows && g.rows <= 1_000_000_000}) (r : {r : int | -1 <= r && r <= g.rows})
    (first : {f : int | f = spot g.cols r 0}) (c : {c : int | -1 <= c && c <= g.cols}) : {v : int | v = state g r c} =
  ghost_ (state_def g r c; Window.spot_steps g.cols r c);
  if 0 <= r && r < g.rows && 0 <= c && c < g.cols then at g.t (first + c) else g.out

let (doubtful_of @ total) (b : good @ ghost) (g : {g : field | g.rows = rows b && g.cols = cols b && Iarray.length g.t = pixels b}) (j : join) (p : {p : int | 0 <= p && p < pixels b}) (r : {r : int | r = row g.cols p}) :
    {t : bool | t = doubtful g j p} =
  let w = g.cols in
  let c = (ghost_ (col_def w p); Int.Refined.rem p w) in
  ghost_ (doubtful_def g j p; place b g p; Window.spot_steps w r c; Window.spot_below w r; Window.spot_below w (r - 1));
  let here = p - c in let up = here - w in let down = here + w in
  state_of g (r - 1) up c = 2 || state_of g (r + 1) down c = 2 || state_of g r here (c - 1) = 2 || state_of g r here (c + 1) = 2
  || (match j with Side -> false | Corner -> state_of g (r - 1) up (c - 1) = 2 || state_of g (r - 1) up (c + 1) = 2 || state_of g (r + 1) down (c - 1) = 2 || state_of g (r + 1) down (c + 1) = 2)

let rec (area_above @ total) (b : bytes) (n : {n : int | rows_right b n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | 1_000 <= width b r && width b r <= 1_000_000 && 1_000 <= height b r && height b r <= 1_000_000 && 1 <= area b r && area b r <= 100_000_000_000} =
  rows_right_def b n; if r = n - 1 then () else area_above b (n - 1) r
[@@decreases let n : int = n in if 0 < n then n else 0]

type sound = {b : good | rows_right b (rows b)}
let[@def] about (k : part) = 0 <= k.n && k.n < pixels k.file && k.field.rows = rows k.file && k.field.cols = cols k.file && Iarray.length k.field.t = pixels k.file
let (row_of @ total) (b : good) (p : {p : int | 0 <= p && p < pixels b}) : {u : unit | 0 <= row (cols b) p && row (cols b) p < rows b} =
  let w = cols b in Size.places_def b; Forest.place_is w p; Forest.B.placed_def w (row w p) (col w p) p;
  Window.Grid.row_low (Bigint.of_int (row w p)) (Bigint.of_int w) (Bigint.of_int (col w p)) (Bigint.of_int (rows b))

let rec (area_positive @ total) (b : sound) (first : int iarray) (q : int) (n : {n : int | n <= pixels b}) : {u : unit | Bigint.( <= ) 0Z (patch_area b first q n)} =
  patch_area_def b first q n; if 0 < n then begin row_of b (n - 1); area_above b (rows b) (row (cols b) (n - 1)); area_positive b first q (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The place of the patch of the next pixel changes, *)
let (sum_here @ total) (k : {k : part | about k && rows_right k.file (rows k.file)}) (b : {b : sound | b === k.file}) (q : {q : int | q = at k.begin_ k.n}) (v : {v : int | (is_sum k) q v}) :
    {u : unit | (is_sum { k with n = k.n + 1 }) q (added v (area b (row (cols b) k.n)) (doubtful k.field k.join k.n))} =
  let k1 = { k with n = k.n + 1 } in let more = area b (row (cols b) k.n) in let doubt = doubtful k.field k.join k.n in
  about_def k; row_of b k.n; area_above b (rows b) (row (cols b) k.n); area_positive b k.begin_ q k.n;
  is_sum_def k q v; is_sum_def k1 q (added v more doubt); added_def v more doubt;
  patch_area_def b k.begin_ q (k.n + 1); patch_open_def k.field k.join k.begin_ q (k.n + 1);
  let a = patch_area b k.begin_ q k.n in let c = patch_area b k.begin_ q (k.n + 1) in
  coded_def a (patch_open k.field k.join k.begin_ q k.n); coded_def c (patch_open k.field k.join k.begin_ q (k.n + 1)); capped_def a; capped_def c; whole_def a; whole_def c
(* and every other place stays. *)
let (sum_there @ total) (k : {k : part | about k}) (q : {q : int | q <> at k.begin_ k.n}) (v : int) : {u : unit | (is_sum { k with n = k.n + 1 }) q v = (is_sum k) q v} =
  let k1 = { k with n = k.n + 1 } in about_def k; is_sum_def k q v; is_sum_def k1 q v; patch_area_def k.file k.begin_ q (k.n + 1); patch_open_def k.field k.join k.begin_ q (k.n + 1)

let rec (sums_put @ total) (k : {k : part | about k}) (a : int iarray) (q : {q : int | q = at k.begin_ k.n}) (v : {v : int | (is_sum { k with n = k.n + 1 }) q v || q < 0}) (n : {n : int | n <= Iarray.length a})
    (from : {f : int | 0 <= f && Fill.every (is_sum k) a f n}) : {u : unit | Fill.every (is_sum { k with n = k.n + 1 }) (Vox_iarray.updated a q v) from n} =
  let k1 = { k with n = k.n + 1 } in let c = Vox_iarray.updated a q v in
  Fill.every_def (is_sum k) a from n; Fill.every_def (is_sum k1) c from n;
  if from < n then begin
    Vox_iarray.updated_read a q v from; Vox_iarray.at_get a from; (if from = q then () else sum_there k from (at a from)); at_def a from; sums_put k a q v n (from + 1) end
  else ()
[@@decreases let n : int = n in let f : int = from in if f < n then n - f else 0]
let rec (sums_stay @ total) (k : {k : part | about k}) (a : int iarray) (n : {n : int | n <= Iarray.length a && (at k.begin_ k.n < 0 || n <= at k.begin_ k.n)})
    (from : {f : int | 0 <= f && Fill.every (is_sum k) a f n}) : {u : unit | Fill.every (is_sum { k with n = k.n + 1 }) a from n} =
  let k1 = { k with n = k.n + 1 } in
  Fill.every_def (is_sum k) a from n; Fill.every_def (is_sum k1) a from n;
  if from < n then begin Vox_iarray.at_get a from; at_def a from; sum_there k from (at a from); sums_stay k a n (from + 1) end else ()
[@@decreases let n : int = n in let f : int = from in if f < n then n - f else 0]

let (sums_start @ total) (k : {k : part | k.n = 0}) (q : int) (v : {v : int | v = 0}) : {u : unit | (is_sum k) q v} =
  is_sum_def k q v; patch_area_def k.file k.begin_ q 0; patch_open_def k.field k.join k.begin_ q 0; coded_def 0Z false; capped_def 0Z; whole_def 0Z

let rec (add_up @ total) (s : string) (k : {k : part | k.file === View.contents s && 0 <= k.n && k.n <= pixels k.file} @ ghost) (b : {b : sound | b === View.contents s} @ ghost) (w : {w : int | w = cols b})
    (g : {g : field | g === k.field && g.rows = rows b && g.cols = w && Iarray.length g.t = pixels b}) (j : {j : join | j === k.join})
    (first : {f : int iarray | f === k.begin_ && Iarray.length f = pixels b}) (n : {n : int | n = pixels b}) (p : {p : int | p = k.n})
    (a : {a : int Owned_array.t | summed_up k (Owned_array.contents a)} @ unique) :
    {r : int Owned_array.t | summed_up { k with n } (Owned_array.contents r)} @ unique =
  if p = n then a else begin
    let q = item first p in let next = ghost_ { k with n = k.n + 1 } in
    ghost_ (about_def k; summed_up_def k (Owned_array.contents (borrow_ a)));
    if 0 <= q && q < n then begin
      let r = (ghost_ (row_def w p); Int.Refined.div p w) in
      let v = Trees.read (borrow_ a) q in
      let v1 = added v (area_of s r) (doubtful_of (ghost_ b) g j p r) in
      ghost_ (let c = Owned_array.contents (borrow_ a) in Made.known_at (is_sum k) c n q; sum_here k b q v; sums_put k c q v1 n 0; Vox_iarray.updated_length c q v1; summed_up_def next (Vox_iarray.updated c q v1));
      add_up s next (ghost_ b) w g j first n (p + 1) (Owned_array.set_int a q v1) end
    else begin
      ghost_ (let c = Owned_array.contents (borrow_ a) in sums_stay k c n 0; summed_up_def next c);
      add_up s next (ghost_ b) w g j first n (p + 1) a end
  end
[@@decreases let n : int = n in let p : int = p in n - p]

(* {1 The sizes} *)

type rooms = { cells : int iarray; more : int iarray; lists : int list iarray }
let[@def] room_for (b : bytes) (r : rooms) = Iarray.length r.cells = pixels b && Iarray.length r.more = pixels b + 1 && Iarray.length r.lists = rows b

(* The size from the code of the sum. *)
let (size_from @ total) (least : {l : int | 1 <= l && l <= 10_000_000_000_000_000}) (area : {a : Bigint.t | Bigint.( <= ) 0Z a} @ ghost) (doubt : bool @ ghost) (v : {v : int | v = coded area doubt}) :
    {r : int | r = size_of least area doubt} =
  ghost_ (coded_def area doubt; capped_def area; whole_def area; size_of_def least area doubt);
  if v < 0 then (if least <= -1 - v then 1 else -1_000_000) else if least <= v then 1 else 0

(* The arguments of 207 and 217 are in their ranges. *)
let[@def] patches_asked (b : bytes) = 1 <= arg b 4 && arg b 4 <= 10_000_000_000_000_000

type sized = { ground_ : field; sizes_ : int iarray; all : inner @@ ghost }
let[@def] is_sized (b : bytes) (r : sized) : bool @ ghost = ghost_ (sizes_right { b; i = r.all } && r.ground_ === r.all.ground && r.sizes_ === r.all.sizes)

let (sizes_of @ total) (s : string) (b : {b : sound | b === View.contents s && patches_asked b} @ ghost) (j : {j : job | is_job (View.contents s) j}) (r : {r : rooms | room_for (View.contents s) r}) :
    {k : sized | is_sized (View.contents s) k} =
  ghost_ (is_job_def b j; room_for_def b r; patches_asked_def b);
  let n = j.n in let w = j.d in
  let g = ground_of s j r.cells in
  ghost_ (ground_right_def b g; join_of_def b);
  let join = if j.x = 8 then Corner else Side in
  let own = own_of g n r.cells in
  ghost_ (own_good g.t own join w n);
  let found = Trees.firsts own join w in
  let first = found.first in
  ghost_ (Forest.first_is own join w found.steps first 0);
  let k = ghost_ { file = b; field = g; join; begin_ = first; n = 0 } in
  let start = Made.table is_sum (ghost_ k) n (fun q -> ghost_ (sums_start k q 0); 0) r.cells in
  ghost_ (summed_up_def k start);
  let sums = Owned_array.into_iarray (add_up s (ghost_ k) (ghost_ b) w g join first n 0 (Owned_array.of_iarray start)) in
  let all = ghost_ { k with n } in
  ghost_ (summed_up_def all sums);
  let known = ghost_ { b; i = { ground = g; own; first; steps = found.steps; sizes = own; among = g } } in
  let sizes = Made.table is_size (ghost_ known) n (fun p ->
    let v = item g.t p in
    ghost_ (is_size_def known p (size_at b g first p); size_at_def b g first p; Made.known_at (is_ground b) g.t n p; is_ground_def b p v; ground_def b p;
      Made.known_at (is_own g.t) own n p; is_own_def g.t p (at own p); Forest.wet_inside own p; Forest.first_is own join w found.steps first p);
    if v = 2 then -1_000_000 else if v = 1 then 2
    else begin
      let q = item first p in
      ghost_ (Forest.wet_inside own q; Made.known_at (is_sum all) sums n q; is_sum_def all q (at sums q); area_positive b first q n);
      size_from j.least (ghost_ (patch_area b first q n)) (ghost_ (patch_open g join first q n)) (item sums q) end) r.cells in
  let i = ghost_ { ground = g; own; first; steps = found.steps; sizes; among = g } in
  let r = { ground_ = g; sizes_ = sizes; all = ghost_ i } in
  ghost_ (let k1 = { b; i } in patches_right_def b i; sizes_right_def k1;
    Fill.every_from (is_size k1) sizes 0 n (fun p -> Vox_iarray.at_get sizes p; Made.known_at (is_size known) sizes n p; is_size_def known p (at sizes p); is_size_def k1 p (at sizes p); at_def sizes p);
    is_sized_def b r);
  r
