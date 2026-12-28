(* The code for the figures that are sums over pixels: four of each cell, with one pass over the pixels for each, and four of the district. *)
open Place
open Input_spec
open Input
open Rule_spec
open Cells
open Borrow_iarray

(* {1 What is known of a pixel} *)

type pixel = {p : int | 0 <= p && p < 16_777_216}
let[@inline] (loss_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (p : int) : {v : int | v = loss (View.contents s) p} =
  ghost_ (let b = View.contents s in loss_def b p; early_def b p; late_def b p; is_job_def b j); if j.period = 1 then value_of s j 3 p else value_of s j 4 p

(* What a pixel adds: nothing is below 0 or above the area of a pixel. *)
let (adds_is @ total) (b : accepted) (f : figure) (p : {p : int | 0 <= p && p < pixels b}) : {u : unit | 0 <= adds b f p && adds b f p <= 625_000_000} =
  adds_def b f p; allowed_is b 5 p; density_def b p; both_known_def b p
let rec (total_is @ total) (b : accepted) (f : figure) (n : {n : int | 0 <= n && n <= pixels b}) : {u : unit | 0 <= total b f n && total b f n <= 625_000_000 * n} =
  total_def b f n; accepted_is b; if 0 < n then begin adds_is b f (n - 1); total_is b f (n - 1) end else ()
[@@decreases let n : int = n in n]

(* The figures that count pixels are not above the number of pixels. *)
let[@def] counts (f : figure) = match f with Expected _ | Predicted -> false | _ -> true
let rec (count_of @ total) (b : accepted) (f : {f : figure | counts f}) (n : {n : int | 0 <= n && n <= pixels b}) : {u : unit | 0 <= total b f n && total b f n <= n} =
  total_def b f n; accepted_is b; counts_def f; if 0 < n then begin adds_def b f (n - 1); count_of b f (n - 1) end else ()
[@@decreases let n : int = n in n]
let (count_is @ total) (b : accepted) (f : {f : figure | match f with Expected _ | Predicted -> false | _ -> true}) : {u : unit | 0 <= sum b f && sum b f <= pixels b && pixels b <= 16_777_216} =
  counts_def f; accepted_is b; sum_def b f; count_of b f (pixels b)

(* {1 The four sums of each cell} *)

type what = Sizes | Counts | Losses | Densities
let[@def] of_cell (w : what) (c : int) : figure = match w with Sizes -> Size c | Counts -> Counted c | Losses -> Lost c | Densities -> Expected c
(* After [i] pixels. *)
type part = { b : bytes; w : what; i : int }
let[@def] is_part (k : part) (c : int) (v : int) = v = total k.b (of_cell k.w c) k.i
let[@def] summed (k : part) (a : int iarray) = Iarray.length a = cells k.b && Fill.every (is_part k) a 0 (cells k.b)

let[@inline] (amount_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (w : what) (p : int) : {v : int | v = adds (View.contents s) (of_cell w (cell_of (View.contents s) p)) p} =
  ghost_ (let b = View.contents s in let c = cell_of b p in of_cell_def w c; adds_def b (of_cell w c) p; inside_def b p; density_def b p; both_known_def b p);
  if value_of s j 0 p <> 1 then 0
  else match w with
    | Sizes -> 1
    | Counts -> let l = loss_of s j p in if (l = 0 || l = 1) && 0 <= value_of s j 5 p then 1 else 0
    | Losses -> let l = loss_of s j p in if l = 1 && 0 <= value_of s j 5 p then 1 else 0
    | Densities -> let l = loss_of s j p in let d = value_of s j 5 p in if (l = 0 || l = 1) && 0 <= d then d else 0

(* The next pixel leaves the sums of the other cells as they are. *)
let (elsewhere @ total) (k : part) (c : {c : int | c <> cell_of k.b k.i && 0 <= k.i && k.i < 16_777_216}) (v : int) : {u : unit | (is_part { k with i = k.i + 1 }) c v = (is_part k) c v} =
  is_part_def k c v; is_part_def { k with i = k.i + 1 } c v; let f = of_cell k.w c in of_cell_def k.w c; total_def k.b f (k.i + 1); adds_def k.b f k.i
let rec (moved @ total) (k : {k : part | 0 <= k.i && k.i < 16_777_216}) (a : int iarray) (c : {c : int | c = cell_of k.b k.i && 0 <= c && c < Iarray.length a}) (v : {v : int | (is_part { k with i = k.i + 1 }) c v})
    (n : {n : int | n = Iarray.length a}) (from : {f : int | 0 <= f && Fill.every (is_part k) a f n}) : {u : unit | Fill.every (is_part { k with i = k.i + 1 }) (Vox_iarray.updated a c v) from n} =
  let next = { k with i = k.i + 1 } in let d = Vox_iarray.updated a c v in
  Fill.every_def (is_part k) a from n; Fill.every_def (is_part next) d from n;
  if from < n then begin
    Vox_iarray.updated_read a c v from; Vox_iarray.at_get a from; (if from = c then () else elsewhere k from (Iarray.Refined.get a from)); moved k a c v n (from + 1) end
  else ()
[@@decreases let n : int = n in let f : int = from in if f < n then n - f else 0]

let rec (add_up @ total) (s : string) (b : {b : accepted | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (h : {h : shape | is_shape (View.contents s) h}) (w : what)
    (n : {n : int | n = pixels b}) (i : {i : int | 0 <= i && i <= n}) (a : {a : int Owned_array.t | summed { b; w; i } (Owned_array.contents a)} @ unique) :
    {r : int Owned_array.t | summed { b; w; i = n } (Owned_array.contents r)} @ unique =
  if i = n then a else begin
    let k = ghost_ { b; w; i } in let next = ghost_ { b; w; i = i + 1 } in let before = ghost_ (Owned_array.contents (borrow_ a)) in
    ghost_ (summed_def k before);
    let c = cell_at (ghost_ b) j h i in
    let v = Owned_array.get_int (borrow_ a) c in
    let x = amount_of s j w i in
    ghost_ (Fill.every_at (is_part k) before c 0 (cells b); Vox_iarray.at_get before c; is_part_def k c v; let f = of_cell w c in total_is b f i; adds_is b f i; total_def b f (i + 1);
      accepted_is b; is_part_def next c (v + x); moved k before c (v + x) (cells b) 0; Vox_iarray.updated_length before c (v + x); summed_def next (Vox_iarray.updated before c (v + x)));
    add_up s (ghost_ b) j h w n (i + 1) (Owned_array.set_int a c (v + x)) end
[@@decreases let n : int = n in let i : int = i in n - i]

let (none_yet @ total) (k : {k : part | k.i = 0}) (c : int) : {u : unit | (is_part k) c 0} = is_part_def k c 0; total_def k.b (of_cell k.w c) 0

(* One sum for each cell. [room] only gives an array of the right length. *)
let (sums_of @ total) (s : string) (b : {b : accepted | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (h : {h : shape | is_shape (View.contents s) h}) (w : what)
    (room : {a : int iarray | Iarray.length a = cells (View.contents s)}) : {r : int iarray | summed { b; w; i = pixels b } r} =
  let k = ghost_ { b; w; i = 0 } in
  ghost_ (is_job_def b j; is_shape_def b h; cells_is b; accepted_is b);
  let zero = Made.table is_part (ghost_ k) h.cells_ (fun c -> ghost_ (none_yet k c); 0) room in
  ghost_ (summed_def k zero);
  Owned_array.into_iarray (add_up s (ghost_ b) j h w j.n 0 (Owned_array.of_iarray zero))

(* What such an array holds. *)
let[@inline] (item @ total) (b : bytes @ ghost) (w : what @ ghost) (a : {a : int iarray | summed { b; w; i = pixels b } a}) (c : {c : int | 0 <= c && c < cells b}) : {v : int | v = sum b (of_cell w c)} =
  let k = ghost_ { b; w; i = pixels b } in ghost_ (summed_def k a);
  let v = Iarray.Refined.get a c in ghost_ (Fill.every_at (is_part k) a c 0 (cells b); is_part_def k c v; sum_def b (of_cell w c)); v

(* {1 The district} *)

type district = { unjudged : int; eligible : int; seen : int; predicted : int }  (* in pixels, but for the last one, an area *)
let[@def] is_district (b : bytes) (d : district) (n : int) = d.unjudged = total b Unjudged n && d.eligible = total b Eligible n && d.seen = total b Seen n && d.predicted = total b Predicted n

let rec (district_of @ total) (s : string) (b : {b : accepted | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (n : {n : int | n = pixels b}) (i : {i : int | 0 <= i && i <= n})
    (d : {d : district | is_district b d i}) : {d : district | is_district b d n} =
  if i = n then d else begin
    ghost_ (is_district_def b d i; able_def b i; both_known_def b i; inside_def b i; start_def b i; density_def b i; accepted_is b;
      adds_def b Unjudged i; adds_def b Eligible i; adds_def b Seen i; adds_def b Predicted i; total_def b Unjudged (i + 1); total_def b Eligible (i + 1); total_def b Seen (i + 1); total_def b Predicted (i + 1);
      total_is b Unjudged i; total_is b Eligible i; total_is b Seen i; total_is b Predicted i; allowed_is b 5 i);
    if value_of s j 0 i = 1 && value_of s j 2 i = 1 then begin
      let l = loss_of s j i in let x = value_of s j 5 i in
      let e = if (l = 0 || l = 1) && 0 <= x then { d with eligible = d.eligible + 1; seen = d.seen + l; predicted = d.predicted + x } else { d with unjudged = d.unjudged + 1 } in
      ghost_ (is_district_def b e (i + 1)); district_of s (ghost_ b) j n (i + 1) e end
    else begin ghost_ (is_district_def b d (i + 1)); district_of s (ghost_ b) j n (i + 1) d end end
[@@decreases let n : int = n in let i : int = i in n - i]
