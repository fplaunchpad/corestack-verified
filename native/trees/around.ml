(* The code for what depends on the pixels around: the ring, the trees among shrubs and the shrubs near them. *)
open Walk_spec
open Window_spec
open Rule_spec
open File_spec
open File
open Answer_spec
open Around_spec
open Patch

let rec (same_is @ total) (l : int list) (m : {m : int list | same l m}) : {u : unit | l === m} = same_def l m; match l, m with _ :: l, _ :: m -> same_is l m | _ -> ()
let rec (same_self @ total) (l : int list) : {u : unit | same l l} = same_def l l; match l with [] -> () | _ :: l -> same_self l

(* The arguments of 207 and 209 are in their ranges. *)
let[@def] far_asked (b : bytes) = 1 <= arg b 5 && arg b 5 <= 1_000_000
type wide = {b : sound | far_asked b}

let[@inline] (lens_of @ total) (s : string) (b : {b : wide | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (form : shape) (r : {r : int | 0 <= r && r < rows (View.contents s)}) :
    {e : Window.good_lens | e === lens_at (View.contents s) form r} =
  ghost_ (is_job_def b j; lens_at_def b form r; far_asked_def b; area_above b (rows b) r);
  { shape = form; far = j.far; w = width_of s r; h = height_of s r }

let (views_of @ total) (s : string) (b : {b : wide | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (form : shape)
    (room : {a : int list iarray | Iarray.length a = rows (View.contents s)}) : {a : int list iarray | views { file = View.contents s; form } a} =
  let k = ghost_ { file = b; form } in
  ghost_ (is_job_def b j);
  let a = Made.table is_view (ghost_ k) j.h (fun r ->
    let l = Window.view_of (lens_of s (ghost_ b) j form r) in ghost_ (is_view_def k r l; same_self l); l) room in
  ghost_ (views_def k a); a

(* The numbers of places that say yes and that are not known, in one, as [Window.counts] gives them. *)
let[@inline] (seen @ total) (b : wide @ ghost) (form : shape) (g : {g : field | g.rows = rows b && g.cols = cols b && Iarray.length g.t = pixels b}) (sums : {s : int iarray | Window.summed g.t s})
    (lists : {a : int list iarray | views { file = b; form } a}) (p : {p : int | 0 <= p && p < pixels b}) :
    {v : int | let e = lens_at b form (row g.cols p) in Window.seen_ones v = count g e (row g.cols p) (col g.cols p) (Is 1) && Window.seen_twos v = count g e (row g.cols p) (col g.cols p) (Is 2)} =
  let w = g.cols in
  let r = (ghost_ (row_def w p); Int.Refined.div p w) in let c = (ghost_ (col_def w p); Int.Refined.rem p w) in
  ghost_ (place b g p; let k = { file = b; form } in views_def k lists; Fill.every_at (is_view k) lists r 0 (rows b); is_view_def k r (Iarray.Refined.get lists r); same_is (Iarray.Refined.get lists r) (Window.view (lens_at b form r));
    lens_at_def b form r; far_asked_def b; area_above b (rows b) r);
  let l = Iarray.Refined.get lists r in
  Window.counts g sums (ghost_ (lens_at b form r)) l r c

(* {1 The ring} *)

let (ring_of @ total) (s : string) (b : {b : wide | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (r : {r : rooms | room_for (View.contents s) r})
    (k : {k : sized | is_sized (View.contents s) k}) : {a : int iarray | Iarray.length a = pixels (View.contents s) && Fill.every (is_ring { b = View.contents s; i = k.all }) a 0 (pixels (View.contents s))} =
  let known = ghost_ { b; i = k.all } in
  let g = k.ground_ in
  ghost_ (is_job_def b j; room_for_def b r; is_sized_def b k; sizes_right_def known; patches_right_def b k.all; ground_right_def b g);
  let lists = views_of s (ghost_ b) j Near r.lists in
  let sums = Window.sums g.t r.more in
  Made.table is_ring (ghost_ known) j.n (fun p ->
    ghost_ (is_ring_def known p (ring_at b g k.sizes_ p); ring_at_def b g k.sizes_ p);
    let size = item k.sizes_ p in
    ghost_ (missing_def size);
    if size = -1_000_000 then -1_000_000 else if size <> 1 then 0
    else begin
      let v = seen (ghost_ b) Near g sums lists p in
      ghost_ (let e = lens_at b Near (row g.cols p) in some_of_def 1 (count g e (row g.cols p) (col g.cols p) (Is 1)) (count g e (row g.cols p) (col g.cols p) (Is 2)));
      if 0 < Window.seen_ones v then 1 else if 0 < Window.seen_twos v then -1_000_000 else 0 end) r.cells

(* {1 Trees among shrubs} *)

let (shrubs_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (room : {a : int iarray | Iarray.length a = pixels (View.contents s)}) : {g : field | shrubs_right (View.contents s) g} =
  let b = ghost_ (View.contents s) in
  ghost_ (is_job_def b j; beyond_def b);
  let t = Made.table is_shrub (ghost_ b) j.n (fun p ->
    let v = known (cell_of s j 0 p) in ghost_ (is_shrub_def b p (shrub b p); shrub_def b p);
    if missing v then (if j.y = 0 then 0 else 2) else if v = 12 then 1 else 0) room in
  let g = { t; rows = j.h; cols = j.d; out = if j.z = 0 then 0 else 2 } in
  ghost_ (shrubs_right_def b g); g

type context = { shrubs : field; among_ : field; parts : inner @@ ghost }
let[@def] is_parts (b : bytes) (c : context) : bool @ ghost =
  ghost_ (shrubs_right b c.shrubs && among_right { b; i = c.parts } && c.parts.ground === c.shrubs && c.parts.among === c.among_)

let (among_of @ total) (s : string) (b : {b : wide | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (r : {r : rooms | room_for (View.contents s) r})
    (lists : {a : int list iarray | views { file = View.contents s; form = Round } a}) : {c : context | is_parts (View.contents s) c} =
  ghost_ (is_job_def b j; room_for_def b r; beyond_def b);
  let g = shrubs_of s j r.cells in
  ghost_ (shrubs_right_def b g);
  let sums = Window.sums g.t r.more in
  let before = ghost_ { ground = g; own = g.t; first = g.t; steps = 0Z; sizes = g.t; among = g } in
  let known_ = ghost_ { b; i = before } in
  let t = Made.table is_among (ghost_ known_) j.n (fun p ->
    ghost_ (is_among_def known_ p (among_at b g p); among_at_def b g p);
    if item g.t p = 2 then 2
    else if has_trees (cell_of s j 0 p) then begin
      let v = seen (ghost_ b) Round g sums lists p in
      let w = g.cols in let y = (ghost_ (row_def w p); Int.Refined.div p w) in
      ghost_ (place b g p; let k = { file = b; form = Round } in views_def k lists; Fill.every_at (is_view k) lists y 0 (rows b); is_view_def k y (Iarray.Refined.get lists y); same_is (Iarray.Refined.get lists y) (Window.view (lens_at b Round y));
        lens_at_def b Round y; far_asked_def b; area_above b (rows b) y);
      let n = Window.all_places (ghost_ g) (ghost_ (lens_at b Round y)) (Iarray.Refined.get lists y) (ghost_ y) (ghost_ (col w p)) in
      more_than_half n (Window.seen_ones v) (Window.seen_twos v) end
    else 0) r.cells in
  let a = { t; rows = j.h; cols = j.d; out = if j.z = 0 then 0 else 2 } in
  let after = ghost_ { before with among = a } in
  let c = { shrubs = g; among_ = a; parts = ghost_ after } in
  ghost_ (let k1 = { b; i = after } in among_right_def k1;
    Fill.every_from (is_among k1) t 0 (pixels b) (fun p -> Vox_iarray.at_get t p; Made.known_at (is_among known_) t (pixels b) p; is_among_def known_ p (at t p); is_among_def k1 p (at t p); at_def t p);
    is_parts_def b c);
  c

let (context_of @ total) (s : string) (b : {b : wide | b === View.contents s} @ ghost) (j : {j : job | is_job (View.contents s) j}) (r : {r : rooms | room_for (View.contents s) r})
    (lists : {a : int list iarray | views { file = View.contents s; form = Round } a}) (c : {c : context | is_parts (View.contents s) c}) :
    {a : int iarray | Iarray.length a = pixels (View.contents s) && Fill.every (is_context { b = View.contents s; i = c.parts }) a 0 (pixels (View.contents s))} =
  let known_ = ghost_ { b; i = c.parts } in
  let g = c.shrubs in let a = c.among_ in
  ghost_ (is_job_def b j; room_for_def b r; is_parts_def b c; among_right_def known_; shrubs_right_def b g);
  let sums = Window.sums a.t r.more in
  Made.table is_context (ghost_ known_) j.n (fun p ->
    ghost_ (is_context_def known_ p (context_at b g a p); context_at_def b g a p);
    if item g.t p = 1 then begin
      let v = seen (ghost_ b) Round a sums lists p in
      ghost_ (let e = lens_at b Round (row g.cols p) in some_of_def 2 (count a e (row g.cols p) (col g.cols p) (Is 1)) (count a e (row g.cols p) (col g.cols p) (Is 2)));
      if 0 < Window.seen_ones v then 2 else if 0 < Window.seen_twos v then -1_000_000 else 0 end
    else begin let v = item a.t p in if v = 2 then -1_000_000 else v end) r.cells
