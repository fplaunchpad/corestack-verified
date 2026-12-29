(* Section 3 of rule_6.md: a series filled from another one by a straight line. Definition. index.ml runs it with a faster way to put lists in order. *)
open Bigint
open Word_spec
open Frac_spec
open Line_spec
open Asked_spec

(* {1 The value of one image}  (p - q) / (p + q). *)

let[@def] shot_value (zeroed : bool) (s : shot) : frac option =
  match s.near, s.red with
  | Some p, Some q -> if p < 0Z || q < 0Z then None else if p + q = 0Z then (if zeroed then Some (whole 0Z) else None) else Some { top = p - q; low = p + q }
  | _ -> None

(* {1 The images of a date}  Of the days from [w.from] to [w.behind]. *)

let[@def] rec own_in (w : Window_spec.window) (zeroed : bool) (l : shot list) : frac list =
  match l with [] -> [] | s :: r -> let v = own_in w zeroed r in if Window_spec.is_in 0Z w s.time then (match shot_value zeroed s with Some x -> x :: v | None -> v) else v
let[@def] rec greens_in (w : Window_spec.window) (l : seen list) : frac list =
  match l with [] -> [] | s :: r -> let v = greens_in w r in if Window_spec.is_in 0Z w s.taken then (match s.green with Some x -> whole x :: v | None -> v) else v
let[@def] rec qualities_in (w : Window_spec.window) (l : seen list) : frac list =
  match l with [] -> [] | s :: r -> let v = qualities_in w r in if Window_spec.is_in 0Z w s.taken then (match s.quality with Some x -> whole x :: v | None -> v) else v
let[@def] own_window (q : series) (d : t) : Window_spec.window = let e = d + q.length in { Window_spec.from = d; behind = (if q.cut && q.last < e then q.last else e) }
let[@def] seen_window (q : series) (d : t) : Window_spec.window = { Window_spec.from = d - q.ahead; behind = d + q.behind }
let[@def] middle_or_none (l : frac list) : frac option = match l with [] -> None | _ :: _ -> Some (middle l)
let[@def] quality_of (worst : bool) (l : frac list) : frac = match l with [] -> whole 3Z | _ :: _ -> if worst then highest_in (in_order l) (many l) else middle l

(* What is known of a date: its own value and how many values are behind it, the value of MODIS, and its quality. *)
type date = { own : frac option; count : t; seen : frac option; grade : frac }
let[@def] date_of (q : series) (d : t) : date =
  let l = own_in (own_window q d) q.zeroed q.shots in let w = seen_window q d in
  { own = middle_or_none l; count = many l; seen = middle_or_none (greens_in w q.seens); grade = quality_of q.worst (qualities_in w q.seens) }
(* The dates d, d + S, ... up to B. *)
let[@def] rec dates_from (q : series) (d : t) : date list = if q.last < d || q.step <= 0Z then [] else date_of q d :: dates_from q (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The line} *)

let[@def] pair_of (fit_to : t) (e : date) : pair option = match e.seen, e.own with Some x, Some y -> if e.grade.top <= fit_to * e.grade.low then Some { x; y } else None | _ -> None
let[@def] rec pairs_of (fit_to : t) (l : date list) : pair list = match l with [] -> [] | e :: r -> let p = pairs_of fit_to r in (match pair_of fit_to e with Some x -> x :: p | None -> p)
(* 1 with too few pairs, 2 when all x are equal, else 0. *)
let[@def] because (least : t) (s : sums) : t = if s.n < least then 1Z else if e_of s = 0Z then 2Z else 0Z

(* {1 The answer} *)

(* By the quality g: 8 for 0, 5 for 1, 2 from 2 on, and 10 between them. *)
let[@def] mark (g : frac) : t = if g.top = 0Z then 8Z else if g.top = g.low then 5Z else if 2Z * g.low <= g.top then 2Z else 10Z
let[@def] date_figures (q : series) (s : sums) (e : date) : t option list =
  match e.own with
  | Some v -> [ Some (rounded v q.series_scale); Some 0Z; Some 10Z; Some e.count ]
  | None ->
    (match e.seen with
      | None -> [ None; Some 2Z; None; Some 0Z ]
      | Some x -> if because q.least s <> 0Z then [ None; Some 3Z; None; Some 0Z ] else [ Some (rounded (on_line s x) q.series_scale); Some 1Z; Some (mark e.grade); Some 0Z ])
let[@def] rec four (a : t option list) (l : t option list) : t option list = match a with [] -> l | v :: r -> v :: four r l
let[@def] rec dates_figures (q : series) (s : sums) (l : date list) : t option list = match l with [] -> [] | e :: r -> four (date_figures q s e) (dates_figures q s r)
let[@def] sign_of (v : t) : t = if v < 0Z then -1Z else if v = 0Z then 0Z else 1Z
let[@def] line_figures (least : t) (s : sums) : t option list =
  let why = because least s in
  if why <> 0Z then [ Some s.n; Some why; None; None ] else [ Some s.n; Some 0Z; Some (sign_of (c_of s)); (if f_of s = 0Z then None else Some (rounded (square s) { a = 1_000_000Z; b = 1Z })) ]
let[@def] series_figures (q : series) (l : date list) : t option list = let s = sums_of (pairs_of q.fit_to l) in four (line_figures q.least s) (dates_figures q s l)
