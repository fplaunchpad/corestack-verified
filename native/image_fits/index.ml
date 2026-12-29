(* The answer to a line, as question_spec.ml says it. Lists are put in order by merging, and what runs over a whole line needs no more stack for a longer one: such a list
   is read from its first part to the last and turned round at the end. Lists that are longer than the rule allows are refused before anything else looks at them. *)
open Bigint
open Word_spec
open Frac_spec
open Asked_spec
open Series_spec
open Cells_spec
open Fits_spec

(* {1 Reading} *)

let[@def] rec turn_shots (a : shot list) (b : shot list) : shot list = match a with [] -> b | v :: r -> turn_shots r (v :: b)
let[@def] rec turn_seens (a : seen list) (b : seen list) : seen list = match a with [] -> b | v :: r -> turn_seens r (v :: b)
let[@def] rec turn_rings (a : t option list) (b : t option list) : t option list = match a with [] -> b | v :: r -> turn_rings r (v :: b)
let[@def] rec turn_cells (a : cell list) (b : cell list) : cell list = match a with [] -> b | v :: r -> turn_cells r (v :: b)
let rec (quick_shots @ total) (n : t) (l : word list) (a : shot list) :
    {g : got_shots option | g === (match take_shots n l with Some g -> Some { shots_ = turn_shots a g.shots_; behind_shots = g.behind_shots } | None -> None)} =
  ghost_ (take_shots_def n l);
  if n = 0Z then Some { shots_ = turn_shots a []; behind_shots = l }
  else match l with
    | Word (Some time) :: Word near :: Word red :: r -> let s = { time; near; red } in ghost_ (match take_shots (n - 1Z) r with Some g -> turn_shots_def (s :: a) g.shots_ | None -> ()); quick_shots (n - 1Z) r (s :: a)
    | _ -> None
let rec (quick_seens @ total) (n : t) (l : word list) (a : seen list) :
    {g : got_seens option | g === (match take_seens n l with Some g -> Some { seens_ = turn_seens a g.seens_; behind_seens = g.behind_seens } | None -> None)} =
  ghost_ (take_seens_def n l);
  if n = 0Z then Some { seens_ = turn_seens a []; behind_seens = l }
  else match l with
    | Word (Some taken) :: Word green :: Word quality :: r -> let s = { taken; green; quality } in ghost_ (match take_seens (n - 1Z) r with Some g -> turn_seens_def (s :: a) g.seens_ | None -> ()); quick_seens (n - 1Z) r (s :: a)
    | _ -> None
let rec (quick_rings @ total) (l : word list) (a : t option list) : {g : t option list option | g === (match take_rings l with Some g -> Some (turn_rings a g) | None -> None)} =
  ghost_ (take_rings_def l);
  match l with [] -> Some (turn_rings a []) | Word v :: r -> ghost_ (match take_rings r with Some g -> turn_rings_def (v :: a) g | None -> ()); quick_rings r (v :: a) | Odd :: _ -> None
let rec (quick_cells @ total) (l : word list) (a : cell list) : {g : cell list option | g === (match take_cells l with Some g -> Some (turn_cells a g) | None -> None)} =
  ghost_ (take_cells_def l);
  match l with
  | [] -> Some (turn_cells a [])
  | Word (Some actual) :: Word (Some predicted) :: r -> let c = { actual; predicted } in ghost_ (match take_cells r with Some g -> turn_cells_def (c :: a) g | None -> ()); quick_cells r (c :: a)
  | _ -> None
let rec (count_shots @ total) (l : shot list) (k : t) : {r : t | r = k + many_shots l} = ghost_ (many_shots_def l); match l with [] -> k | _ :: r -> count_shots r (k + 1Z)
let rec (count_seens @ total) (l : seen list) (k : t) : {r : t | r = k + many_seens l} = ghost_ (many_seens_def l); match l with [] -> k | _ :: r -> count_seens r (k + 1Z)
let rec (count_rings @ total) (l : t option list) (k : t) : {r : t | r = k + many_rings l} = ghost_ (many_rings_def l); match l with [] -> k | _ :: r -> count_rings r (k + 1Z)
let rec (count_cells @ total) (l : cell list) (k : t) : {r : t | r = k + many_cells l} = ghost_ (many_cells_def l); match l with [] -> k | _ :: r -> count_cells r (k + 1Z)

let (quick_series_line @ total) (l : word list) : {n : question option | n === reading_series l} =
  ghost_ (reading_series_def l);
  match l with
  | Word (Some first) :: Word (Some last) :: Word (Some step) :: Word (Some length) :: c :: Word (Some ahead) :: Word (Some behind) :: w :: Word (Some fit_to) :: Word (Some least) :: z :: Word (Some a) :: Word (Some b) :: Word (Some n) :: Word (Some m) :: r ->
    ghost_ (match take_shots n r with Some g -> turn_shots_def [] g.shots_; (match take_seens m g.behind_shots with Some h -> turn_seens_def [] h.seens_ | None -> ()) | None -> ());
    (match flag_in c, flag_in w, flag_in z with
      | Some cut, Some worst, Some zeroed ->
        (match quick_shots n r [] with
          | Some g -> (match quick_seens m g.behind_shots [] with
              | Some h -> (match h.behind_seens with
                  | [] -> Some (Series { first; last; step; length; cut; ahead; behind; worst; fit_to; least; zeroed; series_scale = { a; b }; shots = g.shots_; seens = h.seens_ })
                  | _ :: _ -> None)
              | None -> None)
          | None -> None)
      | _ -> None)
  | _ -> None
let (quick_rings_line @ total) (l : word list) : {n : question option | n === reading_rings l} =
  ghost_ (reading_rings_def l);
  match l with
  | Word (Some threshold) :: Word (Some degree) :: s :: Word (Some inner) :: Word (Some width) :: Word (Some a) :: Word (Some b) :: Word (Some n) :: r ->
    ghost_ (match take_rings r with Some g -> turn_rings_def [] g | None -> ());
    (match start_in s, quick_rings r [] with
      | Some start, Some profile -> if count_rings profile 0Z = n then Some (Rings { threshold; degree; start; inner; width; rings_scale = { a; b }; profile }) else None
      | _ -> None)
  | _ -> None
let (quick_cells_line @ total) (l : word list) : {n : question option | n === reading_cells l} =
  ghost_ (reading_cells_def l);
  match l with
  | Word (Some whole_cell) :: Word (Some at_least) :: Word (Some ra) :: Word (Some rb) :: Word (Some aa) :: Word (Some ab) :: Word (Some n) :: r ->
    ghost_ (match take_cells r with Some g -> turn_cells_def [] g | None -> ());
    (match quick_cells r [] with
      | Some pairs -> if count_cells pairs 0Z = n then Some (Cells { whole_cell; at_least; ratio = { a = ra; b = rb }; area = { a = aa; b = ab }; pairs }) else None
      | None -> None)
  | _ -> None
let (quick_reading @ total) (l : word list) : {n : question option | n === reading l} =
  ghost_ (reading_def l);
  match l with Word (Some k) :: r -> if k = 1Z then quick_series_line r else if k = 2Z then quick_rings_line r else if k = 3Z then quick_cells_line r else None | _ -> None

(* {1 Medians} *)

let (quick_or_none @ total) (l : {l : frac list | Order_laws.all_up l}) : {r : frac option | r === middle_or_none l} = ghost_ (middle_or_none_def l); match l with [] -> None | _ :: _ -> Some (Sorting.quick_middle l)
let (quick_quality @ total) (worst : bool) (l : {l : frac list | Order_laws.all_up l}) : {r : frac | r === quality_of worst l} =
  ghost_ (quality_of_def worst l); match l with [] -> whole 3Z | _ :: _ -> if worst then (let k = Sorting.count_on l 0Z in highest_in (Sorting.sorted_part l k) k) else Sorting.quick_middle l
let (quick_date @ total) (q : series) (d : t) : {r : date | r === date_of q d} =
  let v = own_window q d in let w = seen_window q d in
  ghost_ (date_of_def q d; Up_laws.own_up v q.zeroed q.shots; Up_laws.greens_up w q.seens; Up_laws.qualities_up w q.seens);
  let l = own_in v q.zeroed q.shots in { own = quick_or_none l; count = many l; seen = quick_or_none (greens_in w q.seens); grade = quick_quality q.worst (qualities_in w q.seens) }
let rec (quick_dates @ total) (q : series) (d : t) : {r : date list | r === dates_from q d} =
  ghost_ (dates_from_def q d); if q.last < d || q.step <= 0Z then [] else let e = quick_date q d in let r = quick_dates q (d + q.step) in e :: r
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (quick_figures @ total) (q : cells) : {r : t option list | r === cells_figures q} =
  let l = q.pairs in ghost_ (cells_figures_def q; Up_laws.cells_up l; Order_laws.all_up_def []; Up_laws.slopes_up l []);
  let s = Line_spec.sums_of (pairs_in l) in let error = Sorting.quick_middle (errors l) in
  let why = if s.Line_spec.n < q.at_least then 1Z else if Line_spec.e_of s = 0Z then 2Z else 0Z in let why_square = if why = 0Z && Line_spec.f_of s = 0Z then 3Z else why in
  let v = Sorting.quick_middle (slopes_in l []) in let w = middle_offset v (Sorting.quick_middle (all_x l)) (Sorting.quick_middle (all_y l)) in
  given why (Line_spec.slope s) q.ratio (given why (Line_spec.offset s) q.area (given why_square (Line_spec.square s) q.ratio (given why v q.ratio (given why w q.area
    (given 0Z error q.area (given 0Z error { a = 10_000Z; b = q.whole_cell } []))))))

(* {1 The answer} *)

let (quick_answer @ total) (n : question) : {r : t option list | r === answer n} =
  ghost_ (answer_def n; refusal_of_def n; figures_def n);
  let why = match n with Series q -> series_refusal q (count_shots q.shots 0Z) (count_seens q.seens 0Z) | Rings q -> rings_refusal q (count_rings q.profile 0Z) | Cells q -> cells_refusal q (count_cells q.pairs 0Z) in
  if why <> 0Z then Cell_spec.refuse why
  else Some 0Z :: (match n with Series q -> series_figures q (quick_dates q q.first) | Rings q -> Rings_spec.rings_figures q | Cells q -> quick_figures q)
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l); match quick_reading l with Some n -> quick_answer n | None -> Cell_spec.refuse 2Z
