(* The order of the past windows changes nothing in the answer to a question, also in that for an area, and also when the question is refused. [arranged places l] puts
   the first of [l] at the first of the places among the others, which are in another order themselves. So for each order of a list there are such places. *)
open Bigint
open Word_spec
open Asked_spec
open Asking_spec
open Bounds_spec
open Gamma_spec
open Area_spec
open Plain_range
open Rain_laws

let[@def] rec put_at (i : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : 'a list = if i <= 0Z then v :: l else match l with [] -> [ v ] | u :: r -> u :: put_at (i - 1Z) v r
let[@def] rec arranged (places : t list) (l : ('a : immutable_data) list) : 'a list = match l with [] -> [] | v :: r -> (match places with [] -> l | p :: later_ -> put_at p v (arranged later_ r))

(* {1 What is taken over a list of totals} *)

let[@def] alike (total : t) (count : t) (l : t list) (m : t list) : bool =
  past_count l = past_count m && wet_count l = wet_count m && wet_total l = wet_total m && most l = most m && wet_least l = wet_least m && wet_gap total count l = wet_gap total count m
let (front_same @ total) (total : t) (count : t) (p : t) (l : t list) (m : {m : t list | alike total count l m}) : {u : unit | alike total count (p :: l) (p :: m)} =
  let a = p :: l in let b = p :: m in alike_def total count l m; alike_def total count a b; past_count_def a; past_count_def b; wet_count_def a; wet_count_def b; wet_total_def a; wet_total_def b; most_def a; most_def b; wet_least_def a; wet_least_def b; wet_gap_def total count a; wet_gap_def total count b
let (front_swaps @ total) (total : t) (count : t) (p : t) (q : t) (l : t list) : {u : unit | alike total count (p :: q :: l) (q :: p :: l)} =
  let a = q :: l in let b = p :: l in let c = p :: a in let d = q :: b in alike_def total count c d; past_count_def a; past_count_def b; past_count_def c; past_count_def d; wet_count_def a; wet_count_def b; wet_count_def c; wet_count_def d;
  wet_total_def a; wet_total_def b; wet_total_def c; wet_total_def d; most_def a; most_def b; most_def c; most_def d; wet_least_def a; wet_least_def b; wet_least_def c; wet_least_def d; wet_gap_def total count a; wet_gap_def total count b; wet_gap_def total count c; wet_gap_def total count d;
  let u = most l in larger_def p u; larger_def q u; larger_def p (larger q u); larger_def q (larger p u);
  let v = wet_least l in wet_smaller_def p v; wet_smaller_def q v; wet_smaller_def p (wet_smaller q v); wet_smaller_def q (wet_smaller p v); smaller_def p v; smaller_def q v; smaller_def p q; smaller_def q p; smaller_def p (smaller q v); smaller_def q (smaller p v)
let (past_in_front @ total) (r : rain_asked) (w : window) (l : window list) : {u : unit | past_totals r (w :: l) === (match Rain_spec.total_of r w with Some v -> v :: past_totals r l | None -> past_totals r l)} =
  past_totals_def r (w :: l); past_totals_def r l; Rain_spec.totals_of_def r (w :: l); Rain_spec.there_def (Rain_spec.totals_of r (w :: l))
let rec (put_same @ total) (r : rain_asked) (total : t) (count : t) (i : t) (w : window) (l : window list) : {u : unit | alike total count (past_totals r (put_at i w l)) (past_totals r (w :: l))} =
  let m = put_at i w l in put_at_def i w l; let one = past_totals r m in let other = past_totals r (w :: l) in alike_def total count one other;
  if i <= 0Z then ()
  else match l with
    | [] -> ()
    | v :: rest ->
      let k = put_at (i - 1Z) w rest in put_same r total count (i - 1Z) w rest; past_in_front r v k; past_in_front r w l; past_in_front r v rest; past_in_front r w rest; let p = past_totals r k in let q = past_totals r (w :: rest) in let s = past_totals r rest in alike_def total count p q;
      (match Rain_spec.total_of r v with
        | Some a -> front_same total count a p q; alike_def total count (a :: p) (a :: q); (match Rain_spec.total_of r w with Some b -> front_swaps total count a b s; alike_def total count (a :: b :: s) (b :: a :: s) | None -> ())
        | None -> ())
let rec (arranged_same @ total) (r : rain_asked) (total : t) (count : t) (places : t list) (l : window list) : {u : unit | alike total count (past_totals r (arranged places l)) (past_totals r l)} =
  arranged_def places l; let a = past_totals r (arranged places l) in let b = past_totals r l in alike_def total count a b;
  match l with
  | [] -> ()
  | w :: rest ->
    (match places with
      | [] -> ()
      | i :: later_ ->
        let k = arranged later_ rest in arranged_same r total count later_ rest; put_same r total count i w k; past_in_front r w k; past_in_front r w rest; let p = past_totals r k in let q = past_totals r rest in alike_def total count p q; alike_def total count a (past_totals r (w :: k));
        match Rain_spec.total_of r w with Some v -> front_same total count v p q; alike_def total count (v :: p) (v :: q) | None -> ())

(* {1 The question}  Refusals ask for the number of the windows, and for whether one of them is a bad one. *)

let rec (put_amount @ total) (i : t) (v : window) (l : window list) : {u : unit | amount_of (put_at i v l) = amount_of l + 1Z && some_bad_window (put_at i v l) === (some_bad_window l || bad_window v)} =
  let m = put_at i v l in put_at_def i v l; amount_of_def m; amount_of_def l; amount_of_def ([] : window list); some_bad_window_def m; some_bad_window_def l; some_bad_window_def []; if i <= 0Z then () else match l with [] -> () | _ :: r -> put_amount (i - 1Z) v r
let rec (arranged_amount @ total) (places : t list) (l : window list) : {u : unit | amount_of (arranged places l) = amount_of l && some_bad_window (arranged places l) === some_bad_window l} =
  arranged_def places l; amount_of_def l; some_bad_window_def l; match l with [] -> () | v :: r -> (match places with [] -> () | p :: later_ -> arranged_amount later_ r; put_amount p v (arranged later_ r))

let[@def] in_order (places : t list) (r : rain_asked) : rain_asked = { r with past = arranged places r.past }
let[@def] years_in_order (places : t list) (n : ask) : ask = match n with Score r -> Score (in_order places r) | Area q -> Area { q with each = in_order places q.each }
(* The past totals need the cells and the days, and not the list of the past windows that the question has. *)
let rec (totals_alone @ total) (r : rain_asked) (q : {q : rain_asked | q.cells === r.cells && q.days === r.days}) (l : window list) : {u : unit | past_totals q l === past_totals r l} =
  past_totals_def q l; past_totals_def r l; Rain_spec.totals_of_def q l; Rain_spec.totals_of_def r l; Rain_spec.there_def (Rain_spec.totals_of q l); Rain_spec.there_def (Rain_spec.totals_of r l);
  match l with [] -> () | w :: rest -> totals_alone r q rest; past_totals_def q rest; past_totals_def r rest; Rain_spec.total_of_def q w; Rain_spec.total_of_def r w
let (marked_same @ total) (places : t list) (r : rain_asked) : {u : unit | marked_of (in_order places r) === marked_of r} =
  let q = in_order places r in in_order_def places r; let ws = arranged places r.past in marked_of_def q; marked_of_def r; past_totals_def q ws; past_totals_def r r.past; totals_alone r q ws; arranged_amount places r.past; Range_laws.amount_is ws; Range_laws.amount_is r.past;
  let l = past_totals r r.past in let m = past_totals q ws in arranged_same r (wet_total l) (wet_count l) places r.past; alike_def (wet_total l) (wet_count l) m l;
  Rain_spec.total_of_def q r.season; Rain_spec.total_of_def r r.season; let x = Rain_spec.total_of r r.season in reason_first_def q x m; reason_first_def r x l;
  match x with Some x -> let s = r.rain_scale in index_for_def s x m; index_for_def s x l; gap_of_def x m; gap_of_def x l; let g = gap_of x l in height_of_def x m g; height_of_def x l g | None -> ()
let rec (marks_same @ total) (places : t list) (q : cells_asked) (cells : t list) (days : day_rain list) : {u : unit | marks_of { q with each = in_order places q.each } cells days === marks_of q cells days} =
  let p = { q with each = in_order places q.each } in in_order_def places q.each; marks_of_def p cells days; marks_of_def q cells days;
  match cells with
  | [] -> ()
  | _ :: c -> let d = Cells_spec.parted_from [] [] days in let f = d.Cells_spec.first_cell in Cells_spec.alone_with_def p f; Cells_spec.alone_with_def q f; let r = Cells_spec.alone_with q f in in_order_def places r; marked_same places r; marks_same places q c d.Cells_spec.other_cells
let (rain_refused_same @ total) (places : t list) (r : rain_asked) : {u : unit | Range_spec.rain_refusal (in_order places r) = Range_spec.rain_refusal r} =
  let q = in_order places r in in_order_def places r; Range_laws.rain_refused q; Range_laws.rain_refused r; rain_checks_def q; rain_checks_def r; arranged_amount places r.past
let (order_of_years @ total) (places : t list) (n : ask) : {u : unit | Question_spec.answer (years_in_order places n) === Question_spec.answer n} =
  let m = years_in_order places n in years_in_order_def places n; Question_spec.answer_def m; Question_spec.answer_def n; Question_spec.figures_def m; Question_spec.figures_def n; Limits_spec.refusal_of_def m; Limits_spec.refusal_of_def n;
  match n with
  | Score r -> let q = in_order places r in rain_refused_same places r; marked_same places r; score_figures_def q; score_figures_def r
  | Area q ->
    rain_refused_same places q.each; in_order_def places q.each; let p = { q with each = in_order places q.each } in marks_same places q q.each.cells q.each.days; area_figures_def p; area_figures_def q; let l = marks_of q q.each.cells q.each.days in let k = behind q.each.cells l in area_reason_def p l k; area_reason_def q l k
