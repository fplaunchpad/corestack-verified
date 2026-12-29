(* Section 17, entry 305: the answer of bodies_spec.ml is right by bodies_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Bodies_spec
open Plain
open Rows_plain
open Grid_plain
open Bodies_plain
open Place_laws
open Rows_laws
open Grid_laws

(* A figure that a step gives as a cell. *)
let (step_cell @ total) (e : exact) (reason : t) (v : {v : t | e.lack = reason && (reason <> 0Z || e.top = v)}) : {u : unit | as_cell e === over reason v && (as_cell e).why = reason && (reason <> 0Z || num (as_cell e) = v)} =
  as_cell_def e; over_def e.lack e.top; over_def reason v; missing_def reason; known_def v; num_def (as_cell e)
let rec (areas_are @ total) (l : word list) (p : t) (n : t) (c : {c : cell list | in_column l p (body_size l) n c}) : {u : unit | knowns c = known_bodies l p n && Group_spec.hits 3Z (number_at l 4Z) c = large_bodies l p n} =
  in_column_def l p (body_size l) n c; knowns_def c; Group_spec.hits_def 3Z (number_at l 4Z) c; known_bodies_def l p n; large_bodies_def l p n; flag_def true; flag_def false; one_if_def true; one_if_def false;
  match c with [] -> () | x :: more -> is_at_def l p x; holds_def 3Z (number_at l p) (number_at l 4Z); areas_are l (p + body_size l) (n - 1Z) more
let (body_is @ total) (l : word list) (p : t) (c : {c : cell list | in_column l (p + 2Z) 2Z (number_at l 3Z) c}) :
    {u : unit | as_cell (trend_of 1Z (number_at l 5Z) (number_at l 6Z) (single c)) === over (body_reason l p) (body_trend l p)} =
  let r = body_years l p in let e = single c in body_years_def l p; x_at_def r 1Z; single_is l r 1Z c; turns_is l r 1Z (number_at l 5Z) (number_at l 6Z) e; body_reason_def l p; body_trend_def l p;
  step_cell (trend_of 1Z (number_at l 5Z) (number_at l 6Z) e) (body_reason l p) (body_trend l p)
let rec (trends_are @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | let y = number_at l 3Z in 1Z <= y && reads l p c && count c = (1Z + y) * n && column_fits 0Z 100_000_000_000_000Z 1Z 1Z y (1Z + y) n c}) :
    {u : unit | let t_ = body_trends (number_at l 5Z) (number_at l 6Z) (number_at l 3Z) n c in knowns t_ = told_bodies l p n && Group_spec.hits 1Z (-1Z) t_ = falling_bodies l p n && first_missing t_ = first_untold l p n
      && is_written (put_cells t_) (body_items l p n) && 0Z <= knowns t_ && (first_missing t_ <> 0Z || knowns t_ = n) && count t_ = n} =
  let y = number_at l 3Z in let gaps = number_at l 5Z in let crit = number_at l 6Z in let t_ = body_trends gaps crit y n c in body_trends_def gaps crit y n c; knowns_def t_; Group_spec.hits_def 1Z (-1Z) t_; first_missing_def t_;
  put_cells_def t_; count_def t_;
  told_bodies_def l p n; falling_bodies_def l p n; first_untold_def l p n; body_items_def l p n; is_written_def [] []; body_size_def l; watershed_size_def l 1Z 1Z; column_fits_def 0Z 100_000_000_000_000Z 1Z 1Z y (1Z + y) n c;
  flag_def true; flag_def false; one_if_def true; one_if_def false;
  if n = 0Z then () else begin
    let s = 1Z + y in one_less s n; not_less s (n - 1Z); let e = pick 1Z 1Z y c in pick_is l p 1Z 1Z y c 0Z 100_000_000_000_000Z; body_is l p e; behind_reads l p s c; let later = cells_behind s c in let p' = p + 2Z * s in
    trends_are l p' (n - 1Z) later; let r = body_reason l p in let v = body_trend l p in let x = over r v in over_def r v; missing_def r; known_def v; or_else_def r (first_untold l p' (n - 1Z)); holds_def 1Z v (-1Z);
    body_trend_def l p; trend_def l (body_years l p) 1Z crit; whole_put r v x (put_cells (body_trends gaps crit y (n - 1Z) later)) (body_items l p' (n - 1Z)) end
[@@decreases n]

let (bodies_told @ total) (l : word list) : {u : unit | let a = bodies_reply l in settled (grid_question l 7Z 1Z 1Z) (bodies_argument l) (yearly_size l) (bodies_range l) (bodies_says l a) a} =
  let a = bodies_reply l in settled_def (grid_question l 7Z 1Z 1Z) (bodies_argument l) (yearly_size l) (bodies_range l) (bodies_says l a) a;
  bodies_reply_def l; grid_question_def l 7Z 1Z 1Z; bodies_argument_def l; yearly_size_def l; bodies_range_def l; bodies_says_def l a; answer_is a; watershed_size_def l 1Z 1Z; body_size_def l;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 7Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 1Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 100_000_000_000_000Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1_000_000_000Z;
    if grid_question l 7Z 1Z 1Z && not (bodies_argument l) && not (yearly_size l) then begin
      let s = 1Z + y in not_less s w; one_less s w; let cells = cells_of rest in reads_all l 7Z (s * w); is_area_def 0Z 1Z 1Z s w cells; is_area_def 1Z 1Z y s w cells; bad_areas_def l 7Z 2Z 1Z (2Z * s); bad_areas_def l 9Z 2Z y (2Z * s);
      column_is l 7Z 0Z 1Z 1Z s w cells 0Z 100_000_000_000_000Z; column_is l 7Z 1Z 1Z y s w cells 0Z 100_000_000_000_000Z;
      if bodies_range l then () else begin
        let gaps = number_at l 5Z in let areas = pick 0Z s w cells in whole_column l 7Z 0Z s w cells 0Z 100_000_000_000_000Z; areas_are l 7Z w areas; let t_ = body_trends gaps (number_at l 6Z) y w cells in trends_are l 7Z w cells;
        let least = number_at l 4Z in body_figures_def least gaps areas t_; all_body_items_def l; gap_reason_def gaps t_; count_def t_; let h = falling_bodies l 7Z w in let k = told_bodies l 7Z w in let r = gap_reason gaps t_ in
        let r5 = put_cells t_ in let i5 = body_items l 7Z w in number_put k r5 i5; number_put h (Some k :: r5) (Number k :: i5); number_put (known_bodies l 7Z w) (Some h :: Some k :: r5) (Number h :: Number k :: i5);
        let r2 = Some (knowns areas) :: Some h :: Some k :: r5 in let i2 = Number (known_bodies l 7Z w) :: Number h :: Number k :: i5 in
        cell_put r (1_000_000Z * h) k (over r (nearest (1_000_000Z * h) k)) r2 i2; number_put (large_bodies l 7Z w) (put (over r (nearest (1_000_000Z * h) k)) r2) (Figure (r, 1_000_000Z * h, k) :: i2);
        size_def a; size_up (tail a 1Z); written_shows a 1Z (all_body_items l) end end
    else ()
  | _ -> ()
let (bodies_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && bodies_says l a}) (b : {b : t option list | gives b 0Z 0Z && bodies_says l b}) : {u : unit | a === b} =
  bodies_says_def l a; bodies_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (all_body_items l)
