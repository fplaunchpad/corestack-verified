(* Section 4: the answer of fish_spec.ml is right by fish_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Fish_spec
open Plain
open Rows_plain
open Grid_plain
open Marked_plain
open Fish_plain
open Place_laws
open Rows_laws
open Grid_laws
open Marked_laws
open Steps_laws

(* {1 Years without water} *)

(* A year that enters as 0 / 1 adds nothing to the sum of the quotients and is one more of them. *)
let rec (dry_is @ total) (dry : t) (a : cell list) (b : {b : cell list | are_cells 0Z 100_000_000_000_000Z b}) :
    {u : unit | let e = beside a b in let f = with_dry dry e in let q = quotients e in let s = quotients f in
      used_pairs f = used_pairs e && first_gap_of f = first_gap_of e && s.above = q.above && s.below = q.below && s.m = (if dry = 1Z then used_pairs e else q.m) && (match e with [] -> f === [] | _ :: _ -> (match f with [] -> false | _ :: _ -> true))} =
  beside_def a b; are_cells_def 0Z 100_000_000_000_000Z b; let e = beside a b in with_dry_def dry e; used_pairs_def e; first_gap_of_def e; quotients_def e; let f = with_dry dry e in used_pairs_def f; first_gap_of_def f; quotients_def f;
  match a, b with
  | x :: a, y :: b ->
    let h = { x; y } in let o = { x = known 0Z; y = known 1Z } in gap_of_def h; gap_of_def o; known_def 0Z; known_def 1Z; num_def o.x; num_def o.y; is_cell_def 0Z 100_000_000_000_000Z y; num_def y; one_if_def (gap_of h = 0Z); one_if_def (gap_of o = 0Z); dry_is dry a b
  | _ -> ()
let (water_is @ total) (l : word list) (p : {p : t | 0Z <= p}) (season : t) (a : {c : cell list | in_column l (p + 2Z * season) 6Z (number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 6Z) 6Z (number_at l 3Z) c && are_cells 0Z 100_000_000_000_000Z c}) :
    {u : unit | let e = ratios_of (number_at l 4Z) (with_dry (number_at l 9Z) (beside a b)) in
      e.lack = water_reason l p season && (e.lack <> 0Z || (e.top = water_top l p season && e.under = water_under l p season && 0Z < water_under l p season))} =
  let gaps = number_at l 4Z in let dry = number_at l 9Z in let r = season_in_whole l p season in season_in_whole_def l p season; x_at_def r 1Z; y_at_def r 1Z; beside_is l r 1Z a b; let e = beside a b in let f = with_dry dry e in
  dry_is dry a b; why_is l r gaps e; sums_are l r 1Z e; quotients_are l r 1Z 1Z e; why_pairs_def gaps e; why_pairs_def gaps f; ratios_of_def gaps f; let q = quotients f in answered_is (why_pairs gaps f) (0Z < q.m) q.above (q.m * q.below);
  water_years_def l p season; water_top_def l p season; water_under_def l p season; water_reason_def l p season; no_answer_if_def (not (0Z < q.m)); no_answer_if_def (water_years l p season = 0Z)

(* {1 A watershed} *)

let (score_is @ total) (l : word list) (p : t) (a : {s : cell | is_state_of (number_at l 5Z) (is_much l p 1Z) s}) (b : {s : cell | is_state_of (number_at l 5Z) (is_much l p 2Z) s}) (c : {s : cell | is_state_of (number_at l 5Z) (is_steady l p) s}) :
    {u : unit | let s = score_of a b c in s === over (fish_reason l p) (fish_score l p) && over s.why (one_if (num s = 100Z)) === over (fish_reason l p) (flag (is_good l p))} =
  let unknown = number_at l 5Z in let x = is_much l p 1Z in let y = is_much l p 2Z in let z = is_steady l p in is_state_of_def unknown x a; is_state_of_def unknown y b; is_state_of_def unknown z c; score_of_def a b c;
  first_missing_def [ a; b; c ]; first_missing_def [ b; c ]; first_missing_def [ c ]; first_missing_def []; fish_reason_def l p; fish_score_def l p; is_good_def l p; or_else_def y.open_ z.open_; or_else_def x.open_ (or_else y.open_ z.open_);
  let state (d : condition) (s : {s : cell | s === over (if unknown = 1Z then 0Z else d.open_) (flag (is_true d))}) : {u : unit | s.why = (if unknown = 1Z then 0Z else d.open_) && (s.why <> 0Z || num s = (if is_true d then 1Z else 0Z))} =
    let r = if unknown = 1Z then 0Z else d.open_ in over_def r (flag (is_true d)); missing_def r; known_def (flag (is_true d)); num_def s; flag_def (is_true d) in
  state x a; state y b; state z c; let r = first_missing [ a; b; c ] in let v = 34Z * num a + 33Z * num b + 33Z * num c in over_def r v; missing_def r; known_def v; let s = over r v in num_def s; over_def r (fish_score l p);
  one_if_def (num s = 100Z); flag_def (is_good l p); over_def r (one_if (num s = 100Z)); over_def r (flag (is_good l p)); known_def (one_if (num s = 100Z)); known_def (flag (is_good l p)); known_def (fish_score l p)
let[@def] is_pond (l : word list) (p : t) (x : pond) : bool @ ghost = ghost_ (
  x.score === over (fish_reason l p) (fish_score l p) && x.good === over (fish_reason l p) (flag (is_good l p))
  && x.rabi.lack = water_reason l p 1Z && (x.rabi.lack <> 0Z || (x.rabi.top = water_top l p 1Z && x.rabi.under = water_under l p 1Z && 0Z < water_under l p 1Z))
  && x.zaid.lack = water_reason l p 2Z && (x.zaid.lack <> 0Z || (x.zaid.top = water_top l p 2Z && x.zaid.under = water_under l p 2Z && 0Z < water_under l p 2Z))
  && x.trend.lack = trend_reason l p && (x.trend.lack <> 0Z || (x.trend.top = water_trend l p && x.trend.under = 1Z)))
let[@def transparent] pond_in (l : word list) (a : cell list) (b : cell list) (w : cell list) : pond = pond_of (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) a b w
let (pond_is @ total) (l : word list) (p : {p : t | 0Z <= p}) (a : {c : cell list | in_column l (p + 2Z) 6Z (number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 4Z) 6Z (number_at l 3Z) c})
    (w : {c : cell list | in_column l (p + 6Z) 6Z (number_at l 3Z) c && are_cells 0Z 100_000_000_000_000Z c}) : {u : unit | is_pond l p (pond_in l a b w)} =
  let gaps = number_at l 4Z in let unknown = number_at l 5Z in let crit = number_at l 6Z in let c = number_at l 7Z in let d = number_at l 8Z in let dry = number_at l 9Z in pond_of_def gaps unknown crit c d dry a b w; is_pond_def l p (pond_in l a b w);
  water_is l p 1Z a w; water_is l p 2Z b w; let r = whole_water l p in whole_water_def l p; x_at_def r 1Z; single_is l r 1Z w; turns_is l r 1Z gaps crit (single w); water_trend_def l p; trend_reason_def l p;
  let e = ratios_of gaps (with_dry dry (beside a w)) in let f = ratios_of gaps (with_dry dry (beside b w)) in let g = trend_of 1Z gaps crit (single w) in is_much_def l p 1Z; is_much_def l p 2Z; is_steady_def l p;
  satisfies_def 3Z (e.top * d) (c * e.under); satisfies_def 3Z (f.top * d) (c * f.under); satisfies_def 2Z (g.top * 1Z) (-1Z * g.under);
  judged_is unknown 3Z c d e (is_much l p 1Z); judged_is unknown 3Z c d f (is_much l p 2Z); judged_is unknown 2Z (-1Z) 1Z g (is_steady l p);
  score_is l p (judged unknown 3Z c d e) (judged unknown 3Z c d f) (judged unknown 2Z (-1Z) 1Z g)

(* {1 All watersheds} *)

let[@def] rec are_ponds (l : word list) (p : t) (n : t) (s : pond list) : bool @ ghost = ghost_ (match s with [] -> n <= 0Z | x :: more -> 1Z <= n && is_pond l p x && are_ponds l (p + fish_size l) (n - 1Z) more)
let[@def] fish_fit (y : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (
  let s = 1Z + 3Z * y in let high = 100_000_000_000_000Z in
  1Z <= y && count c = s * n && column_fits 0Z high 0Z 1Z 1Z s n c && column_fits 0Z high 1Z 3Z y s n c && column_fits 0Z high 2Z 3Z y s n c && column_fits 0Z high 3Z 3Z y s n c)
let[@def transparent] ponds_in (l : word list) (n : t) (c : cell list) : pond list = ponds (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (number_at l 3Z) n c
let rec (ponds_are @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && fish_fit (number_at l 3Z) n c}) : {u : unit | are_ponds l p n (ponds_in l n c)} =
  let y = number_at l 3Z in let high = 100_000_000_000_000Z in let s = 1Z + 3Z * y in fish_fit_def y n c; ponds_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) y n c; are_ponds_def l p n (ponds_in l n c);
  fish_size_def l; watershed_size_def l 1Z 3Z; column_fits_def 0Z high 0Z 1Z 1Z s n c; column_fits_def 0Z high 1Z 3Z y s n c; column_fits_def 0Z high 2Z 3Z y s n c; column_fits_def 0Z high 3Z 3Z y s n c;
  if n = 0Z then () else begin
    one_less s n; not_less s (n - 1Z); pick_is l p 1Z 3Z y c 0Z high; pick_is l p 2Z 3Z y c 0Z high; pick_is l p 3Z 3Z y c 0Z high; pond_is l p (pick 1Z 3Z y c) (pick 2Z 3Z y c) (pick 3Z 3Z y c);
    behind_reads l p s c; let later = cells_behind s c in fish_fit_def y (n - 1Z) later; ponds_are l (p + 2Z * s) (n - 1Z) later end
[@@decreases n]
let rec (goods_are @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (s : {s : pond list | are_ponds l p n s}) (areas : {a : cell list | in_column l p (fish_size l) n a && are_cells 0Z 100_000_000_000_000Z a}) :
    {u : unit | are_parts (beside (flags s) areas) (good_parts l p n)} =
  let b = flags s in flags_def s; beside_def b areas; are_ponds_def l p n s; in_column_def l p (fish_size l) n areas; are_cells_def 0Z 100_000_000_000_000Z areas; good_parts_def l p n; are_parts_def (beside b areas) (good_parts l p n);
  match s, areas with
  | x :: s, y :: areas -> is_pond_def l p x; num_is l p y; is_cell_def 0Z 100_000_000_000_000Z y; num_def y; part_is (fish_reason l p) (is_good l p) y (number_at l p); goods_are l (p + fish_size l) (n - 1Z) s areas
  | _ -> ()
[@@decreases n]

(* {1 The answer} *)

let rec (scores_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (s : {s : pond list | are_ponds l p n s}) (r : t option list) (items : {i : item list | is_written r i}) : {u : unit | is_written (put_scores s r) (score_items l p n items)} =
  are_ponds_def l p n s; put_scores_def s r; score_items_def l p n items;
  match s with
  | [] -> ()
  | x :: more ->
    is_pond_def l p x; let p' = p + fish_size l in scores_put l p' (n - 1Z) more r items; let r0 = put_scores more r in let i0 = score_items l p' (n - 1Z) items in let g = fish_reason l p in
    whole_put g (flag (is_good l p)) x.good r0 i0; whole_put g (fish_score l p) x.score (put x.good r0) (Figure (g, flag (is_good l p), 1Z) :: i0)
[@@decreases n]
let rec (ponds_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (s : {s : pond list | are_ponds l p n s}) : {u : unit | is_written (put_ponds s) (water_items l p n)} =
  are_ponds_def l p n s; put_ponds_def s; water_items_def l p n; is_written_def [] [];
  match s with
  | [] -> ()
  | x :: more ->
    is_pond_def l p x; let p' = p + fish_size l in ponds_put l p' (n - 1Z) more; let r0 = put_ponds more in let i0 = water_items l p' (n - 1Z) in rounded_put 1Z x.trend (trend_reason l p) (water_trend l p) 1Z r0 i0;
    let r1 = put (rounded 1Z x.trend) r0 in let i1 = Figure (trend_reason l p, water_trend l p, 1Z) :: i0 in rounded_put 1_000_000Z x.zaid (water_reason l p 2Z) (water_top l p 2Z) (water_under l p 2Z) r1 i1;
    let r2 = put (rounded 1_000_000Z x.zaid) r1 in let i2 = Figure (water_reason l p 2Z, 1_000_000Z * water_top l p 2Z, water_under l p 2Z) :: i1 in rounded_put 1_000_000Z x.rabi (water_reason l p 1Z) (water_top l p 1Z) (water_under l p 1Z) r2 i2
[@@decreases n]
let (fish_put @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (c : {c : cell list | reads l 10Z c && fish_fit (number_at l 3Z) (number_at l 2Z) c}) :
    {u : unit | let n = number_at l 2Z in is_written (put_fish (number_at l 4Z) (ponds_in l n c) (pick 0Z (1Z + 3Z * number_at l 3Z) n c)) (fish_items l)} =
  let y = number_at l 3Z in let n = number_at l 2Z in let gaps = number_at l 4Z in let size = 1Z + 3Z * y in let s = ponds_in l n c in fish_fit_def y n c; fish_size_def l; watershed_size_def l 1Z 3Z; fish_items_def l;
  whole_column l 10Z 0Z size n c 0Z 100_000_000_000_000Z; let areas = pick 0Z size n c in put_fish_def gaps s areas; ponds_are l 10Z n c; goods_are l 10Z n s areas; let good = beside (flags s) areas in let m = good_parts l 10Z n in parts_sum good m;
  let r0 = put_ponds s in let i0 = water_items l 10Z n in ponds_put l 10Z n s; number_put (used_parts m) r0 i0; let r1 = Some (used_pairs good) :: r0 in let i1 = Number (used_parts m) :: i0 in scores_put l 10Z n s r1 i1;
  let r2 = put_scores s r1 in let i2 = score_items l 10Z n i1 in total_put gaps good m r2 i2; share_put gaps good m (put (rounded 1Z (total_of gaps good)) r2) (Figure (parts_reason gaps m, marked_area m, 1Z) :: i2)

let (fish_told @ total) (l : word list) : {u : unit | let a = fish_reply l in settled (grid_question l 10Z 1Z 3Z) (fish_argument l) (yearly_size l) (fish_range l) (fish_says l a) a} =
  let a = fish_reply l in settled_def (grid_question l 10Z 1Z 3Z) (fish_argument l) (yearly_size l) (fish_range l) (fish_says l a) a;
  fish_reply_def l; grid_question_def l 10Z 1Z 3Z; fish_argument_def l; yearly_size_def l; fish_range_def l; fish_says_def l a; answer_is a; watershed_size_def l 1Z 3Z; fish_size_def l;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 10Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 3Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1_000_000_000Z; argument_is l 8Z 1Z 1_000Z; argument_is l 7Z 0Z (number_at l 8Z); argument_is l 9Z 0Z 1Z;
    if grid_question l 10Z 1Z 3Z && not (fish_argument l) && not (yearly_size l) then begin
      let s = 1Z + 3Z * y in not_less s w; one_less s w; let cells = cells_of rest in let high = 100_000_000_000_000Z in reads_all l 10Z (s * w);
      is_area_def 0Z 1Z 1Z s w cells; is_area_def 1Z 3Z y s w cells; is_area_def 2Z 3Z y s w cells; is_area_def 3Z 3Z y s w cells;
      bad_areas_def l 10Z 2Z 1Z (2Z * s); bad_areas_def l 12Z 6Z y (2Z * s); bad_areas_def l 14Z 6Z y (2Z * s); bad_areas_def l 16Z 6Z y (2Z * s);
      column_is l 10Z 0Z 1Z 1Z s w cells 0Z high; column_is l 10Z 1Z 3Z y s w cells 0Z high; column_is l 10Z 2Z 3Z y s w cells 0Z high; column_is l 10Z 3Z 3Z y s w cells 0Z high;
      if fish_range l then () else begin fish_fit_def y w cells; fish_put l cells; size_def a; size_up (tail a 1Z); tail_step a 0Z; written_shows a 1Z (fish_items l) end end
    else ()
  | _ -> ()
let (fish_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && fish_says l a}) (b : {b : t option list | gives b 0Z 0Z && fish_says l b}) : {u : unit | a === b} =
  fish_says_def l a; fish_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (fish_items l)
