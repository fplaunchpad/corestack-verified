(* Section 17, entry 316: the answer of risk_spec.ml is right by risk_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Risk_spec
open Plain
open Rows_plain
open Grid_plain
open Marked_plain
open Risk_plain
open Place_laws
open Rows_laws
open Grid_laws
open Marked_laws

let[@def] risk_line (l : word list) : bool @ ghost = ghost_ (1Z <= number_at l 3Z && 0Z <= number_at l 7Z && 1Z <= number_at l 8Z)
let[@def transparent] risk_here (l : word list) (rabi : cell list) (whole : cell list) : risk = risk_of (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) rabi whole
let (risk_is @ total) (l : {l : word list | risk_line l}) (p : {p : t | 0Z <= p}) (rabi : {c : cell list | in_column l (p + 2Z) 4Z (number_at l 3Z) c}) (whole : {c : cell list | in_column l (p + 4Z) 4Z (number_at l 3Z) c}) :
    {u : unit | let x = risk_here l rabi whole in x.at_risk === over (risk_reason l p) (flag (is_at_risk l p)) && x.ratio.lack = ratio_reason l p && (x.ratio.lack <> 0Z || (x.ratio.top = ratio_top l p && x.ratio.under = ratio_under l p && 0Z < ratio_under l p))
      && x.surface.lack = shrink_reason l p && (x.surface.lack <> 0Z || (x.surface.top = surface_trend l p && x.surface.under = 1Z))} =
  risk_line_def l; let gaps = number_at l 4Z in let crit = number_at l 5Z in let unknown = number_at l 6Z in let c = number_at l 7Z in let d = number_at l 8Z in risk_of_def gaps crit unknown c d rabi whole;
  let r = rabi_in_whole l p in let s = whole_surface l p in rabi_in_whole_def l p; whole_surface_def l p; x_at_def r 1Z; y_at_def r 1Z; x_at_def s 1Z; beside_is l r 1Z rabi whole; single_is l s 1Z whole;
  ratios_is l r gaps (beside rabi whole); turns_is l s 1Z gaps crit (single whole); ratio_top_def l p; ratio_under_def l p; ratio_reason_def l p; surface_trend_def l p; shrink_reason_def l p;
  let e = ratios_of gaps (beside rabi whole) in let f = trend_of 1Z gaps crit (single whole) in let little = little_left l p in let less = is_shrinking l p in little_left_def l p; is_shrinking_def l p;
  satisfies_def 4Z (e.top * d) (c * e.under); satisfies_def 1Z (f.top * 1Z) (-1Z * f.under); judged_is unknown 4Z c d e little; judged_is unknown 1Z (-1Z) 1Z f less;
  both_is unknown little less (judged unknown 4Z c d e) (judged unknown 1Z (-1Z) 1Z f); risk_reason_def l p; is_at_risk_def l p

let[@def] risk_fits (y : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (let s = 1Z + 2Z * y in let high = 100_000_000_000_000Z in count c = s * n && column_fits 0Z high 0Z 1Z 1Z s n c && column_fits 0Z high 1Z 2Z y s n c && column_fits 0Z high 2Z 2Z y s n c)
let[@def transparent] risks_here (l : word list) (n : t) (c : cell list) : risk list = risks (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) (number_at l 3Z) n c
let rec (risks_are @ total) (l : {l : word list | risk_line l}) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && risk_fits (number_at l 3Z) n c})
    (areas : {a : cell list | in_column l p (risk_size l) n a && are_cells 0Z 100_000_000_000_000Z a}) :
    {u : unit | let x = risks_here l n c in is_written (put_risks x) (risk_items l p n) && are_parts (beside (risk_states x) areas) (risk_parts l p n)} =
  risk_line_def l; let y = number_at l 3Z in let x = risks_here l n c in risks_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) y n c; put_risks_def x; risk_items_def l p n; risk_states_def x; risk_parts_def l p n;
  is_written_def [] []; let states = risk_states x in beside_def states areas; are_parts_def (beside states areas) (risk_parts l p n); risk_size_def l; watershed_size_def l 1Z 2Z; in_column_def l p (risk_size l) n areas; are_cells_def 0Z 100_000_000_000_000Z areas;
  let s = 1Z + 2Z * y in let high = 100_000_000_000_000Z in risk_fits_def y n c; column_fits_def 0Z high 0Z 1Z 1Z s n c; column_fits_def 0Z high 1Z 2Z y s n c; column_fits_def 0Z high 2Z 2Z y s n c;
  if n = 0Z then () else match areas with [] -> () | area :: areas -> begin
    one_less s n; not_less s (n - 1Z); let rabi = pick 1Z 2Z y c in let whole = pick 2Z 2Z y c in pick_is l p 1Z 2Z y c 0Z high; pick_is l p 2Z 2Z y c 0Z high; risk_is l p rabi whole; behind_reads l p s c;
    let later = cells_behind s c in let p' = p + 2Z * s in risk_fits_def y (n - 1Z) later; risks_are l p' (n - 1Z) later areas;
    let h = risk_here l rabi whole in let r = risk_reason l p in let b = is_at_risk l p in let more = risks_here l (n - 1Z) later in
    let e = { x = h.at_risk; y = area } in let part = { lack_ = or_else r (why l p); marked = b; area = number_at l p } in is_part_def e part; gap_of_def e; num_is l p area; over_def r (flag b); missing_def r; known_def (flag b); num_def h.at_risk;
    or_else_def r (why l p); is_cell_def 0Z high area; num_def area;
    let r0 = put_risks more in let i0 = risk_items l p' (n - 1Z) in let r1 = put (rounded 1Z h.surface) r0 in let i1 = Figure (shrink_reason l p, 1Z * surface_trend l p, 1Z) :: i0 in rounded_put 1Z h.surface (shrink_reason l p) (surface_trend l p) 1Z r0 i0;
    let r2 = put (rounded 1_000_000Z h.ratio) r1 in let i2 = Figure (ratio_reason l p, 1_000_000Z * ratio_top l p, ratio_under l p) :: i1 in rounded_put 1_000_000Z h.ratio (ratio_reason l p) (ratio_top l p) (ratio_under l p) r1 i1;
    whole_put r (flag b) h.at_risk r2 i2 end
[@@decreases n]

let (risk_told @ total) (l : word list) : {u : unit | let a = risk_reply l in settled (grid_question l 9Z 1Z 2Z) (risk_argument l) (yearly_size l) (risk_range l) (risk_says l a) a} =
  let a = risk_reply l in settled_def (grid_question l 9Z 1Z 2Z) (risk_argument l) (yearly_size l) (risk_range l) (risk_says l a) a;
  risk_reply_def l; grid_question_def l 9Z 1Z 2Z; risk_argument_def l; yearly_size_def l; risk_range_def l; risk_says_def l a; answer_is a; watershed_size_def l 1Z 2Z; risk_size_def l;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 9Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 2Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1_000_000_000Z; argument_is l 6Z 0Z 1Z; argument_is l 8Z 1Z 1_000Z; argument_is l 7Z 0Z (number_at l 8Z);
    if grid_question l 9Z 1Z 2Z && not (risk_argument l) && not (yearly_size l) then begin
      let s = 1Z + 2Z * y in not_less s w; one_less s w; let cells = cells_of rest in let high = 100_000_000_000_000Z in reads_all l 9Z (s * w);
      is_area_def 0Z 1Z 1Z s w cells; is_area_def 1Z 2Z y s w cells; is_area_def 2Z 2Z y s w cells; bad_areas_def l 9Z 2Z 1Z (2Z * s); bad_areas_def l 11Z 4Z y (2Z * s); bad_areas_def l 13Z 4Z y (2Z * s);
      column_is l 9Z 0Z 1Z 1Z s w cells 0Z high; column_is l 9Z 1Z 2Z y s w cells 0Z high; column_is l 9Z 2Z 2Z y s w cells 0Z high;
      if risk_range l then () else begin
        risk_line_def l; risk_fits_def y w cells; let areas = pick 0Z s w cells in whole_column l 9Z 0Z s w cells 0Z high; risks_are l 9Z w cells areas; let x = risks_here l w cells in all_risk_items_def l;
        marked_put (number_at l 4Z) (risk_states x) areas (risk_parts l 9Z w) (put_risks x) (risk_items l 9Z w); size_def a; size_up (tail a 1Z); written_shows a 1Z (all_risk_items l) end end
    else ()
  | _ -> ()
let (risk_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && risk_says l a}) (b : {b : t option list | gives b 0Z 0Z && risk_says l b}) : {u : unit | a === b} =
  risk_says_def l a; risk_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (all_risk_items l)
