(* The answer to a question is right by the second statement, and no other is. *)
open Bigint
open Frac_spec
open Asked_spec
open Fits_spec
open Plain
open Common_plain
open Plain_series
open Near_laws

(* {1 Refusals} *)

let rec (shots_are @ total) (l : shot list) : {u : unit | shot_times_in l === not (shot_too_late l) && bands_in l === not (bad_band l) && shot_count l = many_shots l} =
  shot_times_in_def l; shot_too_late_def l; bands_in_def l; bad_band_def l; shot_count_def l; many_shots_def l;
  match l with
  | [] -> ()
  | s :: r -> shots_are r; bad_time_def s.time; in__def 0Z s.time 10_000_000_000_000Z; is_band_def s.near; is_band_def s.red; band_too_large_def s.near; band_too_large_def s.red;
    maybe_there (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) s.near 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z; maybe_there (-10_000_000_000_000_000_000_000_000_000_000_000_000_000Z) s.red 10_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let rec (seens_are @ total) (l : seen list) : {u : unit | seen_times_in l === not (seen_too_late l) && greens_in_range l === not (bad_green l) && qualities_in_range l === not (bad_quality l) && seen_count l = many_seens l} =
  seen_times_in_def l; seen_too_late_def l; greens_in_range_def l; bad_green_def l; qualities_in_range_def l; bad_quality_def l; seen_count_def l; many_seens_def l;
  match l with [] -> () | s :: r -> seens_are r; bad_time_def s.taken; in__def 0Z s.taken 10_000_000_000_000Z; maybe_there (-1_000_000_000Z) s.green 1_000_000_000Z; maybe_there 0Z s.quality 3Z
let rec (rings_there @ total) (l : t option list) : {u : unit | rings_in l === not (Plain_rings.bad_ring l) && Plain_rings.ring_count l = many_rings l} =
  rings_in_def l; Plain_rings.bad_ring_def l; Plain_rings.ring_count_def l; many_rings_def l; match l with [] -> () | v :: r -> rings_there r; is_ring_def v; too_large_def v; maybe_there (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let rec (cells_there @ total) (l : cell list) : {u : unit | cells_in l === not (Plain_cells.bad_cell_value l) && Plain_cells.cell_count l = many_cells l} =
  let low = -1_000_000_000_000_000Z in let high = 1_000_000_000_000_000Z in cells_in_def l; Plain_cells.bad_cell_value_def l; Plain_cells.cell_count_def l; many_cells_def l;
  match l with [] -> () | c :: r -> cells_there r; too_large_def (Some c.actual); too_large_def (Some c.predicted); off_or_none_def low (Some c.actual) high; off_or_none_def low (Some c.predicted) high; is_there low c.actual high; is_there low c.predicted high
(* A step more than 399 behind the first one is after the last day. *)
let (dates_fit @ total) (g : t) (s : {s : t | 0Z < s}) : {u : unit | (g / s + 1Z <= 400Z) === (g < 400Z * s)} = let _ : {u : unit | g / s * s <= g && g < (g / s + 1Z) * s} = () in Quotient_laws.order_kept (g / s) 400Z s; Quotient_laws.order_kept 400Z (g / s) s
let (seven @ total) (a : check) (b : check) (c : check) (d : check) (e : check) (f : check) (g : check) : {u : unit | first_reason [ a; b; c; d; e; f; g ] =
    (if a.holds_ then a.code else if b.holds_ then b.code else if c.holds_ then c.code else if d.holds_ then d.code else if e.holds_ then e.code else if f.holds_ then f.code else if g.holds_ then g.code else 0Z)} =
  first_reason_def [ a; b; c; d; e; f; g ]; first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
let (six @ total) (b : check) (c : check) (d : check) (e : check) (f : check) (g : check) : {u : unit | first_reason [ b; c; d; e; f; g ] =
    (if b.holds_ then b.code else if c.holds_ then c.code else if d.holds_ then d.code else if e.holds_ then e.code else if f.holds_ then f.code else if g.holds_ then g.code else 0Z)} =
  first_reason_def [ b; c; d; e; f; g ]; first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
let (five @ total) (c : check) (d : check) (e : check) (f : check) (g : check) : {u : unit | first_reason [ c; d; e; f; g ] =
    (if c.holds_ then c.code else if d.holds_ then d.code else if e.holds_ then e.code else if f.holds_ then f.code else if g.holds_ then g.code else 0Z)} =
  first_reason_def [ c; d; e; f; g ]; first_reason_def [ d; e; f; g ]; first_reason_def [ e; f; g ]; first_reason_def [ f; g ]; first_reason_def [ g ]; first_reason_def []
(* What a question that is not refused has. *)
let[@def] is_sound (n : question) : bool = match n with Series q -> 0Z < q.series_scale.b | Rings q -> Rings_laws.is_sound q | Cells q -> Cells_laws.is_sound q
let (series_refused @ total) (q : series) : {u : unit | let why = refusal_of (Series q) in why = first_reason (series_checks q) && (why <> 0Z || 0Z < q.series_scale.b)} =
  refusal_of_def (Series q); let n = many_shots q.shots in let m = many_seens q.seens in series_refusal_def q n m; series_checks_def q; shots_are q.shots; seens_are q.seens; scale_is q.series_scale;
  is_there 0Z q.first 84_005Z; is_there 0Z q.last 84_005Z; is_there 1Z q.step 366Z; is_there 1Z q.length 366Z; is_there 0Z q.ahead 366Z; is_there 0Z q.behind 366Z; is_there 0Z q.fit_to 3Z; is_there 2Z q.least 400Z; in__def 1Z q.step 366Z;
  (if 0Z < q.step then dates_fit (q.last - q.first) q.step else ()); match series_checks q with [ a; b; c; d; e; f; g ] -> seven a b c d e f g | _ -> ()
let (rings_refused @ total) (q : rings) : {u : unit | let why = refusal_of (Rings q) in why = first_reason (Plain_rings.rings_checks q) && (why <> 0Z || Rings_laws.is_sound q)} =
  refusal_of_def (Rings q); let n = many_rings q.profile in rings_refusal_def q n; Plain_rings.rings_checks_def q; rings_there q.profile; scale_is q.rings_scale; in__def 4Z n 64Z; is_there 1Z q.threshold 1_000_000_000_000_000Z; is_there 0Z q.degree 12Z;
  in__def 0Z q.degree 12Z; is_there 0Z q.inner 1_000_000Z; is_there 1Z q.width 1_000_000Z; Rings_laws.is_sound_def q; match Plain_rings.rings_checks q with [ a; b; c; d; e; f ] -> six a b c d e f | _ -> ()
let (cells_refused @ total) (q : cells) : {u : unit | let why = refusal_of (Cells q) in why = first_reason (Plain_cells.cells_checks q) && (why <> 0Z || Cells_laws.is_sound q)} =
  refusal_of_def (Cells q); let n = many_cells q.pairs in cells_refusal_def q n; Plain_cells.cells_checks_def q; cells_there q.pairs; scale_is q.ratio; scale_is q.area; in__def 1Z n 1_000Z; is_there 1Z q.whole_cell 1_000_000_000_000_000_000Z;
  in__def 1Z q.whole_cell 1_000_000_000_000_000_000Z; is_there 2Z q.at_least 1_000Z; Cells_laws.is_sound_def q; match Plain_cells.cells_checks q with [ a; b; c; d; e ] -> five a b c d e | _ -> ()
let (refused_is @ total) (n : question) : {u : unit | refusal_of n = first_reason (Rule_plain.checks_of n) && (refusal_of n <> 0Z || is_sound n)} =
  Rule_plain.checks_of_def n; is_sound_def n; match n with Series q -> series_refused q | Rings q -> rings_refused q | Cells q -> cells_refused q

(* {1 The answer is right, and there is no other} *)

let (answer_right @ total) (n : question) : {u : unit | Rule_plain.right_for n (answer n)} =
  let a = answer n in answer_def n; refused_is n; Rule_plain.right_for_def n a; ends_right_def true (Rule_plain.checks_of n) (Rule_plain.says n a) a; let why = refusal_of n in
  if why <> 0Z then Common_laws.alone_told why
  else begin
    Common_laws.begins_told (figures n); figures_def n; Rule_plain.says_def n a; is_sound_def n; match n with Series q -> Series_laws.series_told q | Rings q -> Rings_laws.rings_told q | Cells q -> Cells_laws.cells_told q end
let (says_one @ total) (n : {n : question | is_sound n}) (a : {a : t option list | gives a 0Z 0Z && Rule_plain.says n a}) (b : {b : t option list | gives b 0Z 0Z && Rule_plain.says n b}) : {u : unit | a === b} =
  Rule_plain.says_def n a; Rule_plain.says_def n b; is_sound_def n; match n with Series q -> Series_laws.series_one q a b | Rings q -> Rings_laws.rings_one q a b | Cells q -> Cells_laws.cells_one q a b
let (answer_one @ total) (n : question) (a : {a : t option list | Rule_plain.right_for n a}) (b : {b : t option list | Rule_plain.right_for n b}) : {u : unit | a === b} =
  Rule_plain.right_for_def n a; Rule_plain.right_for_def n b; refused_is n; Common_laws.ends_one true (Rule_plain.checks_of n) a b (Rule_plain.says n a) (Rule_plain.says n b) (fun _ -> says_one n a b)
