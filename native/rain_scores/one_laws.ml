(* One answer is right for a line, and no other. That a question has one index only is not proved here but in Lean, by Asked.vox_right of lean/Asked.lean, and so
   it stands as an argument here: whoever has it for all numbers has the law for all lines. *)
open Bigint
open Word_spec
open Asked_spec
open Asking_spec
open Plain
open Plain_range
open Plain_rain
open Plain_gamma
open Plain_area
open Range_laws
open Limits_laws
open Rule_plain

type from_lean = { one : (a : t) -> (b : t) -> (x : t) -> (l : t list) -> (k : t) -> (why : t) -> (m : t) -> (how : t) -> {u : unit | Proved_spec.is_one a b x l k why m how} @@ total }

let (told_one @ total) (lean : from_lean) (r : {r : rain_asked | is_measured r}) (k : t option) (why : {why : t | is_told r k why}) (m : t option) (how : {how : t | is_told r m how}) : {u : unit | k === m && why = how} =
  is_told_def r k why; is_told_def r m how;
  if reason_known r <> 0Z then ()
  else begin
    let a = r.rain_scale.a in let b = r.rain_scale.b in let x = rain_in_all r r.season in let l = past_rains r r.past in Gamma_laws.premise_met r;
    let i = (match k with Some k -> k | None -> 0Z) in let j = (match m with Some m -> m | None -> 0Z) in Proved_spec.is_one_def a b x l i why j how; lean.one a b x l i why j how end
let (score_one @ total) (lean : from_lean) (r : {r : rain_asked | is_measured r}) (a : {a : t option list | gives a 0Z 0Z && says_score r a}) (b : {b : t option list | gives b 0Z 0Z && says_score r b}) : {u : unit | a === b} =
  says_score_def r a; says_score_def r b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z;
  match a, b with [ _; k; Some why; Some _; Some _ ], [ _; m; Some how; Some _; Some _ ] -> told_one lean r k why m how | _ -> ()
let rec (cells_one @ total) (lean : from_lean) (q : {q : cells_asked | is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z}) (cells : t list) (i : t) (l : {l : t option list | cells_told q q.each.days cells i l}) (m : {m : t option list | cells_told q q.each.days cells i m}) : {u : unit | l === m} =
  let days = q.each.days in cells_told_def q days cells i l; cells_told_def q days cells i m; is_measured_def q.each;
  match cells, l, m with
  | _ :: c, k :: Some why :: r, n :: Some how :: s -> Area_laws.cell_measured q days i; told_one lean (Plain_cells.cell_asked q days i) k why n how; cells_one lean q c (i + 1Z) r s
  | _ -> ()
let (area_one @ total) (lean : from_lean) (q : {q : cells_asked | is_measured q.each && 1Z <= q.fine && q.fine <= 1_000Z}) (a : {a : t option list | gives a 0Z 0Z && says_area q a}) (b : {b : t option list | gives b 0Z 0Z && says_area q b}) : {u : unit | a === b} =
  says_area_def q a; says_area_def q b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; is_measured_def q.each; is_sound_rain_def q.each;
  match a, b with
  | _ :: m :: Some _ :: Some k :: l, _ :: n :: Some _ :: Some _ :: r ->
    cells_one lean q q.each.cells 0Z l r;
    (match m, n with
      | Some m, Some n -> let s = q.each.rain_scale in Score_laws.product_up k q.fine; Score_laws.product_up (k * q.fine) s.b; Cells_laws.one_nearest (weighed_scores q.each.cells l * s.a) (k * q.fine * s.b) m n
      | _ -> ())
  | _ -> ()
let (answer_one @ total) (lean : from_lean) (n : ask) (a : {a : t option list | right_for n a}) (b : {b : t option list | right_for n b}) : {u : unit | a === b} =
  right_for_def n a; right_for_def n b; limits_are n; is_accepted_def n;
  Common_laws.ends_one true (Plain_limits.checks_for n) a b (says n a) (says n b) (fun _ -> says_def n a; says_def n b; match n with Score r -> score_one lean r a b | Area q -> area_one lean q a b)
let (one_answer @ total) (lean : from_lean) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  match asked_in l with
  | None -> Rule_laws.without_question l a; Rule_laws.without_question l b; Common_laws.alone_one 2Z a b
  | Some n -> Rule_laws.with_question l n a; Rule_laws.with_question l n b; answer_one lean n a b
