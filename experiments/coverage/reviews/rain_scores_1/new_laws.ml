(* Which reason an area has, exactly when. *)
let (area_reasons_are @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) :
    {u : unit | let a = Question_spec.answer (Asking_spec.Area q) in let why = Reader_laws.reason_in a in let open_ = Plain_area.undecided_in (Reader_laws.marks_in a) in let k = Reader_laws.weight_in a in let all = Reader_laws.weight_sum q.Asked_spec.each.Asked_spec.cells in
      (why = 3Z) === open_ && (why = 1Z) === (not open_ && k = 0Z) && (why = 2Z) === (not open_ && Bigint.( <= ) 1Z k && q.Asked_spec.all_needed && Bigint.( < ) k all)} =
  let a = Question_spec.answer (Asking_spec.Area q) in Reader_laws.area_is q; Reader_laws.weight_behind q; Plain_area.says_area_def q a; Reader_laws.marks_in_def a; Reader_laws.reason_in_def a; Reader_laws.value_in_def a; Reader_laws.weight_in_def a
(* The score and the reason of each cell are those that the program gives to the question of section 2 about this cell alone, with the weight 1 and the scale fine / 1. *)
let[@def] alone_is (q : Asked_spec.cells_asked) (i : Bigint.t) (v : Bigint.t option) (why : Bigint.t) : bool =
  let a = Question_spec.answer (Asking_spec.Score (Plain_cells.cell_asked q q.Asked_spec.each.Asked_spec.days i)) in
  (match v, Reader_laws.value_in a with Some v, Some k -> v = k | None, None -> true | _ -> false) && why = Reader_laws.reason_in a
let[@def] rec each_alone (q : Asked_spec.cells_asked) (cells : Bigint.t list) (i : Bigint.t) (l : Bigint.t option list) : bool =
  match cells, l with [], [] -> true | _ :: c, v :: Some why :: r -> alone_is q i v why && each_alone q c (Bigint.( + ) i 1Z) r | _ -> false
let rec (as_many_days @ total) (i : Bigint.t) (l : Asked_spec.day_rain list) : {u : unit | Plain_range.amount_of (Plain_cells.only_cell i l) = Plain_range.amount_of l} =
  Plain_cells.only_cell_def i l; Plain_range.amount_of_def l; Plain_range.amount_of_def (Plain_cells.only_cell i l); match l with [] -> () | _ :: r -> as_many_days i r
let (all_checks @ total) (r : Asked_spec.rain_asked) : {u : unit | (Common_plain.first_reason (Plain_range.rain_checks r) = 0Z) === (match Plain_range.rain_checks r with
      | [ a; b; c; d; e; f; g ] -> not (a.Common_plain.holds_ || b.Common_plain.holds_ || c.Common_plain.holds_ || d.Common_plain.holds_ || e.Common_plain.holds_ || f.Common_plain.holds_ || g.Common_plain.holds_) | _ -> false)} =
  Plain_range.rain_checks_def r;
  match Plain_range.rain_checks r with
  | [ a; b; c; d; e; f; g ] -> Common_plain.first_reason_def [ a; b; c; d; e; f; g ]; Common_plain.first_reason_def [ b; c; d; e; f; g ]; Common_plain.first_reason_def [ c; d; e; f; g ]; Common_plain.first_reason_def [ d; e; f; g ]; Common_plain.first_reason_def [ e; f; g ]; Common_plain.first_reason_def [ f; g ]; Common_plain.first_reason_def [ g ]; Common_plain.first_reason_def []
  | _ -> ()
let (cell_is_asked @ total) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) (i : Bigint.t) : {u : unit | Reader_laws.is_asked (Asking_spec.Score (Plain_cells.cell_asked q q.Asked_spec.each.Asked_spec.days i))} =
  let d = q.Asked_spec.each.Asked_spec.days in let r = Plain_cells.cell_asked q d i in let n = Asking_spec.Score r in let m = Asking_spec.Area q in Reader_laws.is_asked_def n; Reader_laws.is_asked_def m; Plain_limits.checks_for_def n; Limits_laws.limits_are m; Limits_spec.refusal_of_def m; Range_laws.rain_refused q.Asked_spec.each;
  Reader_laws.area_is q; Limits_laws.is_measured_def q.Asked_spec.each; Area_laws.cell_measured q d i; Limits_laws.is_measured_def r; Range_laws.is_sound_rain_def r; all_checks q.Asked_spec.each; all_checks r; Plain_range.rain_checks_def q.Asked_spec.each; Plain_range.rain_checks_def r; Plain_cells.cell_asked_def q d i; as_many_days i d;
  Plain_range.amount_of_def [ 1Z ]; Plain_range.amount_of_def ([] : Bigint.t list); Plain_range.off_def 1Z 1Z 1_000Z; Plain_range.off_def 1Z (Plain_range.amount_of r.Asked_spec.past) 200Z; Cells_laws.cell_sound q d i; Area_laws.cell_in i d; Plain_range.bad_weight_def [ 1Z ]; Plain_range.bad_weight_def ([] : Bigint.t list); Plain_range.off_def 1Z 1Z 1_000_000_000Z; Plain_range.off_def 1Z q.Asked_spec.fine 1_000_000_000Z; Plain_range.bad_scale_def r.Asked_spec.rain_scale; Range_laws.starts_are (-1Z) (Plain_range.days_in r.Asked_spec.days)
let rec (cells_alone_from @ total) (lean : One_laws.from_lean) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) (cells : Bigint.t list) (i : Bigint.t) (l : {l : Bigint.t option list | Plain_area.cells_told q q.Asked_spec.each.Asked_spec.days cells i l}) : {u : unit | each_alone q cells i l} =
  let d = q.Asked_spec.each.Asked_spec.days in Plain_area.cells_told_def q d cells i l; each_alone_def q cells i l;
  match cells, l with
  | _ :: c, v :: Some why :: r -> let p = Plain_cells.cell_asked q d i in let a = Question_spec.answer (Asking_spec.Score p) in cell_is_asked q i; Reader_laws.score_is p; One_laws.told_one lean p v why (Reader_laws.value_in a) (Reader_laws.reason_in a); alone_is_def q i v why; cells_alone_from lean q c (Bigint.( + ) i 1Z) r
  | _ -> ()
let (cells_are_alone @ total) (lean : One_laws.from_lean) (q : {q : Asked_spec.cells_asked | Reader_laws.is_asked (Asking_spec.Area q)}) : {u : unit | each_alone q q.Asked_spec.each.Asked_spec.cells 0Z (Reader_laws.marks_in (Question_spec.answer (Asking_spec.Area q)))} =
  Reader_laws.cells_have_theirs q; cells_alone_from lean q q.Asked_spec.each.Asked_spec.cells 0Z (Reader_laws.marks_in (Question_spec.answer (Asking_spec.Area q)))
