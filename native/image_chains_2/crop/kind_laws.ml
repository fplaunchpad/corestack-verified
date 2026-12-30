(* The figures of a question that is not refused: those of crop_spec.ml are right by plain_crop.ml, and no others are. *)
open Bigint
open Frac_spec
open Plain_middle
open Crop_form
open Crop_spec
open Plain_crop
open Date_laws
open Unit_laws
open Fill_laws
open Far_laws
open Products

(* {1 The nearest centre}  [s] is the whole series. *)

let (far_order @ total) (w : {w : t | 0Z < w}) (d : t) (x : {x : frac | is_far w d x}) (e : t) (y : {y : frac | is_far w e y}) : {u : unit | (d < e) === smaller_value x y} =
  is_far_def w d x; is_far_def w e y; smaller_value_def x y; let m = w * w in let p = x.low * y.low in Quotient_laws.product_up w w; Quotient_laws.product_up x.low y.low;
  times_same (d * x.low) (x.top * m) y.low; brackets d x.low y.low; last_two x.top m y.low; times_same (e * y.low) (y.top * m) x.low; brackets e y.low x.low; last_two y.top m x.low; let _ : {u : unit | y.low * x.low = p} = () in
  times_less d e p; times_less (x.top * y.low) (y.top * x.low) m; Order_laws.sign_kept (d - e) p; Order_laws.sign_kept (x.top * y.low - y.top * x.low) m
let[@def] left_with (q : crop) (but : t option) : t list = match but with None -> q.leave | Some k -> k :: q.leave
let rec (among_is @ total) (k : t) (l : t list) : {u : unit | Class_spec.is_among k l === is_left k l} = Class_spec.is_among_def k l; is_left_def k l; match l with [] -> () | _ :: r -> among_is k r
let[@def] rec centres_good (q : crop) (l : one_centre list) : bool = match l with [] -> true | c :: r -> many_stored c.numbers = dates_on q q.first && stored_there c.numbers && centres_good q r
let[@def] in_whole (w : t) (c : one_centre) : Centre_spec.centre = { Centre_spec.kind = c.kind; at_dates = at_whole w c.numbers }
let (use_is @ total) (q : {q : crop | 0Z < q.step}) (w : {w : t | good_unit w}) (s : {s : t option list | are_series q w q.first s}) (but : t option) (c : {c : one_centre | many_stored c.numbers = dates_on q q.first && stored_there c.numbers}) :
    {u : unit | let m = in_whole w c in Centre_spec.in_use s (left_with q but) m === usable q  (fit_for q) but c && is_far w (Centre_spec.squares_of s m.Centre_spec.at_dates) (far_centre q c)} =
  let f = fit_for q in let m = in_whole w c in in_whole_def w c; centre_is q w q.first s c.numbers; far_centre_def q c; far_of_def q f c; far_from_def q q.first c.numbers; Centre_spec.in_use_def s (left_with q but) m; usable_def q f but c; left_with_def q but; among_is c.kind q.leave;
  match but with None -> () | Some k -> Class_spec.is_among_def c.kind (k :: q.leave)
let[@def] is_found (w : t) (q : crop) (f : Centre_spec.found option) (g : chosen option) : bool =
  match f, g with None, None -> true | Some f, Some g -> f.Centre_spec.at_place = g.at_number && f.Centre_spec.its_kind = g.centre_.kind && is_far w f.Centre_spec.far (far_centre q g.centre_) | _ -> false
let rec (near_is @ total) (q : {q : crop | 0Z < q.step}) (w : {w : t | good_unit w}) (s : {s : t option list | are_series q w q.first s}) (but : t option) (l : {l : one_centre list | centres_good q l}) (i : t) :
    {u : unit | is_found w q (Centre_spec.nearest_in s (left_with q but) i (whole_centres w l)) (near_in q but l i) && all_low_far q l} =
  let m = whole_centres w l in centres_good_def q l; whole_centres_def w l; Centre_spec.nearest_in_def s (left_with q but) i m; near_in_def q but l i; all_low_far_def q l; is_found_def w q (Centre_spec.nearest_in s (left_with q but) i m) (near_in q but l i);
  match l with
  | [] -> ()
  | c :: r ->
    near_is q w s but r (i + 1Z); use_is q w s but c; in_whole_def w c; at_whole_def w c.numbers; let d = Centre_spec.squares_of s (at_whole w c.numbers) in is_far_def w d (far_centre q c); good_unit_def w;
    let f = Centre_spec.nearest_in s (left_with q but) (i + 1Z) (whole_centres w r) in let g = near_in q but r (i + 1Z) in is_found_def w q f g; (match f, g with Some f, Some g -> far_order w f.Centre_spec.far (far_centre q g.centre_) d (far_centre q c) | _ -> ())
let (first_is @ total) (q : {q : crop | 0Z < q.step && centres_good q q.centres}) (w : {w : t | good_unit w}) (s : {s : t option list | are_series q w q.first s}) (but : t option) :
    {u : unit | is_found w q (Centre_spec.nearest_in s (left_with q but) 1Z (whole_centres w q.centres)) (chosen_in q  (fit_for q) but q.centres q.centres 1Z)} =
  near_is q w s but q.centres 1Z; chosen_first q but q.centres

(* {1 The whole series} *)

let rec (known_is @ total) (q : {q : crop | 0Z < q.step}) (w : t) (d : t) (s : {s : t option list | are_series q w d s}) : {u : unit | Figure_spec.long_ (Figure_spec.known_values s) = known_dates q  (fit_for q) d} =
  are_series_def q w d s; Figure_spec.known_values_def s; Figure_spec.long__def (Figure_spec.known_values s); known_dates_def q  (fit_for q) d; match s with [] -> () | v :: r -> is_series_def q w d v; known_is q w (d + q.step) r
let[@def] rec full_from (q : crop) (w : t) (d : t) : full list = if q.last < d || q.step <= 0Z then [] else full_told q w d :: full_from q w (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (all_full_is @ total) (q : crop) (w : t) (d : t) : {u : unit | all_full (gaps_of q) w (points_at q w q.first) (dated_from q w d (told_from q d)) === full_from q w d} =
  told_from_def q d; dated_from_def q w d (told_from q d); full_from_def q w d; all_full_def (gaps_of q) w (points_at q w q.first) (dated_from q w d (told_from q d));
  if q.last < d || q.step <= 0Z then () else begin dated_at_def q w d; full_told_def q w d; all_full_is q w (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (told_up @ total) (q : {q : crop | is_good q}) (d : t) : {u : unit | are_up (values_told (told_from q d))} =
  told_from_def q d; values_told_def (told_from q d); are_up_def (values_told (told_from q d)); if q.last < d || q.step <= 0Z then () else begin told_is q d; same_worth_def (told_at q d).value (value_at q  (fit_for q) d); told_up q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] first_unit (q : crop) : t = unit_of (values_told (told_from q q.first))
let (filled_is @ total) (q : {q : crop | is_good q}) : {u : unit | fill_series q (told_series q) === full_from q (first_unit q) q.first && is_unit q (first_unit q)} =
  series_is q; let l = told_series q in fill_series_def q l; first_unit_def q; let w = first_unit q in points_at_def q w q.first; all_full_is q w q.first; told_up q q.first; unit_fits (values_told l); is_unit_def q w
let rec (full_up @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : {d : t | q.last < d || reaches q q.first d}) : {u : unit | are_up (values_full (full_from q w d))} =
  is_good_def q; full_from_def q w d; values_full_def (full_from q w d); are_up_def (values_full (full_from q w d));
  if q.last < d then () else begin full_is q w d; same_worth_def (full_told q w d).worth_is (full_at q  (fit_for q) d); one_step_on q q.first d; full_up q w (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (whole_series @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (z : t) (d : {d : t | (q.last < d || reaches q q.first d) && all_fit z (values_full (full_from q w d))}) :
    {u : unit | are_series q z d (wholes z (values_full (full_from q w d)))} =
  is_good_def q; let l = values_full (full_from q w d) in full_from_def q w d; values_full_def (full_from q w d); all_fit_def z l; wholes_def z l; are_series_def q z d (wholes z l);
  if q.last < d then ()
  else begin
    full_is q w d; one_step_on q q.first d; whole_series q w z (d + q.step); let v = (full_told q w d).worth_is in let y = full_at q  (fit_for q) d in same_worth_def v y; maybe_in_unit_def z v; is_series_def q z d (maybe_in_unit z v);
    (match v, y with Some v, Some y -> whole_is z v; whole_same z (in_unit z v) v y | _ -> ()) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let[@def] all_values (q : crop) : frac option list = values_full (full_from q (first_unit q) q.first)
let[@def] last_unit (q : crop) : t = one_unit (all_values q)
let (last_is @ total) (q : {q : crop | is_good q}) : {u : unit | let w = last_unit q in good_unit w && are_series q w q.first (wholes w (all_values q))} =
  let u_ = first_unit q in filled_is q; reaches_def q q.first q.first; full_up q u_ q.first; all_values_def q; last_unit_def q; let l = all_values q in one_unit_def l; unit_fits l; let k = Image_spec.two_to 149Z in let a = unit_of l in
  Image_laws.powers 149Z; Quotient_laws.product_up a k; let w = last_unit q in times_of a w k; let _ : {u : unit | w = k * a} = () in times_of k w a; good_unit_def w; wider_fits a w l; whole_series q u_ w q.first

(* {1 The kind} *)

let (one_far @ total) (q : {q : crop | 0Z < q.far_by.b}) (w : {w : t | 0Z < w}) (d : t) (x : {x : frac | is_far w d x}) : {u : unit | In_fits.Plain_series.is_near (far_given q w (Some d)) x q.far_by} =
  is_far_def w d x; far_given_def q w (Some d); Quotient_laws.product_up w w; let v = { top = d; low = w * w } in let r = Dividing.rounded v q.far_by in let _ : {u : unit | r = rounded v q.far_by} = () in In_fits.Near_laws.near_told v x q.far_by
let[@def] kind_of_answer (q : crop) (w : t) (a : t option list) : bool =
  match a with [ kind; why; place; far; next; next_far; dates ] -> kind_right q  (fit_for q) kind why place (far_given q w far) next (far_given q w next_far) dates | _ -> false
let (kind_told @ total) (q : {q : crop | is_good q && centres_good q q.centres}) : {u : unit | let w = last_unit q in kind_of_answer q w (nearest_of q w (all_values q))} =
  is_good_def q; let w = last_unit q in last_is q; good_unit_def w; let s = wholes w (all_values q) in let m = whole_centres w q.centres in let f = fit_for q in nearest_of_def q w (all_values q); Centre_spec.nearest_answer_def s q.leave q.least m; let k = known_dates q f q.first in known_is q w q.first s;
  let a = nearest_of q w (all_values q) in kind_of_answer_def q w a; first_is q w s None; left_with_def q None; far_given_def q w None; let l = q.centres in
  In_fits.Near_laws.is_that (Some k) k; In_fits.Near_laws.is_that (Some 0Z) 0Z; In_fits.Near_laws.is_that (Some 1Z) 1Z; In_fits.Near_laws.is_that (Some 2Z) 2Z; In_fits.Near_laws.gone_is None;
  let x = Centre_spec.nearest_in s q.leave 1Z m in let y = chosen_in q f None l l 1Z in is_found_def w q x y;
  (match a with [ kind; why; place; far; next; next_far; dates ] -> kind_right_def q f kind why place (far_given q w far) next (far_given q w next_far) dates | _ -> ());
  if k < q.least then ()
  else match x, y with
    | Some x, Some c ->
      let but = Some x.Centre_spec.its_kind in left_with_def q but; first_is q w s but; far_centre_def q c.centre_; one_far q w x.Centre_spec.far (far_centre q c.centre_); In_fits.Near_laws.is_that (Some c.centre_.kind) c.centre_.kind; In_fits.Near_laws.is_that (Some c.at_number) c.at_number;
      let u_ = Centre_spec.nearest_in s (left_with q but) 1Z m in let n = chosen_in q f but l l 1Z in is_found_def w q u_ n; (match u_, n with Some u_, Some n -> far_centre_def q n.centre_; one_far q w u_.Centre_spec.far (far_centre q n.centre_); In_fits.Near_laws.is_that (Some n.centre_.kind) n.centre_.kind | _ -> ())
    | _ -> ()

(* {1 The dates} *)

let (date_right_told @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : {d : t | reaches q q.first d && d <= q.last}) :
    {u : unit | let v = told_at q d in let m = full_told q w d in date_right q  (fit_for q) d (value_given q m.worth_is) (Some v.way) v.mark_is (Some m.how)} =
  is_good_def q; let f = fit_for q in let v = told_at q d in let m = full_told q w d in told_is q d; full_is q w d; same_worth_def m.worth_is (full_at q f d); value_given_def q m.worth_is; date_right_def q f d (value_given q m.worth_is) (Some v.way) v.mark_is (Some m.how);
  In_fits.Near_laws.is_that (Some v.way) v.way; In_fits.Near_laws.is_that (Some m.how) m.how; In_fits.Near_laws.gone_is None; (match v.mark_is with None -> () | Some k -> In_fits.Near_laws.is_that (Some k) k);
  match m.worth_is, full_at q f d with Some x, Some y -> let r = Dividing.rounded x q.by in let _ : {u : unit | r = rounded x q.by} = () in In_fits.Near_laws.near_told x y q.by | _ -> ()
let rec (dates_told @ total) (q : {q : crop | is_good q}) (w : {w : t | is_unit q w}) (d : {d : t | q.last < d || reaches q q.first d}) : {u : unit | dates_right q  (fit_for q) d (dates_given q (told_from q d) (full_from q w d))} =
  is_good_def q; let a = dates_given q (told_from q d) (full_from q w d) in told_from_def q d; full_from_def q w d; dates_given_def q (told_from q d) (full_from q w d); dates_right_def q  (fit_for q) d a;
  if q.last < d then () else begin date_right_told q w d; one_step_on q q.first d; dates_told q w (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]

(* {1 The figures} *)

let (figures_told @ total) (q : {q : crop | is_good q && centres_good q q.centres}) : {u : unit | says q (Some 0Z :: figures q)} =
  figures_def q; filled_is q; series_is q; all_values_def q; last_unit_def q; let w = last_unit q in kind_told q; let a = nearest_of q w (all_values q) in kind_of_answer_def q w a; let r = dates_given q (told_from q q.first) (full_from q (first_unit q) q.first) in kind_given_def q w a r;
  reaches_def q q.first q.first; dates_told q (first_unit q) q.first; says_def q (Some 0Z :: figures q)

(* {1 No others}  Each figure is said once: a whole number that is named, or the nearest one to a fraction. *)

let (chosen_low @ total) (q : {q : crop | is_good q && centres_good q q.centres}) (but : t option) : {u : unit | match chosen_in q  (fit_for q) but q.centres q.centres 1Z with None -> true | Some c -> 0Z < (far_of q  (fit_for q) c.centre_).low} =
  is_good_def q; let w = last_unit q in last_is q; near_is q w (wholes w (all_values q)) but q.centres 1Z; chosen_first q but q.centres; near_best q but q.centres 1Z; match chosen_in q  (fit_for q) but q.centres q.centres 1Z with None -> () | Some c -> far_centre_def q c.centre_
let (that_one @ total) (w : t) (v : {v : t option | In_fits.Plain_series.is_ v w}) (x : {x : t option | In_fits.Plain_series.is_ x w}) : {u : unit | v === x} = In_fits.Near_laws.is_that v w; In_fits.Near_laws.is_that x w
let (gone_one @ total) (v : {v : t option | In_fits.Plain_series.is_gone v}) (x : {x : t option | In_fits.Plain_series.is_gone x}) : {u : unit | v === x} = In_fits.Near_laws.gone_is v; In_fits.Near_laws.gone_is x
let (kind_one @ total) (q : {q : crop | is_good q && centres_good q q.centres}) (c : t option) (y : t option) (p : t option) (d : t option) (n : t option) (e : t option) (k : {k : t option | kind_right q  (fit_for q) c y p d n e k})
    (c' : t option) (y' : t option) (p' : t option) (d' : t option) (n' : t option) (e' : t option) (k' : {k' : t option | kind_right q  (fit_for q) c' y' p' d' n' e' k'}) : {u : unit | c === c' && y === y' && p === p' && d === d' && n === n' && e === e' && k === k'} =
  is_good_def q; let f = fit_for q in let l = q.centres in kind_right_def q f c y p d n e k; kind_right_def q f c' y' p' d' n' e' k'; let m = known_dates q f q.first in that_one m k k'; chosen_low q None;
  match (if m < q.least then None else chosen_in q f None l l 1Z) with
  | None -> that_one (if m < q.least then 1Z else 2Z) y y'; gone_one c c'; gone_one p p'; gone_one d d'; gone_one n n'; gone_one e e'
  | Some x ->
    that_one 0Z y y'; that_one x.centre_.kind c c'; that_one x.at_number p p'; In_fits.Near_laws.near_one (far_of q f x.centre_) q.far_by d d'; chosen_low q (Some x.centre_.kind);
    (match chosen_in q f (Some x.centre_.kind) l l 1Z with None -> gone_one n n'; gone_one e e' | Some z -> that_one z.centre_.kind n n'; In_fits.Near_laws.near_one (far_of q f z.centre_) q.far_by e e')
let (date_one @ total) (q : {q : crop | is_good q}) (d : {d : t | reaches q q.first d && d <= q.last}) (v : t option) (w : t option) (m : t option) (h : {h : t option | date_right q  (fit_for q) d v w m h})
    (v' : t option) (w' : t option) (m' : t option) (h' : {h' : t option | date_right q  (fit_for q) d v' w' m' h'}) : {u : unit | v === v' && w === w' && m === m' && h === h'} =
  is_good_def q; let f = fit_for q in date_right_def q f d v w m h; date_right_def q f d v' w' m' h'; filled_is q; full_is q (first_unit q) d; same_worth_def (full_told q (first_unit q) d).worth_is (full_at q f d); that_one (way_at q f d) w w'; that_one (full_way q f d) h h';
  (match full_at q f d with None -> gone_one v v' | Some x -> In_fits.Near_laws.near_one x q.by v v'); match mark_at q f d with None -> gone_one m m' | Some k -> that_one k m m'
let rec (dates_one @ total) (q : {q : crop | is_good q}) (d : {d : t | q.last < d || reaches q q.first d}) (a : {a : t option list | dates_right q  (fit_for q) d a}) (b : {b : t option list | dates_right q  (fit_for q) d b}) : {u : unit | a === b} =
  is_good_def q; dates_right_def q  (fit_for q) d a; dates_right_def q  (fit_for q) d b;
  if q.last < d then () else begin one_step_on q q.first d; match a, b with v :: w :: m :: h :: r, v' :: w' :: m' :: h' :: r' -> date_one q d v w m h v' w' m' h'; dates_one q (d + q.step) r r' | _ -> () end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (figures_one @ total) (q : {q : crop | is_good q && centres_good q q.centres}) (a : {a : t option list | says q (Some 0Z :: a)}) (b : {b : t option list | says q (Some 0Z :: b)}) : {u : unit | a === b} =
  says_def q (Some 0Z :: a); says_def q (Some 0Z :: b); reaches_def q q.first q.first;
  match a, b with c :: y :: p :: d :: n :: e :: k :: r, c' :: y' :: p' :: d' :: n' :: e' :: k' :: r' -> kind_one q c y p d n e k c' y' p' d' n' e' k'; dates_one q q.first r r' | _ -> ()
