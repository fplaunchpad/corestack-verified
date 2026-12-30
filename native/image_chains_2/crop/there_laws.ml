(* What a reader expects of the answer, the second part: when a class and a value are there, said by the figures of the dates, the centres and the numbers of the question alone,
   what a further centre and another scale change, and that the class given is the nearest. [r] are the figures of the dates: value, way, mark and way of the gap, for one after the other. *)
open Bigint
open Frac_spec
open Crop_form
open Crop_spec
open Reader
open Expect_laws

(* {1 The values of the full series} *)

(* A first value is there exactly when its mark is. *)
let[@def] rec honest (l : told list) : bool = match l with [] -> true | v :: r -> (match v.value, v.mark_is with None, None -> true | Some _, Some _ -> true | _ -> false) && honest r
let rec (told_honest @ total) (q : crop) (s : Line_spec.sums) (l : In_fits.Series_spec.date list) : {u : unit | honest (all_told q s l)} = all_told_def q s l; honest_def (all_told q s l); match l with [] -> () | e :: r -> told_of_def q s e; told_honest q s r
let[@def] fills (q : crop) (u_ : t) (all : Gap_spec.point list) (d : t) (l : told list) : full list = all_full (gaps_of q) u_ all (dated_from q u_ d l)
let[@def] spots (q : crop) (u_ : t) (d : t) (l : told list) : Gap_spec.point list = Gap_spec.points_of (gaps_of q) (dated_from q u_ d l)
let rec (spots_told @ total) (q : crop) (u_ : t) (all : Gap_spec.point list) (d : t) (l : {l : told list | honest l}) (low : t) (high : t) :
    {u : unit | let k = kept_between q low high d (dates_given q l (fills q u_ all d l)) in let p = spots q u_ d l in (Gap_spec.latest_before low (high + 1Z) p === None) === not k && (Gap_spec.earliest_after (low - 1Z) high p === None) === not k} =
  honest_def l; fills_def q u_ all d l; spots_def q u_ d l; dated_from_def q u_ d l; let g = gaps_of q in gaps_of_def q; let x = dated_from q u_ d l in all_full_def g u_ all x; Gap_spec.points_of_def g x; let m = fills q u_ all d l in dates_given_def q l m; kept_between_def q low high d (dates_given q l m);
  Gap_spec.latest_before_def low (high + 1Z) (spots q u_ d l); Gap_spec.earliest_after_def (low - 1Z) high (spots q u_ d l);
  match l with
  | [] -> ()
  | v :: r -> spots_told q u_ all (d + q.step) r low high; fills_def q u_ all (d + q.step) r; spots_def q u_ (d + q.step) r; is_kept_def q.mark v.mark_is; maybe_in_unit_def u_ v.value;
    Gap_spec.kept_value_def g { Gap_spec.day = d; worth = maybe_in_unit u_ v.value; mark = (match v.mark_is with Some m -> m | None -> 0Z) }
let[@def] all_given (q : crop) (u_ : t) (l : told list) : t option list = dates_given q l (fills q u_ (spots q u_ q.first l) q.first l)
let rec (gaps_are @ total) (q : crop) (u_ : t) (l : {l : told list | honest l}) (d : t) (s : {s : told list | honest s}) : {u : unit | gaps_told q (all_given q u_ l) d (dates_given q s (fills q u_ (spots q u_ q.first l) d s))} =
  let p = spots q u_ q.first l in let all = all_given q u_ l in all_given_def q u_ l; honest_def s; fills_def q u_ p d s; dated_from_def q u_ d s; let g = gaps_of q in gaps_of_def q; let x = dated_from q u_ d s in all_full_def g u_ p x; let m = fills q u_ p d s in dates_given_def q s m; gaps_told_def q all d (dates_given q s m);
  match s with
  | [] -> ()
  | v :: r ->
    gaps_are q u_ l (d + q.step) r; fills_def q u_ p (d + q.step) r; let e = { Gap_spec.day = d; worth = maybe_in_unit u_ v.value; mark = (match v.mark_is with Some m -> m | None -> 0Z) } in is_kept_def q.mark v.mark_is; maybe_in_unit_def u_ v.value; Gap_spec.kept_value_def g e; Gap_spec.fill_def g p e; Gap_spec.by_line_def g p d;
    Gap_spec.nothing_def 4Z; Gap_spec.nothing_def 5Z; let f = full_of u_ (Gap_spec.fill g p e) in full_of_def u_ (Gap_spec.fill g p e); value_given_def q f.worth_is; is_some_def (value_given q f.worth_is);
    spots_told q u_ p q.first l (d - q.reach) (d - 1Z); spots_told q u_ p q.first l (d + 1Z) (d + q.reach)
let[@def] unit_first (q : crop) : t = unit_of (values_told (told_series q))
let (parts_told @ total) (q : crop) : {u : unit | let l = told_series q in let m = fill_series q l in let v = values_full m in let w = one_unit v in let r = dates_given q l m in
    figures q === kind_given q w (nearest_of q w v) r && r === all_given q (unit_first q) l && m === fills q (unit_first q) (spots q (unit_first q) q.first l) q.first l && honest l} =
  figures_def q; let l = told_series q in unit_first_def q; let u_ = unit_first q in fill_series_def q l; all_given_def q u_ l; spots_def q u_ q.first l; fills_def q u_ (spots q u_ q.first l) q.first l; told_series_def q;
  let s = dates_from q (Image_spec.all_seen (chain_of q) q.shots) q.first in told_honest q (Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to s)) s
let (seven @ total) (q : crop) (w : t) (v : frac option list) (r : t option list) : {u : unit | of_dates (kind_given q w (nearest_of q w v) r) === r} =
  let a = nearest_of q w v in nearest_of_def q w v; Centre_spec.nearest_answer_def (wholes w v) q.leave q.least (whole_centres w q.centres); kind_given_def q w a r; of_dates_def (kind_given q w a r)
let (values_there @ total) (q : crop) : {u : unit | let r = of_dates (figures q) in gaps_told q r q.first r} =
  parts_told q; let l = told_series q in let m = fill_series q l in let v = values_full m in seven q (one_unit v) v (dates_given q l m); gaps_are q (unit_first q) l q.first l; all_given_def q (unit_first q) l

(* {1 When a class is there} *)

let rec (known_told @ total) (q : crop) (w : t) (g : Gap_spec.series) (u_ : t) (p : Gap_spec.point list) (d : t) (l : told list) (n : Chain_spec.stored list) :
    {u : unit | let m = all_full g u_ p (dated_from q u_ d l) in let r = dates_given q l m in let s = wholes w (values_full m) in Figure_spec.long_ (Figure_spec.known_values s) = dates_known r && Centre_spec.covers s (wholes w (numbers_of n)) === has_all n r} =
  dated_from_def q u_ d l; let x = dated_from q u_ d l in all_full_def g u_ p x; let m = all_full g u_ p x in let r = dates_given q l m in dates_given_def q l m; values_full_def m; wholes_def w (values_full m); let s = wholes w (values_full m) in Figure_spec.known_values_def s; Figure_spec.long__def (Figure_spec.known_values s);
  dates_known_def r; has_all_def n r; numbers_of_def n; wholes_def w (numbers_of n); Centre_spec.covers_def s (wholes w (numbers_of n));
  match l, m with
  | _ :: k, f :: _ -> (match n with c :: e -> known_told q w g u_ p (d + q.step) k e; number_of_def c; maybe_in_unit_def w (number_of c); is_some_def c.Chain_spec.n | [] -> known_told q w g u_ p (d + q.step) k []); value_given_def q f.worth_is; is_some_def (value_given q f.worth_is); maybe_in_unit_def w f.worth_is
  | _ -> ()
let rec (among_told @ total) (v : t) (l : t list) : {u : unit | Class_spec.is_among v l === on_list v l} = Class_spec.is_among_def v l; on_list_def v l; match l with [] -> () | _ :: r -> among_told v r
(* The series [s] and the figures [r] say the same: which dates have a value. *)
let[@def] full_series (q : crop) : frac option list = values_full (fill_series q (told_series q))
let[@def] whole_series (q : crop) : t option list = wholes (one_unit (full_series q)) (full_series q)
let (use_told @ total) (q : crop) (leave : t list) (c : one_centre) :
    {u : unit | let w = one_unit (full_series q) in let r = of_dates (figures q) in Centre_spec.in_use (whole_series q) leave { Centre_spec.kind = c.kind; at_dates = wholes w (numbers_of c.numbers) } === can_be leave r c && Figure_spec.long_ (Figure_spec.known_values (whole_series q)) = dates_known r} =
  parts_told q; full_series_def q; whole_series_def q; let l = told_series q in let v = full_series q in let w = one_unit v in seven q w v (dates_given q l (fill_series q l)); let r = of_dates (figures q) in among_told c.kind leave; can_be_def leave r c;
  let u_ = unit_first q in let p = spots q u_ q.first l in fills_def q u_ p q.first l; known_told q w (gaps_of q) u_ p q.first l c.numbers; Centre_spec.in_use_def (whole_series q) leave { Centre_spec.kind = c.kind; at_dates = wholes w (numbers_of c.numbers) }
let rec (found_told @ total) (q : crop) (leave : t list) (i : t) (l : one_centre list) :
    {u : unit | let w = one_unit (full_series q) in let r = of_dates (figures q) in match Centre_spec.nearest_in (whole_series q) leave i (whole_centres w l) with
      | None -> not (some_can leave r l) | Some f -> some_can leave r l && i <= f.Centre_spec.at_place && (match centre_at (f.Centre_spec.at_place - i) l with Some c -> c.kind = f.Centre_spec.its_kind && can_be leave r c | None -> false)} =
  let w = one_unit (full_series q) in let r = of_dates (figures q) in whole_centres_def w l; Centre_spec.nearest_in_def (whole_series q) leave i (whole_centres w l); some_can_def leave r l;
  match l with
  | [] -> ()
  | c :: k -> use_told q leave c; found_told q leave (i + 1Z) k; centre_at_def 0Z l; (match Centre_spec.nearest_in (whole_series q) leave (i + 1Z) (whole_centres w k) with None -> () | Some f -> centre_at_def (f.Centre_spec.at_place - i) l)
let (class_there @ total) (q : crop) : {u : unit | class_told q (figures q)} =
  parts_told q; full_series_def q; whole_series_def q; let l = told_series q in let v = full_series q in let w = one_unit v in let r = dates_given q l (fill_series q l) in seven q w v r; class_told_def q (figures q); let a = nearest_of q w v in nearest_of_def q w v; kind_given_def q w a r;
  let s = whole_series q in let m = whole_centres w q.centres in Centre_spec.nearest_answer_def s q.leave q.least m; use_told q [] { kind = 0Z; numbers = [] }; found_told q q.leave 1Z q.centres;
  (match a with [ kind; _; place; far; next; next_far; _ ] -> far_given_def q w far; far_given_def q w next_far; is_some_def (far_given q w far); is_some_def (far_given q w next_far); is_some_def next; is_none_def kind; is_none_def place; is_none_def (far_given q w far); is_none_def next; is_none_def (far_given q w next_far) | _ -> ());
  match Centre_spec.nearest_in s q.leave 1Z m with None -> () | Some f -> found_told q (f.Centre_spec.its_kind :: q.leave) 1Z q.centres

(* {1 One more centre}  It is put in at any place, counted from 0. *)

let rec (dates_alike @ total) (q : crop) (p : {p : crop | same_dates q p && p.seens === q.seens}) (l : Image_spec.seen list) (d : t) : {u : unit | dates_from p l d === dates_from q l d} =
  same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; dates_from_def p l d; dates_from_def q l d; if q.last < d || q.step <= 0Z then ()
  else begin date_at_def p l d; date_at_def q l d; let s = series_of q in let k = series_of p in series_of_def q; series_of_def p; In_fits.Series_spec.date_of_def s d; In_fits.Series_spec.date_of_def k d; In_fits.Series_spec.own_window_def s d; In_fits.Series_spec.own_window_def k d; In_fits.Series_spec.seen_window_def s d; In_fits.Series_spec.seen_window_def k d; dates_alike q p l (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (centres_same @ total) (q : crop) (l : one_centre list) :
    {u : unit | let p = with_centres q l in let v = full_series q in let r = of_dates (figures q) in figures p === kind_given q (one_unit v) (Centre_spec.nearest_answer (whole_series q) q.leave q.least (whole_centres (one_unit v) l)) r
      && figures q === kind_given q (one_unit v) (Centre_spec.nearest_answer (whole_series q) q.leave q.least (whole_centres (one_unit v) q.centres)) r && of_dates (figures p) === r} =
  let p = with_centres q l in with_centres_def q l; changed_def q q.shots q.seens l q.by q.far_by; changed_def q p.shots p.seens p.centres p.by p.far_by; same_dates_def q p; chain_of_def q; chain_of_def p; seen_images_def q; seen_images_def p; all_dates_def q q.first; all_dates_def p q.first; dates_alike q p (seen_images q) q.first; told_same q p;
  figures_def p; figures_def q; let k = told_series q in full_same q p k; let m = fill_series q k in given_same q p k m; full_series_def q; whole_series_def q; let v = full_series q in let w = one_unit v in let r = dates_given q k m in seven q w v r; seven p w v r;
  nearest_of_def p w v; nearest_of_def q w v; let a = nearest_of p w v in kind_given_def p w a r; kind_given_def q w a r;
  (match a with [ _; _; _; far; _; next_far; _ ] -> far_given_def p w far; far_given_def q w far; far_given_def p w next_far; far_given_def q w next_far | _ -> ())
let[@def] same_found (i : t) (f : Centre_spec.found option) (g : Centre_spec.found option) : bool =
  match f, g with None, None -> true | Some f, Some g -> g.Centre_spec.at_place = (if f.Centre_spec.at_place <= i then f.Centre_spec.at_place else f.Centre_spec.at_place + 1Z) && f.Centre_spec.its_kind = g.Centre_spec.its_kind && f.Centre_spec.far = g.Centre_spec.far | _ -> false
let rec (all_moved @ total) (w : t) (s : t option list) (leave : t list) (n : t) (i : {i : t | i < n}) (l : one_centre list) : {u : unit | same_found i (Centre_spec.nearest_in s leave n (whole_centres w l)) (Centre_spec.nearest_in s leave (n + 1Z) (whole_centres w l))} =
  whole_centres_def w l; Centre_spec.nearest_in_def s leave n (whole_centres w l); Centre_spec.nearest_in_def s leave (n + 1Z) (whole_centres w l); same_found_def i (Centre_spec.nearest_in s leave n (whole_centres w l)) (Centre_spec.nearest_in s leave (n + 1Z) (whole_centres w l));
  match l with [] -> () | _ :: r -> all_moved w s leave (n + 1Z) i r; same_found_def i (Centre_spec.nearest_in s leave (n + 1Z) (whole_centres w r)) (Centre_spec.nearest_in s leave (n + 1Z + 1Z) (whole_centres w r))
(* [n] is the place of the first of [l], and the new one is put in behind [i] of them. *)
let rec (one_put @ total) (q : crop) (leave : t list) (n : t) (i : {i : t | 0Z <= i}) (c : {c : one_centre | not (can_be leave (of_dates (figures q)) c)}) (l : one_centre list) :
    {u : unit | let w = one_unit (full_series q) in let s = whole_series q in same_found (n - 1Z + i) (Centre_spec.nearest_in s leave n (whole_centres w l)) (Centre_spec.nearest_in s leave n (whole_centres w (put_centre_in i c l)))} =
  let w = one_unit (full_series q) in let s = whole_series q in let m = put_centre_in i c l in put_centre_in_def i c l; whole_centres_def w l; whole_centres_def w m; Centre_spec.nearest_in_def s leave n (whole_centres w l); Centre_spec.nearest_in_def s leave n (whole_centres w m); use_told q leave c;
  same_found_def (n - 1Z + i) (Centre_spec.nearest_in s leave n (whole_centres w l)) (Centre_spec.nearest_in s leave n (whole_centres w m));
  match l with
  | [] -> whole_centres_def w []; Centre_spec.nearest_in_def s leave (n + 1Z) []
  | v :: r ->
    if i <= 0Z then all_moved w s leave n (n - 1Z) l
    else begin one_put q leave (n + 1Z) (i - 1Z) c r; same_found_def (n - 1Z + i) (Centre_spec.nearest_in s leave (n + 1Z) (whole_centres w r)) (Centre_spec.nearest_in s leave (n + 1Z) (whole_centres w (put_centre_in (i - 1Z) c r))) end
let (left_too @ total) (v : t) (leave : t list) (r : t option list) (c : {c : one_centre | not (can_be leave r c)}) : {u : unit | not (can_be (v :: leave) r c)} = can_be_def leave r c; can_be_def (v :: leave) r c; on_list_def c.kind (v :: leave)
(* A centre whose class is left out, or without a number on a date that has a value, has no effect, but that the places behind it are one more. *)
let (silent_centre @ total) (q : crop) (i : {i : t | 0Z <= i}) (c : {c : one_centre | not (can_be q.leave (of_dates (figures q)) c)}) : {u : unit | figures (with_centres q (put_centre_in i c q.centres)) === with_place i (figures q)} =
  let l = put_centre_in i c q.centres in centres_same q l; let w = one_unit (full_series q) in let s = whole_series q in let r = of_dates (figures q) in let a = Centre_spec.nearest_answer s q.leave q.least (whole_centres w q.centres) in let b = Centre_spec.nearest_answer s q.leave q.least (whole_centres w l) in
  Centre_spec.nearest_answer_def s q.leave q.least (whole_centres w q.centres); Centre_spec.nearest_answer_def s q.leave q.least (whole_centres w l); one_put q q.leave 1Z i c q.centres; let f = Centre_spec.nearest_in s q.leave 1Z (whole_centres w q.centres) in let g = Centre_spec.nearest_in s q.leave 1Z (whole_centres w l) in same_found_def i f g;
  kind_given_def q w a r; kind_given_def q w b r; with_place_def i (kind_given q w a r); moved_def i None;
  match f with None -> () | Some f -> moved_def i (Some f.Centre_spec.at_place); let k = f.Centre_spec.its_kind in left_too k q.leave r c; one_put q (k :: q.leave) 1Z i c q.centres; same_found_def i (Centre_spec.nearest_in s (k :: q.leave) 1Z (whole_centres w q.centres)) (Centre_spec.nearest_in s (k :: q.leave) 1Z (whole_centres w l))

(* {1 The nearest}  Asked with two centres alone, the one given and any other of the list in their order, the question has the same class. *)

let rec (beats @ total) (q : crop) (leave : t list) (n : t) (l : one_centre list) (j : {j : t | 0Z <= j}) (c : {c : one_centre | centre_at j l === Some c && can_be leave (of_dates (figures q)) c}) :
    {u : unit | let w = one_unit (full_series q) in let s = whole_series q in match Centre_spec.nearest_in s leave n (whole_centres w l) with
      | None -> false
      | Some f -> let far = Centre_spec.squares_of s (wholes w (numbers_of c.numbers)) in (if n + j < f.Centre_spec.at_place then f.Centre_spec.far < far else f.Centre_spec.far <= far) && (f.Centre_spec.at_place <> n + j || (f.Centre_spec.far = far && f.Centre_spec.its_kind = c.kind))} =
  let w = one_unit (full_series q) in let s = whole_series q in centre_at_def j l; whole_centres_def w l; Centre_spec.nearest_in_def s leave n (whole_centres w l); use_told q leave c;
  match l with [] -> () | v :: r -> use_told q leave v; found_told q leave (n + 1Z) r; if j <= 0Z then () else beats q leave (n + 1Z) r (j - 1Z) c
let (two_alone @ total) (q : crop) (i : t) (c : {c : one_centre | centre_at i q.centres === Some c && 0Z <= i && (match figures q with _ :: _ :: Some place :: _ -> place = i + 1Z | _ -> false)}) (j : {j : t | 0Z <= j && j <> i}) (x : {x : one_centre | centre_at j q.centres === Some x}) :
    {u : unit | let p = with_centres q (if i < j then [ c; x ] else [ x; c ]) in first_two (figures p) === (Some c.kind, Some 0Z) && first_two (figures q) === (Some c.kind, Some 0Z)} =
  let l = if i < j then [ c; x ] else [ x; c ] in centres_same q l; class_there q; class_told_def q (figures q); let w = one_unit (full_series q) in let s = whole_series q in let r = of_dates (figures q) in
  let a = Centre_spec.nearest_answer s q.leave q.least (whole_centres w q.centres) in let b = Centre_spec.nearest_answer s q.leave q.least (whole_centres w l) in Centre_spec.nearest_answer_def s q.leave q.least (whole_centres w q.centres); Centre_spec.nearest_answer_def s q.leave q.least (whole_centres w l);
  kind_given_def q w a r; kind_given_def q w b r; first_two_def (figures q); first_two_def (kind_given q w b r); use_told q q.leave c; use_told q q.leave x; found_told q q.leave 1Z q.centres; beats q q.leave 1Z q.centres i c; if can_be q.leave r x then beats q q.leave 1Z q.centres j x else ();
  whole_centres_def w l; whole_centres_def w [ c ]; whole_centres_def w [ x ]; whole_centres_def w []; Centre_spec.nearest_in_def s q.leave 1Z (whole_centres w l); Centre_spec.nearest_in_def s q.leave 2Z (whole_centres w [ c ]); Centre_spec.nearest_in_def s q.leave 2Z (whole_centres w [ x ]); Centre_spec.nearest_in_def s q.leave 3Z []

(* {1 The scales}  They have an effect on the numbers given and on nothing else: the class, its place, the next class, the number of dates, and which values are there. *)

let rec (bare_same @ total) (q : crop) (p : crop) (l : told list) (m : full list) : {u : unit | dates_bare (dates_given p l m) === dates_bare (dates_given q l m)} =
  dates_given_def p l m; dates_given_def q l m; dates_bare_def (dates_given p l m); dates_bare_def (dates_given q l m); match l, m with _ :: r, f :: s -> value_given_def p f.worth_is; value_given_def q f.worth_is; there_def (value_given p f.worth_is); there_def (value_given q f.worth_is); bare_same q p r s | _ -> ()
let (scales_silent @ total) (q : crop) (by : scale) (far_by : scale) : {u : unit | bare (figures (with_scales q by far_by)) === bare (figures q)} =
  let p = with_scales q by far_by in with_scales_def q by far_by; changed_def q q.shots q.seens q.centres by far_by; changed_def q p.shots p.seens p.centres p.by p.far_by; same_dates_def q p; chain_of_def q; chain_of_def p; seen_images_def q; seen_images_def p; all_dates_def q q.first; all_dates_def p q.first; dates_alike q p (seen_images q) q.first; told_same q p;
  figures_def p; figures_def q; let k = told_series q in full_same q p k; let m = fill_series q k in bare_same q p k m; let v = values_full m in let w = one_unit v in nearest_of_def p w v; nearest_of_def q w v; let a = nearest_of q w v in Centre_spec.nearest_answer_def (wholes w v) q.leave q.least (whole_centres w q.centres);
  kind_given_def p w a (dates_given p k m); kind_given_def q w a (dates_given q k m); bare_def (figures p); bare_def (figures q);
  (match a with [ _; _; _; far; _; next_far; _ ] -> far_given_def p w far; far_given_def q w far; far_given_def p w next_far; far_given_def q w next_far; there_def (far_given p w far); there_def (far_given q w far); there_def (far_given p w next_far); there_def (far_given q w next_far) | _ -> ())

(* {1 The distance}  It is a sum over all dates: with another number of the centre on one date, wherever it stands, it is that much more as the square there is. *)

let rec (one_number @ total) (i : t) (v : t option) (s : t option list) (l : t option list) : {u : unit | Centre_spec.squares_of s (number_put i v l) = Centre_spec.squares_of s l - square_at (number_at i s) (number_at i l) + square_at (number_at i s) (number_at i (number_put i v l))} =
  number_put_def i v l; let m = number_put i v l in Centre_spec.squares_of_def s l; Centre_spec.squares_of_def s m; number_at_def i s; number_at_def i l; number_at_def i m; square_at_def (number_at i s) (number_at i l); square_at_def (number_at i s) (number_at i m);
  match s, l with _ :: r, _ :: k -> if i <= 0Z then () else one_number (i - 1Z) v r k | _ -> ()

(* {1 The line}  Each date with a value of its own and one of MODIS whose quality is no worse than `fit to` is a pair, however many there are. A date with a value of MODIS alone gets
   one from the line when there are at least `pairs` of them and not all have the same value of MODIS. *)

let rec (all_pairs @ total) (fit_to : t) (l : In_fits.Series_spec.date list) : {u : unit | (Line_spec.sums_of (In_fits.Series_spec.pairs_of fit_to l)).Line_spec.n = pairs_there fit_to l} =
  pairs_there_def fit_to l; In_fits.Series_spec.pairs_of_def fit_to l; Line_spec.sums_of_def (In_fits.Series_spec.pairs_of fit_to l);
  match l with [] -> Line_spec.no_sums_def () | e :: r -> all_pairs fit_to r; In_fits.Series_spec.pair_of_def fit_to e; is_there_def e.In_fits.Series_spec.own; is_there_def e.In_fits.Series_spec.seen; match In_fits.Series_spec.pair_of fit_to e with Some p -> Line_spec.with_pair_def p (Line_spec.sums_of (In_fits.Series_spec.pairs_of fit_to r)) | None -> ()
let[@def] same_seen (s : Line_spec.sums) : bool = Line_spec.e_of s = 0Z
let (way_there @ total) (q : crop) (l : In_fits.Series_spec.date list) (e : In_fits.Series_spec.date) :
    {u : unit | let s = Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l) in (told_of q s e).way = (if is_there e.In_fits.Series_spec.own then 0Z else if not (is_there e.In_fits.Series_spec.seen) then 2Z else if pairs_there q.fit_to l < q.pairs || same_seen s then 3Z else 1Z)} =
  let s = Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l) in all_pairs q.fit_to l; told_of_def q s e; is_there_def e.In_fits.Series_spec.own; is_there_def e.In_fits.Series_spec.seen; In_fits.Series_spec.because_def q.pairs s; same_seen_def s
