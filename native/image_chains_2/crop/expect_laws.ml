(* What a reader expects of the answer, in comparisons and counts that need no word of plain_crop.ml, for lists of any length: when a class and a value are there, said by the
   answer and the question alone, and what has no effect. [r] are the figures of the dates: value, way, mark and way of the gap, for one date after the other. *)
open Bigint
open Frac_spec
open Crop_form
open Crop_spec
open Reader

(* {1 Two questions that differ in their lists of images, their centres or their scales}  When their first values are the same, so are the full series. *)

let[@def] same_dates (q : crop) (p : crop) : bool @ ghost = ghost_ (p === changed q p.shots p.seens p.centres p.by p.far_by)
let rec (dated_same @ total) (q : crop) (p : {p : crop | same_dates q p}) (u_ : t) (d : t) (l : told list) : {u : unit | dated_from p u_ d l === dated_from q u_ d l} =
  same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; dated_from_def p u_ d l; dated_from_def q u_ d l; match l with [] -> () | _ :: r -> dated_same q p u_ (d + q.step) r
let (full_same @ total) (q : crop) (p : {p : crop | same_dates q p}) (l : told list) : {u : unit | fill_series p l === fill_series q l} =
  same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; fill_series_def p l; fill_series_def q l; gaps_of_def p; gaps_of_def q; dated_same q p (unit_of (values_told l)) q.first l
let rec (given_same @ total) (q : crop) (p : {p : crop | p.by === q.by}) (l : told list) (m : full list) : {u : unit | dates_given p l m === dates_given q l m} =
  dates_given_def p l m; dates_given_def q l m; match l, m with _ :: r, f :: s -> value_given_def p f.worth_is; value_given_def q f.worth_is; given_same q p r s | _ -> ()
let rec (all_told_same @ total) (q : crop) (p : {p : crop | p.pairs = q.pairs}) (s : Line_spec.sums) (l : In_fits.Series_spec.date list) : {u : unit | all_told p s l === all_told q s l} =
  all_told_def p s l; all_told_def q s l; match l with [] -> () | e :: r -> told_of_def p s e; told_of_def q s e; all_told_same q p s r
let[@def] seen_images (q : crop) : Image_spec.seen list = Image_spec.all_seen (chain_of q) q.shots
let[@def] all_dates (q : crop) (d : t) : In_fits.Series_spec.date list = dates_from q (seen_images q) d
let (told_same @ total) (q : crop) (p : {p : crop | same_dates q p && all_dates p q.first === all_dates q q.first}) : {u : unit | told_series p === told_series q} =
  same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; told_series_def p; told_series_def q; all_dates_def p q.first; all_dates_def q q.first; seen_images_def p; seen_images_def q; let l = all_dates q q.first in all_told_same q p (Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l)) l
let (figures_same @ total) (q : crop) (p : {p : crop | same_dates q p && all_dates p q.first === all_dates q q.first && p.centres === q.centres && p.by === q.by && p.far_by === q.far_by}) : {u : unit | figures p === figures q} =
  told_same q p; same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; figures_def p; figures_def q; let l = told_series q in full_same q p l; let m = fill_series q l in given_same q p l m; let v = values_full m in let w = one_unit v in
  nearest_of_def p w v; nearest_of_def q w v; let a = nearest_of q w v in let r = dates_given q l m in kind_given_def p w a r; kind_given_def q w a r;
  (match a with [ _; _; _; far; _; next_far; _ ] -> far_given_def p w far; far_given_def q w far; far_given_def p w next_far; far_given_def q w next_far | _ -> ())

(* {1 One more image}  It is put in at any place, counted from 0. *)

let[@def] index_of (q : crop) (s : Chain_spec.shot) : frac option = (Image_spec.seen_in (chain_of q) s).Image_spec.index_is
(* The indices that date [d] has. *)
let[@def] indices_at (q : crop) (d : t) : frac list = Means_spec.all_index (Means_spec.within 0Z (In_fits.Series_spec.own_window (series_of q) d) (seen_images q))
let rec (put_told @ total) (c : Chain_spec.chain) (w : Window_spec.window) (i : t) (s : Chain_spec.shot) (l : Chain_spec.shot list) :
    {u : unit | let f = (Image_spec.seen_in c s).Image_spec.index_is in let a = Means_spec.all_index (Means_spec.within 0Z w (Image_spec.all_seen c (put_shot i s l))) in let b = Means_spec.all_index (Means_spec.within 0Z w (Image_spec.all_seen c l)) in
      if Window_spec.is_in 0Z w s.Chain_spec.time && not (f === None) then many a = 1Z + many b else a === b} =
  let m = put_shot i s l in put_shot_def i s l; Image_spec.all_seen_def c l; Image_spec.all_seen_def c m; let a = Image_spec.all_seen c m in let b = Image_spec.all_seen c l in Means_spec.within_def 0Z w a; Means_spec.within_def 0Z w b; Image_spec.seen_in_def c s;
  Means_spec.all_index_def (Means_spec.within 0Z w a); Means_spec.all_index_def (Means_spec.within 0Z w b); let f = (Image_spec.seen_in c s).Image_spec.index_is in Means_spec.with_known_def f (Means_spec.all_index (Means_spec.within 0Z w b));
  many_def (Means_spec.all_index (Means_spec.within 0Z w a));
  match l with
  | [] -> ()
  | v :: r -> if i <= 0Z then () else begin
      put_told c w (i - 1Z) s r; let g = (Image_spec.seen_in c v).Image_spec.index_is in Means_spec.with_known_def g (Means_spec.all_index (Means_spec.within 0Z w (Image_spec.all_seen c (put_shot (i - 1Z) s r)))); Means_spec.with_known_def g (Means_spec.all_index (Means_spec.within 0Z w (Image_spec.all_seen c r)));
      Image_spec.seen_in_def c v; many_def (Means_spec.all_index (Means_spec.within 0Z w b)) end
let (shot_date @ total) (q : crop) (l : Chain_spec.shot list) (d : t) : {u : unit | let p = with_shots q l in chain_of p === { (chain_of q) with Chain_spec.shots = l } && series_of p === series_of q} =
  with_shots_def q l; changed_def q l q.seens q.centres q.by q.far_by; chain_of_def q; chain_of_def (with_shots q l); series_of_def q; series_of_def (with_shots q l)
let rec (seen_alike @ total) (c : Chain_spec.chain) (m : Chain_spec.shot list) (l : Chain_spec.shot list) : {u : unit | Image_spec.all_seen { c with Chain_spec.shots = m } l === Image_spec.all_seen c l} =
  let d = { c with Chain_spec.shots = m } in Image_spec.all_seen_def d l; Image_spec.all_seen_def c l; match l with [] -> () | s :: r -> Image_spec.seen_in_def d s; Image_spec.seen_in_def c s; seen_alike c m r
let rec (silent_shot @ total) (q : crop) (i : t) (s : Chain_spec.shot) (d : {d : t | index_of q s === None || no_window q d s.Chain_spec.time}) : {u : unit | all_dates (with_shots q (put_shot i s q.shots)) d === all_dates q d} =
  let l = put_shot i s q.shots in let p = with_shots q l in shot_date q l d; seen_images_def p; seen_images_def q; seen_alike (chain_of q) l l; all_dates_def p d; all_dates_def q d; dates_from_def p (seen_images p) d; dates_from_def q (seen_images q) d; no_window_def q d s.Chain_spec.time; index_of_def q s;
  with_shots_def q l; changed_def q l q.seens q.centres q.by q.far_by;
  if q.last < d || q.step <= 0Z then () else begin let w = In_fits.Series_spec.own_window (series_of q) d in In_fits.Series_spec.own_window_def (series_of q) d; series_of_def q; stop_of_def q d; Window_spec.is_in_def 0Z w s.Chain_spec.time; put_told (chain_of q) w i s q.shots; date_at_def p (seen_images p) d; date_at_def q (seen_images q) d;
    silent_shot q i s (d + q.step); all_dates_def p (d + q.step); all_dates_def q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
(* An image without an index, or one in the window of no date, has no effect on any figure. *)
let (silent_image @ total) (q : crop) (i : t) (s : {s : Chain_spec.shot | index_of q s === None || no_window q q.first s.Chain_spec.time}) : {u : unit | figures (with_shots q (put_shot i s q.shots)) === figures q} =
  let l = put_shot i s q.shots in silent_shot q i s q.first; with_shots_def q l; let p = with_shots q l in changed_def q l q.seens q.centres q.by q.far_by; same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; figures_same q p
(* One with an index is one value more for each date in whose window it is, and none for the others. *)
let (image_counts @ total) (q : crop) (i : t) (s : {s : Chain_spec.shot | not (index_of q s === None)}) (d : t) :
    {u : unit | many (indices_at (with_shots q (put_shot i s q.shots)) d) = many (indices_at q d) + (if 86_400_000Z * d <= s.Chain_spec.time && s.Chain_spec.time < 86_400_000Z * stop_of q d then 1Z else 0Z)} =
  let l = put_shot i s q.shots in let p = with_shots q l in shot_date q l d; seen_images_def p; seen_images_def q; seen_alike (chain_of q) l l; index_of_def q s; indices_at_def p d; indices_at_def q d; with_shots_def q l; changed_def q l q.seens q.centres q.by q.far_by;
  let w = In_fits.Series_spec.own_window (series_of q) d in In_fits.Series_spec.own_window_def (series_of q) d; series_of_def q; stop_of_def q d; Window_spec.is_in_def 0Z w s.Chain_spec.time; put_told (chain_of q) w i s q.shots

(* {1 One more image of MODIS} *)

let rec (seen_told @ total) (w : Window_spec.window) (i : t) (s : {s : In_fits.Asked_spec.seen | not (Window_spec.is_in 0Z w s.In_fits.Asked_spec.taken) || (s.In_fits.Asked_spec.green === None && s.In_fits.Asked_spec.quality === None)}) (l : In_fits.Asked_spec.seen list) :
    {u : unit | let m = put_seen i s l in In_fits.Series_spec.greens_in w m === In_fits.Series_spec.greens_in w l && In_fits.Series_spec.qualities_in w m === In_fits.Series_spec.qualities_in w l} =
  let m = put_seen i s l in put_seen_def i s l; In_fits.Series_spec.greens_in_def w m; In_fits.Series_spec.greens_in_def w l; In_fits.Series_spec.qualities_in_def w m; In_fits.Series_spec.qualities_in_def w l; match l with [] -> () | _ :: r -> if i <= 0Z then () else seen_told w (i - 1Z) s r
let (seens_date @ total) (q : crop) (l : In_fits.Asked_spec.seen list) (d : {d : t | let w = In_fits.Series_spec.seen_window (series_of q) d in
      In_fits.Series_spec.middle_or_none (In_fits.Series_spec.greens_in w l) === In_fits.Series_spec.middle_or_none (In_fits.Series_spec.greens_in w q.seens) && In_fits.Series_spec.quality_of q.worst (In_fits.Series_spec.qualities_in w l) === In_fits.Series_spec.quality_of q.worst (In_fits.Series_spec.qualities_in w q.seens)}) :
    {u : unit | let p = with_seens q l in seen_images p === seen_images q && date_at p (seen_images p) d === date_at q (seen_images q) d} =
  let p = with_seens q l in with_seens_def q l; changed_def q q.shots l q.centres q.by q.far_by; chain_of_def q; chain_of_def p; seen_images_def q; seen_images_def p; date_at_def p (seen_images p) d; date_at_def q (seen_images q) d; let s = series_of q in let k = series_of p in series_of_def q; series_of_def p;
  In_fits.Series_spec.date_of_def s d; In_fits.Series_spec.date_of_def k d; In_fits.Series_spec.own_window_def s d; In_fits.Series_spec.own_window_def k d; In_fits.Series_spec.seen_window_def s d; In_fits.Series_spec.seen_window_def k d
let rec (silent_seen @ total) (q : crop) (i : t) (s : In_fits.Asked_spec.seen) (d : {d : t | (s.In_fits.Asked_spec.green === None && s.In_fits.Asked_spec.quality === None) || beside_none q d s.In_fits.Asked_spec.taken}) : {u : unit | all_dates (with_seens q (put_seen i s q.seens)) d === all_dates q d} =
  let l = put_seen i s q.seens in let p = with_seens q l in with_seens_def q l; changed_def q q.shots l q.centres q.by q.far_by; chain_of_def q; chain_of_def p; seen_images_def q; seen_images_def p; all_dates_def p d; all_dates_def q d; dates_from_def p (seen_images p) d; dates_from_def q (seen_images q) d;
  beside_none_def q d s.In_fits.Asked_spec.taken;
  if q.last < d || q.step <= 0Z then () else begin let w = In_fits.Series_spec.seen_window (series_of q) d in In_fits.Series_spec.seen_window_def (series_of q) d; series_of_def q; Window_spec.is_in_def 0Z w s.In_fits.Asked_spec.taken; seen_told w i s q.seens; seens_date q l d; silent_seen q i s (d + q.step); all_dates_def p (d + q.step); all_dates_def q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (seens_same @ total) (q : crop) (l : {l : In_fits.Asked_spec.seen list | all_dates (with_seens q l) q.first === all_dates q q.first}) : {u : unit | figures (with_seens q l) === figures q} =
  with_seens_def q l; let p = with_seens q l in changed_def q q.shots l q.centres q.by q.far_by; same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; figures_same q p
(* One without a value and a quality, or one that is beside no date, has no effect on any figure. *)
let (silent_modis @ total) (q : crop) (i : t) (s : {s : In_fits.Asked_spec.seen | (s.In_fits.Asked_spec.green === None && s.In_fits.Asked_spec.quality === None) || beside_none q q.first s.In_fits.Asked_spec.taken}) : {u : unit | figures (with_seens q (put_seen i s q.seens)) === figures q} =
  silent_seen q i s q.first; seens_same q (put_seen i s q.seens)
(* One is one value more for each date that it is beside when it has a value, and one quality more when it has a quality. *)
let rec (seen_more @ total) (w : Window_spec.window) (i : t) (s : In_fits.Asked_spec.seen) (l : In_fits.Asked_spec.seen list) :
    {u : unit | let m = put_seen i s l in let one = Window_spec.is_in 0Z w s.In_fits.Asked_spec.taken in many (In_fits.Series_spec.greens_in w m) = many (In_fits.Series_spec.greens_in w l) + (if one && not (s.In_fits.Asked_spec.green === None) then 1Z else 0Z)
      && many (In_fits.Series_spec.qualities_in w m) = many (In_fits.Series_spec.qualities_in w l) + (if one && not (s.In_fits.Asked_spec.quality === None) then 1Z else 0Z)} =
  let m = put_seen i s l in put_seen_def i s l; In_fits.Series_spec.greens_in_def w m; In_fits.Series_spec.greens_in_def w l; In_fits.Series_spec.qualities_in_def w m; In_fits.Series_spec.qualities_in_def w l;
  many_def (In_fits.Series_spec.greens_in w m); many_def (In_fits.Series_spec.greens_in w l); many_def (In_fits.Series_spec.qualities_in w m); many_def (In_fits.Series_spec.qualities_in w l); match l with [] -> () | _ :: r -> if i <= 0Z then () else seen_more w (i - 1Z) s r
let (modis_counts @ total) (q : crop) (i : t) (s : In_fits.Asked_spec.seen) (d : t) :
    {u : unit | let w = In_fits.Series_spec.seen_window (series_of q) d in let m = put_seen i s q.seens in let one = 86_400_000Z * (d - q.ahead) <= s.In_fits.Asked_spec.taken && s.In_fits.Asked_spec.taken < 86_400_000Z * (d + q.behind) in
      many (In_fits.Series_spec.greens_in w m) = many (In_fits.Series_spec.greens_in w q.seens) + (if one && not (s.In_fits.Asked_spec.green === None) then 1Z else 0Z)
      && many (In_fits.Series_spec.qualities_in w m) = many (In_fits.Series_spec.qualities_in w q.seens) + (if one && not (s.In_fits.Asked_spec.quality === None) then 1Z else 0Z)} =
  let w = In_fits.Series_spec.seen_window (series_of q) d in In_fits.Series_spec.seen_window_def (series_of q) d; series_of_def q; Window_spec.is_in_def 0Z w s.In_fits.Asked_spec.taken; seen_more w i s q.seens

(* {1 The order of the images}  Two neighbours change places, the one number [i] and the next. Every order comes from any other one by such steps. *)

let[@def] same_order (l : frac list) (m : frac list) : bool @ ghost = ghost_ (Order_laws.all_up l && Order_laws.all_up m && in_order l === in_order m)
let (alike_there @ total) (worst : bool) (l : frac list) (m : {m : frac list | same_order l m}) : {u : unit | In_fits.Series_spec.middle_or_none l === In_fits.Series_spec.middle_or_none m && many l = many m && In_fits.Series_spec.quality_of worst l === In_fits.Series_spec.quality_of worst m} =
  same_order_def l m; Order_laws.order_told l; Order_laws.order_told m; middle_def l; middle_def m; In_fits.Series_spec.middle_or_none_def l; In_fits.Series_spec.middle_or_none_def m; In_fits.Series_spec.quality_of_def worst l; In_fits.Series_spec.quality_of_def worst m; many_def l; many_def m; Order_laws.many_up l; Order_laws.many_up m
let[@def] known_there (v : frac option) : bool = match v with None -> true | Some v -> Order_laws.is_up v
let (one_front @ total) (v : {v : frac option | known_there v}) (l : frac list) (m : {m : frac list | same_order l m}) : {u : unit | same_order (Means_spec.with_known v l) (Means_spec.with_known v m)} =
  known_there_def v; let a = Means_spec.with_known v l in let b = Means_spec.with_known v m in Means_spec.with_known_def v l; Means_spec.with_known_def v m; same_order_def l m; same_order_def a b; Order_laws.all_up_def a; Order_laws.all_up_def b; in_order_def a; in_order_def b
let (two_front @ total) (v : {v : frac option | known_there v}) (w : {w : frac option | known_there w}) (l : {l : frac list | Order_laws.all_up l}) :
    {u : unit | same_order (Means_spec.with_known v (Means_spec.with_known w l)) (Means_spec.with_known w (Means_spec.with_known v l))} =
  known_there_def v; known_there_def w; let x = Means_spec.with_known w l in let y = Means_spec.with_known v l in let a = Means_spec.with_known v x in let b = Means_spec.with_known w y in Means_spec.with_known_def v l; Means_spec.with_known_def w l; Means_spec.with_known_def v x; Means_spec.with_known_def w y;
  same_order_def a b; Order_laws.all_up_def a; Order_laws.all_up_def b; Order_laws.all_up_def x; Order_laws.all_up_def y; in_order_def a; in_order_def b; in_order_def x; in_order_def y; Order_laws.order_told l; match v, w with Some v, Some w -> Order_laws.put_swap v w (in_order l) | _ -> ()
let (itself @ total) (l : {l : frac list | Order_laws.all_up l}) : {u : unit | same_order l l} = same_order_def l l

let[@def] in_window (c : Chain_spec.chain) (w : Window_spec.window) (s : Chain_spec.shot) : frac option = if Window_spec.is_in 0Z w s.Chain_spec.time then (Image_spec.seen_in c s).Image_spec.index_is else None
let[@def] here (c : Chain_spec.chain) (w : Window_spec.window) (l : Chain_spec.shot list) : frac list = Means_spec.all_index (Means_spec.within 0Z w (Image_spec.all_seen c l))
let (here_first @ total) (c : {c : Chain_spec.chain | not (Plain_image.odd_sensor c.Chain_spec.sensors)}) (w : Window_spec.window) (s : Chain_spec.shot) (r : Chain_spec.shot list) :
    {u : unit | here c w (s :: r) === Means_spec.with_known (in_window c w s) (here c w r) && known_there (in_window c w s)} =
  here_def c w (s :: r); here_def c w r; in_window_def c w s; Image_laws.seen_is c s; let v = in_window c w s in known_there_def v; Image_laws.known_up_def (Image_spec.seen_in c s).Image_spec.index_is; Image_spec.all_seen_def c (s :: r); let a = Image_spec.all_seen c r in Means_spec.within_def 0Z w (Image_spec.all_seen c (s :: r));
  Means_spec.all_index_def (Means_spec.within 0Z w (Image_spec.all_seen c (s :: r))); Means_spec.with_known_def v (Means_spec.all_index (Means_spec.within 0Z w a)); Image_spec.seen_in_def c s
let rec (here_up @ total) (c : {c : Chain_spec.chain | not (Plain_image.odd_sensor c.Chain_spec.sensors)}) (w : Window_spec.window) (l : Chain_spec.shot list) : {u : unit | Order_laws.all_up (here c w l)} =
  match l with
  | [] -> here_def c w []; Image_spec.all_seen_def c []; Means_spec.within_def 0Z w []; Means_spec.all_index_def []; Order_laws.all_up_def []
  | s :: r -> here_up c w r; here_first c w s r; let v = in_window c w s in known_there_def v; Means_spec.with_known_def v (here c w r); Order_laws.all_up_def (Means_spec.with_known v (here c w r))
let rec (here_turned @ total) (c : {c : Chain_spec.chain | not (Plain_image.odd_sensor c.Chain_spec.sensors)}) (w : Window_spec.window) (i : t) (l : Chain_spec.shot list) : {u : unit | same_order (here c w (turned_shots i l)) (here c w l)} =
  turned_shots_def i l; here_up c w l;
  match l with
  | [] -> itself (here c w l)
  | v :: r ->
    if 0Z < i then begin here_turned c w (i - 1Z) r; here_first c w v r; here_first c w v (turned_shots (i - 1Z) r); one_front (in_window c w v) (here c w (turned_shots (i - 1Z) r)) (here c w r) end
    else match r with [] -> itself (here c w l) | u_ :: s -> here_first c w v r; here_first c w u_ s; here_first c w v s; here_first c w u_ (v :: s); here_up c w s; two_front (in_window c w u_) (in_window c w v) (here c w s)
let rec (turned_dates @ total) (q : {q : crop | not (Plain_image.odd_sensor q.sensors)}) (i : t) (d : t) : {u : unit | all_dates (with_shots q (turned_shots i q.shots)) d === all_dates q d} =
  let l = turned_shots i q.shots in let p = with_shots q l in shot_date q l d; seen_images_def p; seen_images_def q; seen_alike (chain_of q) l l; all_dates_def p d; all_dates_def q d; dates_from_def p (seen_images p) d; dates_from_def q (seen_images q) d; with_shots_def q l; changed_def q l q.seens q.centres q.by q.far_by;
  if q.last < d || q.step <= 0Z then () else begin let c = chain_of q in chain_of_def q; let w = In_fits.Series_spec.own_window (series_of q) d in here_turned c w i q.shots; here_def c w l; here_def c w q.shots; alike_there false (here c w l) (here c w q.shots); date_at_def p (seen_images p) d; date_at_def q (seen_images q) d;
    turned_dates q i (d + q.step); all_dates_def p (d + q.step); all_dates_def q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (images_turned @ total) (q : {q : crop | not (Plain_image.odd_sensor q.sensors)}) (i : t) : {u : unit | figures (with_shots q (turned_shots i q.shots)) === figures q} =
  let l = turned_shots i q.shots in turned_dates q i q.first; with_shots_def q l; let p = with_shots q l in changed_def q l q.seens q.centres q.by q.far_by; same_dates_def q p; changed_def q p.shots p.seens p.centres p.by p.far_by; figures_same q p

(* The values beside a date, or with [grade] the qualities. *)
let[@def] beside (grade : bool) (w : Window_spec.window) (l : In_fits.Asked_spec.seen list) : frac list = if grade then In_fits.Series_spec.qualities_in w l else In_fits.Series_spec.greens_in w l
let[@def] one_beside (grade : bool) (w : Window_spec.window) (s : In_fits.Asked_spec.seen) : frac option =
  if Window_spec.is_in 0Z w s.In_fits.Asked_spec.taken then (match (if grade then s.In_fits.Asked_spec.quality else s.In_fits.Asked_spec.green) with Some v -> Some (whole v) | None -> None) else None
let (beside_first @ total) (grade : bool) (w : Window_spec.window) (s : In_fits.Asked_spec.seen) (r : In_fits.Asked_spec.seen list) : {u : unit | beside grade w (s :: r) === Means_spec.with_known (one_beside grade w s) (beside grade w r) && known_there (one_beside grade w s)} =
  beside_def grade w (s :: r); beside_def grade w r; one_beside_def grade w s; let v = one_beside grade w s in known_there_def v; Means_spec.with_known_def v (beside grade w r); In_fits.Series_spec.qualities_in_def w (s :: r); In_fits.Series_spec.greens_in_def w (s :: r);
  match (if grade then s.In_fits.Asked_spec.quality else s.In_fits.Asked_spec.green) with Some x -> whole_def x; Order_laws.is_up_def (whole x) | None -> ()
let rec (beside_up @ total) (grade : bool) (w : Window_spec.window) (l : In_fits.Asked_spec.seen list) : {u : unit | Order_laws.all_up (beside grade w l)} =
  match l with
  | [] -> beside_def grade w []; In_fits.Series_spec.qualities_in_def w []; In_fits.Series_spec.greens_in_def w []; Order_laws.all_up_def []
  | s :: r -> beside_up grade w r; beside_first grade w s r; let v = one_beside grade w s in known_there_def v; Means_spec.with_known_def v (beside grade w r); Order_laws.all_up_def (Means_spec.with_known v (beside grade w r))
let rec (beside_turned @ total) (grade : bool) (w : Window_spec.window) (i : t) (l : In_fits.Asked_spec.seen list) : {u : unit | same_order (beside grade w (turned_seens i l)) (beside grade w l)} =
  turned_seens_def i l; beside_up grade w l;
  match l with
  | [] -> itself (beside grade w l)
  | v :: r ->
    if 0Z < i then begin beside_turned grade w (i - 1Z) r; beside_first grade w v r; beside_first grade w v (turned_seens (i - 1Z) r); one_front (one_beside grade w v) (beside grade w (turned_seens (i - 1Z) r)) (beside grade w r) end
    else match r with [] -> itself (beside grade w l) | u_ :: s -> beside_first grade w v r; beside_first grade w u_ s; beside_first grade w v s; beside_first grade w u_ (v :: s); beside_up grade w s; two_front (one_beside grade w u_) (one_beside grade w v) (beside grade w s)
let rec (turned_beside @ total) (q : crop) (i : t) (d : t) : {u : unit | all_dates (with_seens q (turned_seens i q.seens)) d === all_dates q d} =
  let l = turned_seens i q.seens in let p = with_seens q l in with_seens_def q l; changed_def q q.shots l q.centres q.by q.far_by; chain_of_def q; chain_of_def p; seen_images_def q; seen_images_def p; all_dates_def p d; all_dates_def q d; dates_from_def p (seen_images p) d; dates_from_def q (seen_images q) d;
  if q.last < d || q.step <= 0Z then () else begin let w = In_fits.Series_spec.seen_window (series_of q) d in let m = q.seens in beside_turned false w i m; beside_turned true w i m; beside_def false w l; beside_def false w m; beside_def true w l; beside_def true w m;
    alike_there q.worst (beside false w l) (beside false w m); alike_there q.worst (beside true w l) (beside true w m); seens_date q l d; turned_beside q i (d + q.step); all_dates_def p (d + q.step); all_dates_def q (d + q.step) end
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (modis_turned @ total) (q : crop) (i : t) : {u : unit | figures (with_seens q (turned_seens i q.seens)) === figures q} = turned_beside q i q.first; seens_same q (turned_seens i q.seens)
