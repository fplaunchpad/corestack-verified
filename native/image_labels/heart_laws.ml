(* What a reader of the labels expects of the rule, proved of the definition. README.md lists the laws with their limits. *)
open Bigint
open Word_spec
open Window_spec
open Row_spec
open Vote_spec
open Step_spec
open Centre_spec
open Image_spec

(* {1 Votes}  Only their numbers matter: how many say yes, how many say no and how many are missing. *)

let (only_numbers @ total) (gap : t) (needs : t list) (a : t option list) (b : {b : t option list | yes_of a = yes_of b && no_of a = no_of b && missing_of a = missing_of b}) : {u : unit | counted gap needs a === counted gap needs b} =
  counted_def gap needs a; counted_def gap needs b
(* Two neighbours change places at place [i], and then at each place of a list. *)
let[@def] rec swap (l : t option list) (i : t) : t option list = match l with x :: later -> (match later with y :: rest -> if i <= 0Z then y :: x :: rest else x :: swap later (i - 1Z) | [] -> l) | [] -> l
let[@def] rec swaps (l : t option list) (places : t list) : t option list = match places with [] -> l | i :: more -> swaps (swap l i) more
let (first_vote @ total) (v : t option) (l : t option list) : {u : unit | yes_of (v :: l) = yes_of [ v ] + yes_of l && no_of (v :: l) = no_of [ v ] + no_of l && missing_of (v :: l) = missing_of [ v ] + missing_of l} =
  yes_of_def (v :: l); no_of_def (v :: l); missing_of_def (v :: l); yes_of_def [ v ]; no_of_def [ v ]; missing_of_def [ v ]; yes_of_def []; no_of_def []; missing_of_def []
let rec (swap_numbers @ total) (l : t option list) (i : t) : {u : unit | let r = swap l i in yes_of r = yes_of l && no_of r = no_of l && missing_of r = missing_of l} =
  swap_def l i;
  match l with
  | x :: later -> (match later with y :: rest -> first_vote x later; first_vote y rest; first_vote y (x :: rest); first_vote x rest; if i <= 0Z then () else begin swap_numbers later (i - 1Z); first_vote x (swap later (i - 1Z)) end | [] -> ())
  | [] -> ()
let rec (order_votes @ total) (gap : t) (needs : t list) (l : t option list) (places : t list) : {u : unit | counted gap needs (swaps l places) === counted gap needs l} =
  swaps_def l places; match places with [] -> () | i :: more -> order_votes gap needs (swap l i) more; swap_numbers l i; only_numbers gap needs (swap l i) l

(* {1 More yes}  The vote at place [i] becomes yes. *)

let[@def] rec with_yes (l : t option list) (i : t) : t option list = match l with [] -> [] | v :: rest -> if i <= 0Z then Some 1Z :: rest else v :: with_yes rest (i - 1Z)
let[@def] rec vote_at (l : t option list) (i : t) : t option = match l with [] -> Some 1Z | v :: rest -> if i <= 0Z then v else vote_at rest (i - 1Z)
let rec (yes_numbers @ total) (l : t option list) (i : t) :
    {u : unit | let r = with_yes l i in
      match vote_at l i with
      | None -> yes_of r = yes_of l + 1Z && no_of r = no_of l && missing_of r = missing_of l - 1Z
      | Some v -> if v = 1Z then yes_of r = yes_of l && no_of r = no_of l && missing_of r = missing_of l else yes_of r = yes_of l + 1Z && no_of r = no_of l - 1Z && missing_of r = missing_of l} =
  with_yes_def l i; vote_at_def l i;
  match l with
  | [] -> ()
  | v :: rest -> first_vote v rest; first_vote (Some 1Z) rest; yes_of_def [ v ]; no_of_def [ v ]; missing_of_def [ v ]; yes_of_def [ Some 1Z ]; no_of_def [ Some 1Z ]; missing_of_def [ Some 1Z ]; yes_of_def []; no_of_def []; missing_of_def [];
    if i <= 0Z then () else begin yes_numbers rest (i - 1Z); first_vote v (with_yes rest (i - 1Z)) end
let rec (numbers_up @ total) (l : t option list) : {u : unit | 0Z <= yes_of l && 0Z <= no_of l && 0Z <= missing_of l} = yes_of_def l; no_of_def l; missing_of_def l; match l with [] -> () | _ :: r -> numbers_up r
(* Each need is at most one more than the one in front of it. *)
let[@def] rec rises_slowly (needs : t list) : bool = match needs with a :: later -> (match later with b :: _ -> b <= a + 1Z && rises_slowly later | [] -> true) | [] -> true
let[@def] rec none_below (low : t) (l : t list) : bool = match l with [] -> true | v :: rest -> low <= v && none_below low rest
let rec (next_need @ total) (needs : {l : t list | rises_slowly l && none_below 0Z l}) (k : {k : t | 1Z <= k}) : {u : unit | Figure_spec.number_in needs (k + 1Z) <= Figure_spec.number_in needs k + 1Z && 0Z <= Figure_spec.number_in needs k} =
  rises_slowly_def needs; none_below_def 0Z needs; Figure_spec.number_in_def needs k; Figure_spec.number_in_def needs (k + 1Z);
  match needs with [] -> () | _ :: later -> none_below_def 0Z later; Figure_spec.number_in_def later 1Z; Figure_spec.number_in_def later k; Figure_spec.number_in_def later (k - 1Z); (match later with [] -> () | _ :: _ -> if k = 1Z then () else next_need later (k - 1Z))
(* A label that is there stays when a no becomes a yes, and also when a missing vote does, but with skip only when the needs rise slowly. *)
let (more_yes_keeps @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (needs : {l : t list | none_below 0Z l}) (l : {l : t option list | (counted gap needs l).vote === Some 1Z}) (i : {i : t | gap <> 1Z || rises_slowly needs || (match vote_at l i with None -> false | Some _ -> true)}) :
    {u : unit | (counted gap needs (with_yes l i)).vote === Some 1Z} =
  let r = with_yes l i in counted_def gap needs l; counted_def gap needs r; decide_def gap needs (yes_of l) (no_of l) (missing_of l); decide_def gap needs (yes_of r) (no_of r) (missing_of r); yes_numbers l i; numbers_up l; numbers_up r;
  if gap = 1Z && rises_slowly needs then (if 1Z <= yes_of l + no_of l then next_need needs (yes_of l + no_of l) else ()) else ()
(* Without this a missing vote that becomes a yes takes the label away: with the needs 1 and 3 one yes of one vote is enough, and two of two are not. *)
let (more_yes_can_lose @ total) () : {u : unit | (counted 1Z [ 1Z; 3Z ] [ Some 1Z; None ]).vote === Some 1Z && (counted 1Z [ 1Z; 3Z ] [ Some 1Z; Some 1Z ]).vote === Some 0Z} =
  let one = Some 1Z in counted_def 1Z [ 1Z; 3Z ] [ one; None ]; counted_def 1Z [ 1Z; 3Z ] [ one; one ]; first_vote one [ None ]; first_vote one [ one ]; yes_of_def [ one ]; no_of_def [ one ]; missing_of_def [ one ]; yes_of_def [ None ]; no_of_def [ None ]; missing_of_def [ None ];
  yes_of_def []; no_of_def []; missing_of_def []; decide_def 1Z [ 1Z; 3Z ] 1Z 0Z 1Z; decide_def 1Z [ 1Z; 3Z ] 2Z 0Z 0Z; Figure_spec.number_in_def [ 1Z; 3Z ] 1Z; Figure_spec.number_in_def [ 1Z; 3Z ] 2Z; Figure_spec.number_in_def [ 3Z ] 1Z
(* A yes has as many yes votes as it needs, whatever is done with missing ones. *)
let (yes_is_enough @ total) (gap : t) (needs : t list) (l : {l : t option list | (counted gap needs l).vote === Some 1Z}) : {u : unit | match (counted gap needs l).need with None -> false | Some k -> k <= yes_of l} =
  counted_def gap needs l; decide_def gap needs (yes_of l) (no_of l) (missing_of l)

(* {1 Sure}  Each missing vote becomes [v]. *)

let[@def] rec filled (v : t) (l : t option list) : t option list = match l with [] -> [] | x :: rest -> (match x with None -> Some v | Some _ -> x) :: filled v rest
let rec (filled_numbers @ total) (l : t option list) :
    {u : unit | yes_of (filled 1Z l) = yes_of l + missing_of l && no_of (filled 1Z l) = no_of l && missing_of (filled 1Z l) = 0Z && yes_of (filled 0Z l) = yes_of l && no_of (filled 0Z l) = no_of l + missing_of l && missing_of (filled 0Z l) = 0Z} =
  let a = filled 1Z l in let b = filled 0Z l in filled_def 1Z l; filled_def 0Z l; yes_of_def l; no_of_def l; missing_of_def l; yes_of_def a; no_of_def a; missing_of_def a; yes_of_def b; no_of_def b; missing_of_def b; match l with [] -> () | _ :: r -> filled_numbers r
(* With sure there is an answer exactly when it is the same for all missing votes as yes and all as no, and then it is this one. *)
let (sure_is_sure @ total) (needs : t list) (l : {l : t option list | match l with [] -> false | _ :: _ -> true}) :
    {u : unit | let most = (counted 0Z needs (filled 1Z l)).vote in let least = (counted 0Z needs (filled 0Z l)).vote in (counted 2Z needs l).vote === (if most === least then most else None)} =
  let a = filled 1Z l in let b = filled 0Z l in filled_numbers l; numbers_up l; (match l with [] -> () | v :: r -> first_vote v r; numbers_up r; yes_of_def [ v ]; no_of_def [ v ]; missing_of_def [ v ]; yes_of_def []; no_of_def []; missing_of_def []);
  counted_def 2Z needs l; counted_def 0Z needs a; counted_def 0Z needs b; decide_def 2Z needs (yes_of l) (no_of l) (missing_of l); decide_def 0Z needs (yes_of a) (no_of a) (missing_of a); decide_def 0Z needs (yes_of b) (no_of b) (missing_of b)

(* {1 Steps} *)

let[@def] rec joined (a : t option list) (b : t option list) : t option list = match a with [] -> b | v :: rest -> v :: joined rest b
let[@def] rec steps_joined (a : step list) (b : step list) : step list = match a with [] -> b | s :: rest -> s :: steps_joined rest b
let[@def] rec how_many (l : step list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
(* The steps [b] behind the steps [a] find the label that those have left, and change nothing that was told of them. *)
let rec (one_after_the_other @ total) (figures : t option list) (label : t option) (last : t) (i : t) (a : step list) (b : step list) :
    {u : unit | let c = course_of figures label last i a in let d = course_of figures c.label c.last (i + how_many a) b in
      course_of figures label last i (steps_joined a b) === { label = d.label; last = d.last; states = joined c.states d.states }} =
  let c = course_of figures label last i a in course_of_def figures label last i a; course_of_def figures label last i (steps_joined a b); steps_joined_def a b; how_many_def a; joined_def c.states (course_of figures c.label c.last (i + how_many a) b).states;
  match a with [] -> () | s :: rest -> let v = figure_at figures s.figure in let state = state_of label v s in
    one_after_the_other figures (label_after label state s) (if state = 2Z || state = 4Z then i else last) (i + 1Z) rest b;
    joined_def (match c.states with [] -> [] | _ :: later -> later) (course_of figures c.label c.last (i + how_many a) b).states
(* Each step is done once: it has one state and one distance. *)
let rec (once_each @ total) (figures : t option list) (label : t option) (last : t) (i : t) (l : step list) : {u : unit | Figure_spec.all_of (course_of figures label last i l).states = 2Z * how_many l} =
  let c = course_of figures label last i l in course_of_def figures label last i l; how_many_def l; Figure_spec.all_of_def c.states;
  match l with
  | [] -> ()
  | s :: rest ->
    let v = figure_at figures s.figure in let state = state_of label v s in let next = label_after label state s in let last_ = if state = 2Z || state = 4Z then i else last in once_each figures next last_ (i + 1Z) rest;
    Figure_spec.all_of_def (distance_of v state s :: (course_of figures next last_ (i + 1Z) rest).states)
(* A step whose figure is missing never acts and has no distance: it leaves the label, or takes it away when it is to drop it. *)
let (missing_never_acts @ total) (label : t option) (s : step) :
    {u : unit | let state = state_of label None s in state <> 1Z && state <> 2Z && distance_of None state s === None && (label_after label state s === label || (s.drop && label_after label state s === None))} =
  let state = state_of label None s in state_of_def label None s; distance_of_def None state s; label_after_def label state s
(* A step that is not for the label changes nothing. *)
let (not_asked_stays @ total) (label : t) (v : t option) (s : {s : step | not (Class_spec.is_among label s.among)}) : {u : unit | state_of (Some label) v s = 0Z && label_after (Some label) 0Z s === Some label} = state_of_def (Some label) v s; label_after_def (Some label) 0Z s

(* {1 The nearest centre} *)

let[@def] rec centre_number (l : centre list) (k : t) : centre option = match l with [] -> None | c :: rest -> if k <= 1Z then Some c else centre_number rest (k - 1Z)
let rec (nearest_place @ total) (series : t option list) (leave : t list) (place : t) (l : centre list) :
    {u : unit | match nearest_in series leave place l with
      | None -> true
      | Some f -> place <= f.at_place && (match centre_number l (f.at_place - place + 1Z) with Some c -> in_use series leave c && c.kind = f.its_kind && squares_of series c.at_dates = f.far | None -> false)} =
  nearest_in_def series leave place l; (match nearest_in series leave place l with Some f -> centre_number_def l (f.at_place - place + 1Z) | None -> ()); match l with [] -> () | _ :: rest -> nearest_place series leave (place + 1Z) rest
(* The centre that is found is number [at_place] of the list, and is in use. No centre in use is nearer, and one that is as near stands behind it. [place] is the number of the first of [l]. *)
let rec (none_is_nearer @ total) (series : t option list) (leave : t list) (place : t) (l : centre list) (k : {k : t | 1Z <= k}) :
    {u : unit | match nearest_in series leave place l, centre_number l k with
      | None, Some c -> not (in_use series leave c)
      | Some f, Some c -> not (in_use series leave c) || f.far < squares_of series c.at_dates || (f.far = squares_of series c.at_dates && f.at_place <= place + k - 1Z)
      | _, None -> true} =
  nearest_in_def series leave place l; centre_number_def l k;
  match l with [] -> () | _ :: rest -> nearest_place series leave (place + 1Z) rest; if k = 1Z then () else none_is_nearer series leave (place + 1Z) rest (k - 1Z)
(* The numbers of a centre on dates on which the series has none are never looked at: they can be taken away. *)
let[@def] rec only_known (series : t option list) (values : t option list) : t option list =
  match series, values with x :: later, v :: rest -> (match x with None -> None | Some _ -> v) :: only_known later rest | _ -> values
let[@def] rec all_only_known (series : t option list) (l : centre list) : centre list = match l with [] -> [] | c :: rest -> { kind = c.kind; at_dates = only_known series c.at_dates } :: all_only_known series rest
let rec (known_dates_only @ total) (series : t option list) (values : t option list) : {u : unit | let v = only_known series values in covers series v === covers series values && squares_of series v = squares_of series values} =
  let v = only_known series values in only_known_def series values; covers_def series v; covers_def series values; squares_of_def series v; squares_of_def series values; match series, values with _ :: later, _ :: rest -> known_dates_only later rest | _ -> ()
let rec (other_dates_never_count @ total) (series : t option list) (leave : t list) (place : t) (l : centre list) : {u : unit | nearest_in series leave place (all_only_known series l) === nearest_in series leave place l} =
  let m = all_only_known series l in all_only_known_def series l; nearest_in_def series leave place l; nearest_in_def series leave place m;
  match l with
  | [] -> ()
  | c :: rest -> let d = { kind = c.kind; at_dates = only_known series c.at_dates } in in_use_def series leave c; in_use_def series leave d; known_dates_only series c.at_dates; other_dates_never_count series leave (place + 1Z) rest
(* The distance is at most 4 10^12 for each date in use. *)
let (product_up @ total) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z <= q}) : {u : unit | 0Z <= p * q} = ()
let (two_squares @ total) (c : t) (d : t) : {u : unit | (c - d) * (c + d) = c * c - d * d} = ()
let (other_sign @ total) (d : t) : {u : unit | (0Z - d) * (0Z - d) = d * d} = ()
let (square_up @ total) (d : t) : {u : unit | 0Z <= d * d} = if 0Z <= d then product_up d d else begin product_up (0Z - d) (0Z - d); other_sign d end
let (square_below @ total) (c : t) (d : {d : t | 0Z <= c - d && 0Z <= c + d}) : {u : unit | d * d <= c * c} = product_up (c - d) (c + d); two_squares c d
let (small_square @ total) (d : {d : t | -2_000_000Z <= d && d <= 2_000_000Z}) : {u : unit | 0Z <= d * d && d * d <= 4_000_000_000_000Z} = square_below 2_000_000Z d; square_up d
let rec (distance_between @ total) (series : {l : t option list | all_near l}) (values : {l : t option list | all_near l}) : {u : unit | 0Z <= squares_of series values && squares_of series values <= 4_000_000_000_000Z * Figure_spec.long_ (Figure_spec.known_values series)} =
  squares_of_def series values; let k = Figure_spec.known_values series in Figure_spec.known_values_def series; Figure_spec.long__def k; all_near_def series; all_near_def values; all_between_def (-1_000_000Z) 1_000_000Z series; all_between_def (-1_000_000Z) 1_000_000Z values;
  let rec (long_up @ total) (l : t list) : {u : unit | 0Z <= Figure_spec.long_ l} = Figure_spec.long__def l; match l with [] -> () | _ :: r -> long_up r in
  long_up k;
  match series, values with
  | x :: later, v :: rest ->
    all_near_def later; all_near_def rest; distance_between later rest; is_between_def (-1_000_000Z) 1_000_000Z x; is_between_def (-1_000_000Z) 1_000_000Z v;
    (match x, v with Some x, Some v -> from_to_def (-1_000_000Z) x 1_000_000Z; from_to_def (-1_000_000Z) v 1_000_000Z; small_square (x - v) | _ -> ())
  | _ -> ()

(* {1 Ties of images} *)

(* As many values of the radar below -16 dB as above are no water. *)
let (radar_tie @ total) (l : word list) (s : Class_plain.span) (p : t) (n : t) (v : {v : t option | Image_plain.radar_say l s p n v && Image_plain.waves l s p n <> 0Z && Image_plain.waves l s p n = 2Z * Image_plain.low_waves l s p n}) : {u : unit | v === Some 0Z} =
  Image_plain.radar_say_def l s p n v; Plain.flag_def (Image_plain.waves l s p n < 2Z * Image_plain.low_waves l s p n)
(* A month in which no class has more images than water is water. *)
let (world_tie @ total) (s : Class_plain.span) (w : {w : word list | Class_plain.support s 0Z w = Class_plain.most s w w && Class_plain.voters s w <> 0Z && Window_plain.number_in_window s.from_ s.behind_ s.zone_ w <> 0Z}) (v : {v : t option | Image_plain.wet_say s w v}) : {u : unit | v === Some 1Z} =
  Image_plain.wet_say_def s w v; Row_plain.is_value_def v 1Z; Plain.flag_def (Class_plain.support s 0Z w = Class_plain.most s w w)
(* The largest index is the figure that section 3 of rule_1.md gives for these values: largest, no limit, scale 1 and none for what is missing. *)
let (largest_is_the_figure @ total) (l : t option list) :
    {u : unit | let q = { Figure_spec.what = 3Z; p = 0Z; above = Figure_spec.Free; no_image = 0Z; no_value = 0Z; none_kept = 0Z; a = 1Z; b = 1Z } in
      match Figure_spec.figure_put q (Figure_spec.all_of l) (Figure_spec.long_ (Figure_spec.known_values l)) (Figure_spec.kept_values Figure_spec.Free (Figure_spec.known_values l)) [] with v :: _ -> v === top_of l | [] -> false} =
  let q = { Figure_spec.what = 3Z; p = 0Z; above = Figure_spec.Free; no_image = 0Z; no_value = 0Z; none_kept = 0Z; a = 1Z; b = 1Z } in let k = Figure_spec.known_values l in let images = Figure_spec.all_of l in let known = Figure_spec.long_ k in
  let rec (all_kept @ total) (l : t list) : {u : unit | Figure_spec.kept_values Figure_spec.Free l === l && 0Z <= Figure_spec.long_ l} =
    Figure_spec.kept_values_def Figure_spec.Free l; Figure_spec.long__def l; match l with [] -> () | v :: r -> Figure_spec.is_kept_def Figure_spec.Free v; all_kept r in
  let rec (all_there @ total) (l : t option list) : {u : unit | 0Z <= Figure_spec.all_of l} = Figure_spec.all_of_def l; match l with [] -> () | _ :: r -> all_there r in
  all_kept k; all_there l; Figure_spec.figure_put_def q images known k []; let why = Figure_spec.reason_of images known known in Figure_spec.reason_of_def images known known; Figure_spec.without_def q why; top_of_def l; Figure_spec.long__def k; Figure_spec.all_of_def l; Figure_spec.known_values_def l;
  let e = Figure_spec.figure_of 3Z 0Z k [] in Figure_spec.figure_of_def 3Z 0Z k []; Figure_spec.scaled_def 1Z 1Z e; Cell_spec.nearest_def (e.over_ * 1Z) (e.under * 1Z); (match l with [] -> () | _ :: r -> all_there r); match k with [] -> () | _ :: r -> all_kept r

(* {1 The tables of section 6, as one sentence each}  The label at the end of the steps. *)

let[@def] built_steps (u : unit) : step list =
  [ { among = [ 0Z ]; figure = 1Z; test = 4Z; limit = 6Z; to_ = 1Z; drop = true }; { among = [ 1Z ]; figure = 2Z; test = 2Z; limit = 250_000Z; to_ = 0Z; drop = false }; { among = [ 1Z ]; figure = 3Z; test = 2Z; limit = 500_000Z; to_ = 0Z; drop = false } ]
let[@def] bare_steps (u : unit) : step list = [ { among = [ 0Z ]; figure = 1Z; test = 4Z; limit = 7Z; to_ = 7Z; drop = true } ]
let[@def] above (v : t option) (limit : t) : bool = match v with Some v -> limit < v | None -> false
let[@def] under (v : t option) (limit : t) : bool = match v with Some v -> v < limit | None -> false
let[@def] is_it (v : t option) (w : t) : bool = match v with Some v -> v = w | None -> false
let[@def] end_label (start : t option) (figures : t option list) (steps : step list) : t option = match steps_answer start figures steps with label :: _ -> label | [] -> None
(* What one step makes of a label, and the steps behind it. *)
let[@def] step_label (label : t option) (figures : t option list) (s : step) : t option = let v = figure_at figures s.figure in label_after label (state_of label v s) s
let[@def] rec run (label : t option) (figures : t option list) (steps : step list) : t option = match steps with [] -> label | s :: rest -> run (step_label label figures s) figures rest
let rec (run_is @ total) (figures : t option list) (label : t option) (last : t) (i : t) (steps : step list) : {u : unit | (course_of figures label last i steps).label === run label figures steps} =
  course_of_def figures label last i steps; run_def label figures steps;
  match steps with [] -> () | s :: rest -> step_label_def label figures s; let v = figure_at figures s.figure in let state = state_of label v s in run_is figures (label_after label state s) (if state = 2Z || state = 4Z then i else last) (i + 1Z) rest
let (end_is_run @ total) (start : t option) (figures : t option list) (steps : step list) : {u : unit | end_label start figures steps === run start figures steps} = end_label_def start figures steps; steps_answer_def start figures steps; run_is figures start 0Z 1Z steps
let (first_figures @ total) (a : t option) (b : t option) (c : t option) (given : t option list) : {u : unit | let l = a :: b :: c :: given in figure_at l 1Z === a && figure_at l 2Z === b && figure_at l 3Z === c && figure_at l 4Z === (match given with [] -> None | d :: _ -> d)} =
  let l = a :: b :: c :: given in figure_at_def l 1Z; figure_at_def l 2Z; figure_at_def l 3Z; figure_at_def l 4Z; figure_at_def (b :: c :: given) 1Z; figure_at_def (b :: c :: given) 2Z; figure_at_def (b :: c :: given) 3Z; figure_at_def (c :: given) 1Z; figure_at_def (c :: given) 2Z; figure_at_def given 1Z
let (one_label @ total) (a : t) (b : t) (c : t) (v : t) : {u : unit | Class_spec.is_among v [ a ] === (v = a) && Class_spec.is_among v [ a; b ] === (v = a || v = b) && Class_spec.is_among v [ a; b; c ] === (v = a || v = b || v = c)} =
  Class_spec.is_among_def v []; Class_spec.is_among_def v [ a ]; Class_spec.is_among_def v [ b ]; Class_spec.is_among_def v [ c ]; Class_spec.is_among_def v [ a; b ]; Class_spec.is_among_def v [ b; c ]; Class_spec.is_among_def v [ a; b; c ]
let (after_step @ total) (label : t option) (figures : t option list) (s : step) (v : {v : t option | v === figure_at figures s.figure}) (yes : bool) (asked : {b : bool | (match label with Some x -> b === Class_spec.is_among x s.among | None -> not b) && (match v with Some x -> yes === passes s.test x s.limit | None -> not yes)}) :
    {u : unit | step_label label figures s === (if not asked then label else if v === None then (if s.drop then None else label) else if yes then Some s.to_ else label)} =
  step_label_def label figures s; let state = state_of label v s in state_of_def label v s; label_after_def label state s
let (test_is @ total) (v : t option) (limit : t) :
    {u : unit | match v with None -> not (is_it v limit) && not (above v limit) && not (under v limit) | Some x -> passes 4Z x limit === is_it v limit && passes 2Z x limit === above v limit && passes 0Z x limit === under v limit && passes 3Z x limit === not (under v limit)} =
  is_it_def v limit; above_def v limit; under_def v limit; match v with None -> () | Some x -> passes_def 4Z x limit; passes_def 2Z x limit; passes_def 0Z x limit; passes_def 3Z x limit
(* 88: built-up is where the most frequent class is 6, unless the wet index is above 0.25 or green above 0.5. [given] are more figures, which are not asked. *)
let (built_up @ total) (usual : t option) (wet : t option) (green : t option) (given : t option list) :
    {u : unit | end_label (Some 0Z) (usual :: wet :: green :: given) (built_steps ()) === (if usual === None then None else if is_it usual 6Z && not (above wet 250_000Z) && not (above green 500_000Z) then Some 1Z else Some 0Z)} =
  let f = usual :: wet :: green :: given in let steps = built_steps () in built_steps_def (); end_is_run (Some 0Z) f steps; first_figures usual wet green given; one_label 0Z 0Z 0Z 0Z; one_label 1Z 0Z 0Z 0Z; one_label 1Z 0Z 0Z 1Z; test_is usual 6Z; test_is wet 250_000Z; test_is green 500_000Z;
  match steps with
  | [ a; b; c ] ->
    run_def (Some 0Z) f steps; let one = step_label (Some 0Z) f a in run_def one f [ b; c ]; let two = step_label one f b in run_def two f [ c ]; run_def (step_label two f c) f [];
    is_it_def one 1Z; is_it_def two 1Z; after_step (Some 0Z) f a usual (is_it usual 6Z) true; after_step one f b wet (above wet 250_000Z) (is_it one 1Z); after_step two f c green (above green 500_000Z) (is_it two 1Z)
  | _ -> ()
(* 89: barren is where the most frequent class is 7. *)
let (barren @ total) (usual : t option) (wet : t option) (green : t option) (given : t option list) :
    {u : unit | end_label (Some 0Z) (usual :: wet :: green :: given) (bare_steps ()) === (if usual === None then None else if is_it usual 7Z then Some 7Z else Some 0Z)} =
  let f = usual :: wet :: green :: given in let steps = bare_steps () in bare_steps_def (); end_is_run (Some 0Z) f steps; first_figures usual wet green given; one_label 0Z 0Z 0Z 0Z; test_is usual 7Z;
  match steps with [ a ] -> run_def (Some 0Z) f steps; run_def (step_label (Some 0Z) f a) f []; after_step (Some 0Z) f a usual (is_it usual 7Z) true | _ -> ()
(* 87, for a slope that is given: a crop on a steep slope is a tree first, and then the limit of trees is asked. *)
let[@def] crop_steps (u : unit) : step list =
  [ { among = [ 5Z ]; figure = 4Z; test = 3Z; limit = 30_000_000Z; to_ = 6Z; drop = false }; { among = [ 5Z ]; figure = 3Z; test = 0Z; limit = 150_000Z; to_ = 7Z; drop = false }; { among = [ 6Z ]; figure = 3Z; test = 0Z; limit = 300_000Z; to_ = 7Z; drop = false } ]
let (crop_or_tree @ total) (start : t) (usual : t option) (wet : t option) (green : t option) (slope : t option) :
    {u : unit | let steep = not (slope === None) && not (under slope 30_000_000Z) in
      end_label (Some start) [ usual; wet; green; slope ] (crop_steps ()) === Some (
        if start = 6Z || (start = 5Z && steep) then (if under green 300_000Z then 7Z else 6Z) else if start = 5Z then (if under green 150_000Z then 7Z else 5Z) else start)} =
  let f = [ usual; wet; green; slope ] in let steps = crop_steps () in crop_steps_def (); end_is_run (Some start) f steps; first_figures usual wet green [ slope ]; test_is slope 30_000_000Z; test_is green 150_000Z; test_is green 300_000Z;
  let ask (label : t option) (w : t) : {u : unit | match label with None -> true | Some x -> Class_spec.is_among x [ w ] === (x = w)} = match label with None -> () | Some x -> one_label w 0Z 0Z x in
  match steps with
  | [ a; b; c ] ->
    run_def (Some start) f steps; let one = step_label (Some start) f a in run_def one f [ b; c ]; let two = step_label one f b in run_def two f [ c ]; run_def (step_label two f c) f [];
    ask (Some start) 5Z; ask one 5Z; ask two 6Z; let steep = (match slope with None -> false | Some _ -> not (under slope 30_000_000Z)) in
    is_it_def one 5Z; is_it_def two 6Z; after_step (Some start) f a slope steep (start = 5Z); after_step one f b green (under green 150_000Z) (is_it one 5Z); after_step two f c green (under green 300_000Z) (is_it two 6Z)
  | _ -> ()
(* 91 and 92: the last season with water gives the label, and a wet index below 0.15 takes it away. *)
let (water_label @ total) (dry : t) (kharif : t option) (rabi : t option) (zaid : t option) (index : t option) :
    {u : unit | end_label (Some 0Z) [ kharif; rabi; zaid; index ] (Water_spec.water_steps dry) === (
      let wet = if is_it zaid 1Z then 4Z else if is_it rabi 1Z then 3Z else if is_it kharif 1Z then 2Z else 0Z in if dry = 1Z && kharif === None then None else Some (if under index 150_000Z then 0Z else wet))} =
  let f = [ kharif; rabi; zaid; index ] in let steps = Water_spec.water_steps dry in Water_spec.water_steps_def dry; end_is_run (Some 0Z) f steps; first_figures kharif rabi zaid [ index ]; test_is kharif 1Z; test_is rabi 1Z; test_is zaid 1Z; test_is index 150_000Z;
  let ask (label : t option) : {u : unit | match label with None -> true | Some x -> Class_spec.is_among x [ 0Z ] === (x = 0Z) && Class_spec.is_among x [ 0Z; 2Z ] === (x = 0Z || x = 2Z) && Class_spec.is_among x [ 0Z; 2Z; 3Z ] === (x = 0Z || x = 2Z || x = 3Z) && Class_spec.is_among x [ 2Z; 3Z; 4Z ] === (x = 2Z || x = 3Z || x = 4Z)} =
    match label with None -> () | Some x -> one_label 0Z 2Z 3Z x; one_label 2Z 3Z 4Z x in
  match steps with
  | [ a; b; c; d ] ->
    run_def (Some 0Z) f steps; let one = step_label (Some 0Z) f a in run_def one f [ b; c; d ]; let two = step_label one f b in run_def two f [ c; d ]; let three = step_label two f c in run_def three f [ d ]; run_def (step_label three f d) f [];
    ask (Some 0Z); ask one; ask two; ask three;
    is_it_def one 0Z; is_it_def one 2Z; is_it_def two 0Z; is_it_def two 2Z; is_it_def two 3Z; after_step (Some 0Z) f a kharif (is_it kharif 1Z) true; after_step one f b rabi (is_it rabi 1Z) (is_it one 0Z || is_it one 2Z); after_step two f c zaid (is_it zaid 1Z) (is_it two 0Z || is_it two 2Z || is_it two 3Z);
    is_it_def three 2Z; is_it_def three 3Z; is_it_def three 4Z; after_step three f d index (under index 150_000Z) (is_it three 2Z || is_it three 3Z || is_it three 4Z)
  | _ -> ()

(* {1 The same for whole lines}  A line of votes, and the lines of the entries 88, 89, 91 and 92. *)

let[@def] rec vote_words (l : t option list) (rest : word list) : word list = match l with [] -> rest | v :: more -> Word v :: vote_words more rest
let[@def] count_line (gap : t) (votes : t option list) (needs : word list) : word list =
  let n = Figure_spec.all_of votes in Word (Some 2Z) :: Word (Some gap) :: Word (Some n) :: Word (Some (Cell_spec.words needs)) :: vote_words votes needs
let rec (votes_there @ total) (l : t option list) (rest : word list) :
    {u : unit | let n = Figure_spec.all_of l in let w = vote_words l rest in 0Z <= n && are_figures n w && figures_of n w === l && past n w === rest} =
  let n = Figure_spec.all_of l in let w = vote_words l rest in Figure_spec.all_of_def l; vote_words_def l rest; are_figures_def n w; figures_of_def n w; past_def n w; match l with [] -> () | _ :: more -> votes_there more rest
let rec (swap_range @ total) (low : t) (high : t) (l : t option list) (i : t) : {u : unit | let r = swap l i in all_between low high r === all_between low high l && Figure_spec.all_of r = Figure_spec.all_of l} =
  let r = swap l i in swap_def l i; all_between_def low high l; all_between_def low high r; Figure_spec.all_of_def l; Figure_spec.all_of_def r;
  match l with
  | x :: later -> all_between_def low high later; Figure_spec.all_of_def later;
    (match later with y :: rest -> all_between_def low high (x :: rest); Figure_spec.all_of_def (x :: rest); if i <= 0Z then () else swap_range low high later (i - 1Z) | [] -> ())
  | [] -> ()
let rec (swaps_range @ total) (low : t) (high : t) (l : t option list) (places : t list) : {u : unit | let r = swaps l places in all_between low high r === all_between low high l && Figure_spec.all_of r = Figure_spec.all_of l} =
  swaps_def l places; match places with [] -> () | i :: more -> swap_range low high l i; swaps_range low high (swap l i) more
let (order_line @ total) (gap : t) (votes : t option list) (needs : word list) (places : t list) : {u : unit | Question_spec.reply (count_line gap (swaps votes places) needs) === Question_spec.reply (count_line gap votes needs)} =
  let m = swaps votes places in let a = count_line gap votes needs in let b = count_line gap m needs in count_line_def gap votes needs; count_line_def gap m needs; Question_spec.reply_def a; Question_spec.reply_def b;
  counted_reply_def a; counted_reply_def b; votes_there votes needs; votes_there m needs; swaps_range 0Z 1Z votes places; all_votes_def votes; all_votes_def m; order_votes gap (numbers_of (Cell_spec.words needs) needs) votes places

(* The words of the steps of an entry in a line, and a line of kind 7 without other figures, which starts at the label 0. *)
let[@def] step_words (among : t) (figure : t) (test : t) (limit : t) (to_ : t) (gap : t) (rest : word list) : word list =
  let n (v : t) = Word (Some v) in n 1Z :: n among :: n figure :: n test :: n limit :: n to_ :: n gap :: rest
let[@def] image_line (y : t) (zone : t) (m : t) (s : t) (i : t) (rest : word list) : word list =
  let n (v : t) = Word (Some v) in n 7Z :: n y :: n zone :: n 0Z :: n m :: n s :: n i :: n 0Z :: rest
let[@def] built_line (y : t) (zone : t) (s : t) (i : t) (images : word list) : word list =
  image_line y zone 3Z s i (step_words 0Z 1Z 4Z 6Z 1Z 1Z (step_words 1Z 2Z 2Z 250_000Z 0Z 0Z (step_words 1Z 3Z 2Z 500_000Z 0Z 0Z images)))
let[@def] bare_line (y : t) (zone : t) (s : t) (i : t) (images : word list) : word list = image_line y zone 1Z s i (step_words 0Z 1Z 4Z 7Z 7Z 1Z images)
let (step_read @ total) (m : {m : t | 1Z <= m}) (among : t) (figure : t) (test : {t : t | 0Z <= t && t <= 4Z}) (limit : t) (to_ : t) (gap : {g : t | 0Z <= g && g <= 1Z}) (rest : word list) :
    {u : unit | let l = step_words among figure test limit to_ gap rest in are_steps m l === are_steps (m - 1Z) rest && past_steps m l === past_steps (m - 1Z) rest
      && steps_of m l === { among = [ among ]; figure; test; limit; to_; drop = gap = 1Z } :: steps_of (m - 1Z) rest} =
  let n (v : t) : {w : word | w === Word (Some v)} = Word (Some v) in
  let l = step_words among figure test limit to_ gap rest in step_words_def among figure test limit to_ gap rest; are_steps_def m l; past_steps_def m l; steps_of_def m l;
  let six = n among :: n figure :: n test :: n limit :: n to_ :: n gap :: rest in let five = n figure :: n test :: n limit :: n to_ :: n gap :: rest in
  are_numbers_def 1Z six; are_numbers_def 0Z five; numbers_of_def 1Z six; numbers_of_def 0Z five; past_def 1Z six; past_def 0Z five; is_end_def five; step_of_def [ among ] five; from_to_def 0Z test 4Z; from_to_def 0Z gap 1Z;
  past_def 5Z five; past_def 4Z (n test :: n limit :: n to_ :: n gap :: rest); past_def 3Z (n limit :: n to_ :: n gap :: rest); past_def 2Z (n to_ :: n gap :: rest); past_def 1Z (n gap :: rest); past_def 0Z rest
let[@def] same_label (a : t option) (b : t option) : bool = match a, b with None, None -> true | Some a, Some b -> a = b | _ -> false
(* An answer with a label: what stands behind the reason 0 are the three figures and the label of these steps. *)
let[@def] ends_with (steps : step list) (a : t option list) : bool =
  match a with
  | why :: rest ->
    (match why, rest with
     | Some why, usual :: wet :: green :: label :: _ -> why = 0Z && same_label label (end_label (Some 0Z) [ usual; wet; green ] steps)
     | Some why, [] -> why <> 0Z
     | _ -> false)
  | [] -> false
let (built_steps_read @ total) (images : word list) :
    {u : unit | let l = step_words 0Z 1Z 4Z 6Z 1Z 1Z (step_words 1Z 2Z 2Z 250_000Z 0Z 0Z (step_words 1Z 3Z 2Z 500_000Z 0Z 0Z images)) in are_steps 3Z l && past_steps 3Z l === images && steps_of 3Z l === built_steps ()} =
  let two = step_words 1Z 3Z 2Z 500_000Z 0Z 0Z images in let one = step_words 1Z 2Z 2Z 250_000Z 0Z 0Z two in
  step_read 3Z 0Z 1Z 4Z 6Z 1Z 1Z one; step_read 2Z 1Z 2Z 2Z 250_000Z 0Z 0Z two; step_read 1Z 1Z 3Z 2Z 500_000Z 0Z 0Z images; are_steps_def 0Z images; past_steps_def 0Z images; steps_of_def 0Z images; built_steps_def ()
let (bare_steps_read @ total) (images : word list) : {u : unit | let l = step_words 0Z 1Z 4Z 7Z 7Z 1Z images in are_steps 1Z l && past_steps 1Z l === images && steps_of 1Z l === bare_steps ()} =
  step_read 1Z 0Z 1Z 4Z 7Z 7Z 1Z images; are_steps_def 0Z images; past_steps_def 0Z images; steps_of_def 0Z images; bare_steps_def ()
(* What the answer to a line of kind 7 is when its words of the steps, [l], are read as [steps]. *)
let (image_line_reply @ total) (y : t) (zone : t) (m : t) (s : t) (i : t) (l : word list) (images : word list) (steps : {x : step list | steps_of m l === x && are_steps m l && past_steps m l === images && 0Z <= m}) :
    {u : unit | ends_with steps (Question_spec.reply (image_line y zone m s i l))} =
  let q = image_line y zone m s i l in image_line_def y zone m s i l; Question_spec.reply_def q; Year_spec.label_reply_def q; past_def 0Z l; are_figures_def 0Z l; figures_of_def 0Z l; let a = Question_spec.reply q in ends_with_def steps a;
  Cell_spec.refuse_def 2Z; Cell_spec.refuse_def 13Z; Cell_spec.refuse_def 27Z; Cell_spec.refuse_def 28Z; Cell_spec.refuse_def 29Z;
  match images_read 0Z s i images with
  | None -> ()
  | Some x ->
    Cell_spec.refuse_def (images_refusal y zone 0Z s i x); let w = label_year y in let usual = (usual_in zone w x.world).class_is in let wet = top_index true zone w x.scenes in let green = top_index false zone w x.scenes in
    let f = [ usual; wet; green ] in end_label_def (Some 0Z) f steps; steps_answer_def (Some 0Z) f steps; let label = end_label (Some 0Z) f steps in same_label_def label label
let (built_line_told @ total) (y : t) (zone : t) (s : t) (i : t) (images : word list) : {u : unit | ends_with (built_steps ()) (Question_spec.reply (built_line y zone s i images))} =
  built_line_def y zone s i images; built_steps_read images; image_line_reply y zone 3Z s i (step_words 0Z 1Z 4Z 6Z 1Z 1Z (step_words 1Z 2Z 2Z 250_000Z 0Z 0Z (step_words 1Z 3Z 2Z 500_000Z 0Z 0Z images))) images (built_steps ())
let (bare_line_told @ total) (y : t) (zone : t) (s : t) (i : t) (images : word list) : {u : unit | ends_with (bare_steps ()) (Question_spec.reply (bare_line y zone s i images))} =
  bare_line_def y zone s i images; bare_steps_read images; image_line_reply y zone 1Z s i (step_words 0Z 1Z 4Z 7Z 7Z 1Z images) images (bare_steps ())
(* 88 and 89 as the reader of a map sees them: a line is refused, or its label is this one for the figures that stand in front of it. *)
let (entry_88 @ total) (y : t) (zone : t) (s : t) (i : t) (images : word list) :
    {u : unit | match Question_spec.reply (built_line y zone s i images) with
      | _ :: usual :: wet :: green :: label :: _ -> label === (if usual === None then None else if is_it usual 6Z && not (above wet 250_000Z) && not (above green 500_000Z) then Some 1Z else Some 0Z)
      | [ Some why ] -> why <> 0Z
      | _ -> false} =
  built_line_told y zone s i images; let a = Question_spec.reply (built_line y zone s i images) in ends_with_def (built_steps ()) a; match a with _ :: usual :: wet :: green :: label :: _ -> same_label_def label (end_label (Some 0Z) [ usual; wet; green ] (built_steps ())); built_up usual wet green [] | _ -> ()
let (entry_89 @ total) (y : t) (zone : t) (s : t) (i : t) (images : word list) :
    {u : unit | match Question_spec.reply (bare_line y zone s i images) with
      | _ :: usual :: _ :: _ :: label :: _ -> label === (if usual === None then None else if is_it usual 7Z then Some 7Z else Some 0Z)
      | [ Some why ] -> why <> 0Z
      | _ -> false} =
  bare_line_told y zone s i images; let a = Question_spec.reply (bare_line y zone s i images) in ends_with_def (bare_steps ()) a; match a with _ :: usual :: wet :: green :: label :: _ -> same_label_def label (end_label (Some 0Z) [ usual; wet; green ] (bare_steps ())); barren usual wet green [] | _ -> ()
(* 91 and 92 for each line of kind 8, whatever it says of missing months. *)
let (entry_91_92 @ total) (gap : t) (dry : t) (rest : word list) :
    {u : unit | match Question_spec.reply (Word (Some 8Z) :: Word (Some gap) :: Word (Some dry) :: rest) with
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: index :: kharif :: rabi :: zaid :: label :: _ ->
        let wet = if is_it zaid 1Z then 4Z else if is_it rabi 1Z then 3Z else if is_it kharif 1Z then 2Z else 0Z in label === (if dry = 1Z && kharif === None then None else Some (if under index 150_000Z then 0Z else wet))
      | [ Some why ] -> why <> 0Z
      | _ -> false} =
  let l = Word (Some 8Z) :: Word (Some gap) :: Word (Some dry) :: rest in Question_spec.reply_def l; Year_spec.water_images_reply_def l; Cell_spec.refuse_def 2Z;
  match rest with
  | Word (Some y) :: Word (Some zone) :: Word (Some r) :: Word (Some s) :: Word (Some i) :: images ->
    (match images_read r s i images with
     | None -> ()
     | Some x ->
       Cell_spec.refuse_def (images_refusal y zone r s i x);
       let k = Window_spec.count_of y 7Z in let first = four_months true zone k x.radar in let second = four_months false zone (k + 4Z) x.world in let third = four_months false zone (k + 8Z) x.world in let index = top_index true zone (label_year y) x.scenes in
       four_months_def true zone k x.radar; four_months_def false zone (k + 4Z) x.world; four_months_def false zone (k + 8Z) x.world;
       let answer = Water_spec.water_answer gap dry index first second third in Water_spec.water_answer_def gap dry index first second third;
       Year_spec.four_put_def third (index :: answer); let behind = Year_spec.four_put third (index :: answer) in Year_spec.four_put_def second behind; Year_spec.four_put_def first (Year_spec.four_put second behind);
       (match answer with
        | kharif :: rabi :: zaid :: _ ->
          let f = [ kharif; rabi; zaid; index ] in let steps = Water_spec.water_steps dry in end_label_def (Some 0Z) f steps; steps_answer_def (Some 0Z) f steps; water_label dry kharif rabi zaid index
        | _ -> ()))
  | _ -> ()
(* A season has water when at least so many of its four months say yes, and with skip the missing ones do not count: with fewer known months than are needed it never has. *)
let (season_is @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (need : {n : t | 1Z <= n}) (a : t option) (b : t option) (c : t option) (d : t option) :
    {u : unit | let votes = [ a; b; c; d ] in let v = Water_spec.season gap need votes in
      if gap = 0Z then v === Some (if need <= yes_of votes then 1Z else 0Z)
      else if gap = 1Z then v === (if missing_of votes = 4Z then None else Some (if need <= yes_of votes then 1Z else 0Z))
      else if gap = 2Z then v === (if need <= yes_of votes then Some 1Z else if yes_of votes + missing_of votes < need then Some 0Z else None)
      else v === (if missing_of votes <> 0Z then None else Some (if need <= yes_of votes then 1Z else 0Z))} =
  let votes = [ a; b; c; d ] in let needs = [ need; need; need; need ] in Water_spec.season_def gap need votes; counted_def gap needs votes; let yes = yes_of votes in let no = no_of votes in let missing = missing_of votes in decide_def gap needs yes no missing; numbers_up votes;
  first_vote a [ b; c; d ]; first_vote b [ c; d ]; first_vote c [ d ]; first_vote d []; let one (v : t option) : {u : unit | yes_of [ v ] + no_of [ v ] + missing_of [ v ] = 1Z} = first_vote v []; yes_of_def [ v ]; no_of_def [ v ]; missing_of_def [ v ]; yes_of_def []; no_of_def []; missing_of_def [] in one a; one b; one c; one d;
  yes_of_def []; no_of_def []; missing_of_def [];
  let same (k : {k : t | 1Z <= k && k <= 4Z}) : {u : unit | Figure_spec.number_in needs k = need} =
    Figure_spec.number_in_def needs k; Figure_spec.number_in_def [ need; need; need ] (k - 1Z); Figure_spec.number_in_def [ need; need ] (k - 2Z); Figure_spec.number_in_def [ need ] (k - 3Z) in
  if 1Z <= yes + no + missing && yes + no + missing <= 4Z then same (yes + no + missing) else (); if 1Z <= yes + no && yes + no <= 4Z then same (yes + no) else ()
