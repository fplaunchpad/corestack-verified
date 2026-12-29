(* Section 6b, figures: the answers of figures_spec.ml are right by figures_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Figures_spec
open Plain
open Common_plain
open Figures_plain
open Common_laws

(* {1 Words behind a place} *)

let rec (step_far @ total) (l : word list) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j}) : {u : unit | words_from (words_from l i) j === words_from l (i + j) && word_at (words_from l i) j === word_at l (i + j)} =
  words_from_def l i; words_from_def l (i + j); word_at_def l (i + j);
  if i = 0Z then () else match l with [] -> words_from_def [] j; word_at_def [] j | _ :: r -> step_far r (i - 1Z) j
let rec (all_split @ total) (l : word list) (i : t) (m : {m : t | 0Z <= m}) (n : {n : t | 0Z <= n}) : {u : unit | all_numbers l i (m + n) === (all_numbers l i m && all_numbers l (i + m) n)} =
  all_numbers_def l i (m + n); all_numbers_def l i m; if m = 0Z then () else all_split l (i + 1Z) (m - 1Z) n
[@@decreases m]
(* A place among numbers holds one. *)
let rec (one_number @ total) (l : word list) (i : t) (n : {n : t | all_numbers l i n}) (j : {j : t | i <= j && j < i + n}) : {u : unit | is_number l j && word_at l j === copied l j} =
  all_numbers_def l i n; copied_def l j; word_told l j; if i = j then () else one_number l (i + 1Z) (n - 1Z) j
[@@decreases if n < 0Z then 0Z else n]

(* The numbers of a group stand at the places from [i] on, and the words behind it are those from there on. *)
let (first_group_is @ total) (l : word list) :
    {u : unit | match first_of l with
      | None -> not (all_numbers l 1Z 7Z) || amount l < 8Z
      | Some g ->
        all_numbers l 1Z 7Z && g.way_ = number_at l 1Z && g.p_ = number_at l 2Z && g.q_ = number_at l 3Z && g.r_ = number_at l 4Z && g.s_ = number_at l 5Z && g.end_ = number_at l 6Z && g.zone_ = number_at l 7Z && g.later === words_from l 8Z} =
  first_of_def l; words_from_def l 0Z; word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z; word_on l 7Z;
  all_numbers_def l 1Z 7Z; all_numbers_def l 2Z 6Z; all_numbers_def l 3Z 5Z; all_numbers_def l 4Z 4Z; all_numbers_def l 5Z 3Z; all_numbers_def l 6Z 2Z; all_numbers_def l 7Z 1Z; all_numbers_def l 8Z 0Z
(* Seven words from place [i] on, one by one. *)
let (seven_on @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | all_numbers l i 7Z === (is_number l i && is_number l (i + 1Z) && is_number l (i + 2Z) && is_number l (i + 3Z) && is_number l (i + 4Z) && is_number l (i + 5Z) && is_number l (i + 6Z))
      && all_numbers l i 6Z === (is_number l i && is_number l (i + 1Z) && is_number l (i + 2Z) && is_number l (i + 3Z) && is_number l (i + 4Z) && is_number l (i + 5Z))} =
  all_numbers_def l i 7Z; all_numbers_def l (i + 1Z) 6Z; all_numbers_def l (i + 2Z) 5Z; all_numbers_def l (i + 3Z) 4Z; all_numbers_def l (i + 4Z) 3Z; all_numbers_def l (i + 5Z) 2Z; all_numbers_def l (i + 6Z) 1Z; all_numbers_def l (i + 7Z) 0Z;
  all_numbers_def l i 6Z; all_numbers_def l (i + 1Z) 5Z; all_numbers_def l (i + 2Z) 4Z; all_numbers_def l (i + 3Z) 3Z; all_numbers_def l (i + 4Z) 2Z; all_numbers_def l (i + 5Z) 1Z; all_numbers_def l (i + 6Z) 0Z
let (second_group_is @ total) (l : word list) :
    {u : unit | match second_of (words_from l 8Z) with
      | None -> not (all_numbers l 8Z 7Z)
      | Some h ->
        all_numbers l 8Z 7Z && h.does.step_ = number_at l 8Z && h.does.c_ = number_at l 9Z && h.does.d_ = number_at l 10Z && h.what_ = number_at l 11Z && h.p_what = number_at l 12Z && h.how_ = number_at l 13Z && h.limit_ = number_at l 14Z
        && h.later_two === words_from l 15Z} =
  second_of_def (words_from l 8Z); seven_on l 8Z; word_on l 8Z; word_on l 9Z; word_on l 10Z; word_on l 11Z; word_on l 12Z; word_on l 13Z; word_on l 14Z
let (third_group_is @ total) (l : word list) :
    {u : unit | match third_of (words_from l 15Z) with
      | None -> not (all_numbers l 15Z 6Z)
      | Some o ->
        all_numbers l 15Z 6Z && o.other.from = number_at l 15Z && o.other.behind = number_at l 16Z && o.what_up = number_at l 17Z && o.p_up = number_at l 18Z && o.how_up = number_at l 19Z && o.limit_up = number_at l 20Z && o.later_three === words_from l 21Z} =
  third_of_def (words_from l 15Z); seven_on l 15Z; word_on l 15Z; word_on l 16Z; word_on l 17Z; word_on l 18Z; word_on l 19Z; word_on l 20Z
let (fourth_group_is @ total) (l : word list) :
    {u : unit | match fourth_of (words_from l 21Z) with
      | None -> not (all_numbers l 21Z 6Z)
      | Some e ->
        all_numbers l 21Z 6Z && e.image_ = number_at l 21Z && e.value_none = number_at l 22Z && e.kept_ = number_at l 23Z && e.a_ = number_at l 24Z && e.b_ = number_at l 25Z && e.count_ = number_at l 26Z && e.images_ === words_from l 27Z && 27Z <= amount l} =
  fourth_of_def (words_from l 21Z); seven_on l 21Z; word_on l 21Z; word_on l 22Z; word_on l 23Z; word_on l 24Z; word_on l 25Z; word_on l 26Z
let (numbers_split @ total) (l : word list) : {u : unit | all_numbers l 1Z 26Z === (all_numbers l 1Z 7Z && all_numbers l 8Z 7Z && all_numbers l 15Z 6Z && all_numbers l 21Z 6Z)} =
  all_split l 1Z 7Z 19Z; all_split l 8Z 7Z 12Z; all_split l 15Z 6Z 6Z

(* {1 The images} *)

let rec (all_of_up @ total) (v : t option list) : {u : unit | 0Z <= all_of v && amount (words_put v) = all_of v && are_values (words_put v) && values_of (words_put v) === v} =
  all_of_def v; words_put_def v; amount_def (words_put v); are_values_def (words_put v); values_of_def (words_put v); match v with [] -> () | _ :: r -> all_of_up r
let rec (shots_up @ total) (w : word list) :
    {u : unit | are_shots w === are_triples w && 0Z <= shots_many (shots_of w) && (not (are_triples w) || (amount w = 3Z * shots_many (shots_of w) && single (shots_of w) === not (some_second w) && times_fine (shots_of w) === not (odd_moment w)))} =
  are_shots_def w; are_triples_def w; shots_of_def w; shots_many_def (shots_of w); single_def (shots_of w); some_second_def w; times_fine_def (shots_of w); odd_moment_def w; amount_def w;
  match w with
  | [] -> ()
  | t :: r -> amount_def r; (match r with [] -> () | _ :: r -> amount_def r; (match r with [] -> () | _ :: r -> shots_up r; (match t with Word (Some t) -> is_time_def t; range_is 0Z t 10_000_000_000_000Z | _ -> ())))
let (far_is @ total) (most : t) (v : t option) : {u : unit | Value_spec.is_up_to most v === not (beyond_most most v)} = Value_spec.is_up_to_def most v; beyond_most_def most v; match v with Some v -> from_to_def (0Z - most) v most | None -> ()
let rec (stored_are @ total) (most : t) (w : {w : word list | are_triples w}) : {u : unit | stored_fine most (shots_of w) === not (odd_stored most w)} =
  are_triples_def w; shots_of_def w; stored_fine_def most (shots_of w); odd_stored_def most w;
  match w with Word (Some _) :: Word x :: Word y :: rest -> far_is most x; far_is most y; stored_are most rest | _ -> ()
let rec (within_are @ total) (l : word list) (win : window) (w : {w : word list | are_triples w}) :
    {u : unit | let n = within_window l win.from win.behind w in shots_in (number_at l 7Z) win (shots_of w) = n && 0Z <= n} =
  are_triples_def w; shots_of_def w; shots_in_def (number_at l 7Z) win (shots_of w); within_window_def l win.from win.behind w;
  match w with Word (Some time) :: _ :: _ :: rest -> in_is (number_at l 7Z) win time; flag_def (falls_in win.from win.behind (number_at l 7Z) time); within_are l win rest | _ -> ()

(* {1 The value of an image} *)

let rec (root_reached @ total) (s : t) (r : {r : t | 0Z <= r && (r = 0Z || (r - 1Z) * (r - 1Z) < s)}) : {u : unit | let q = root_from s r in 0Z <= q && s <= q * q && (q = 0Z || (q - 1Z) * (q - 1Z) < s)} =
  root_from_def s r; if s <= r * r then () else if s <= r then begin let _ : {u : unit | r = 0Z || r <= r * r} = () in () end else root_reached s (r + 1Z)
[@@decreases if s <= r then 0Z else s - r]
(* The speed by halving is the root by counting. *)
let (speed_is @ total) (u : {u : t | -500_000_000Z <= u && u <= 500_000_000Z}) (v : {v : t | -500_000_000Z <= v && v <= 500_000_000Z}) :
    {w : unit | let r = root_from (u * u + v * v) 0Z in Value_spec.speed (Some u) (Some v) === Some r && 0Z <= r && r <= 1_000_000_000Z} =
  let s = u * u + v * v in Value_spec.speed_def (Some u) (Some v); Value_laws.square_small u; Value_laws.square_small v; Value_laws.root_is s (-1Z) 1_000_000_000Z; root_reached s 0Z;
  let r = Value_spec.root_between s (-1Z) 1_000_000_000Z in Value_laws.one_root s r (root_from s 0Z); Value_laws.none_lower s 1_000_000_000Z r
let (index_is_nearest @ total) (both : t) (p : t) (q : t) : {u : unit | Value_spec.difference both (Some p) (Some q) === (if both = 1Z || both = 0Z then index_of both p q else Value_spec.difference both (Some p) (Some q))} =
  Value_spec.difference_def both (Some p) (Some q); index_of_def both p q; nearest_def (1_000_000Z * (p - q)) (p + q)
(* The definition and the second statement give an image the same value, and one that a figure takes. *)
let[@def] as_said (l : word list) (m : making) : bool =
  let step = number_at l 8Z in m.step_ = step && m.c_ = number_at l 9Z && m.d_ = number_at l 10Z && is_making m
let[@def] most_of (l : word list) : t = if number_at l 8Z = 2Z then 500_000_000Z else 1_000_000_000Z
let (value_is_made @ total) (l : word list) (m : {m : making | as_said l m}) (x : {x : t option | not (beyond_most (most_of l) x)}) (y : {y : t option | not (beyond_most (most_of l) y)}) :
    {u : unit | let v = image_value l x y in made m x y === v && (match v with Some v -> -1_000_000_000Z <= v && v <= 1_000_000_000Z | None -> true)} =
  as_said_def l m; most_of_def l; is_making_def m; is_choice_def m.c_; from_to_def 0Z m.c_ 1Z; made_def m x y; image_value_def l x y; beyond_most_def (most_of l) x; beyond_most_def (most_of l) y;
  let step = number_at l 8Z in
  if step = 1Z then begin
    Value_spec.difference_def m.c_ x y; (match x, y with Some p, Some q -> index_is_nearest m.c_ p q; Heart_laws.difference_between m.c_ (Some p) (Some q) | _ -> ())
  end
  else if step = 2Z then begin Value_spec.speed_def x y; (match x, y with Some p, Some q -> speed_is p q | _ -> ()) end
  else if step = 3Z then begin Value_spec.valid_def m.c_ m.d_ x; (match x with Some p -> outside_def m.c_ p m.d_ | None -> ()) end
  else ()
let[@def] rec small_values (l : t option list) : bool = match l with [] -> true | v :: rest -> (match v with Some v -> -1_000_000_000Z <= v && v <= 1_000_000_000Z | None -> true) && small_values rest
let rec (values_are @ total) (l : word list) (m : {m : making | as_said l m}) (win : window) (w : {w : word list | are_triples w && not (odd_stored (most_of l) w)}) :
    {u : unit | let v = made_in m (number_at l 7Z) win (shots_of w) in words_put v === window_values l win.from win.behind w && all_of v = within_window l win.from win.behind w && small_values v} =
  let zone = number_at l 7Z in are_triples_def w; odd_stored_def (most_of l) w; let s = shots_of w in shots_of_def w; let v = made_in m zone win s in made_in_def m zone win s; words_put_def v; all_of_def v; small_values_def v;
  window_values_def l win.from win.behind w; within_window_def l win.from win.behind w;
  match w with Word (Some time) :: Word x :: Word y :: rest -> in_is zone win time; flag_def (falls_in win.from win.behind zone time); value_is_made l m x y; values_are l m win rest | _ -> ()

(* {1 The question about one window} *)

let rec (small_known @ total) (l : t option list) : {u : unit | small_values l === all_within (-1_000_000_000Z) 1_000_000_000Z (known_values l)} =
  small_values_def l; known_values_def l; all_within_def (-1_000_000_000Z) 1_000_000_000Z (known_values l); match l with [] -> () | v :: r -> small_known r; (match v with Some v -> from_to_def (-1_000_000_000Z) v 1_000_000_000Z | None -> ())
let rec (small_kept @ total) (x : limit) (low : t) (high : t) (l : {l : t list | all_within low high l}) : {u : unit | all_within low high (kept_values x l)} =
  all_within_def low high l; kept_values_def x l; all_within_def low high (kept_values x l); match l with [] -> () | _ :: r -> small_kept x low high r
(* A choice that no figure refuses. *)
let[@def] fine_choice (q : choice) : bool =
  from_to 0Z q.what_of 4Z && is_choice q.image_is && is_choice q.value_is && is_choice q.kept_is && is_percent q && is_factor q.a_of && is_factor q.b_of && (match limit_of q.how_of q.limit_is q.why_is with Some x -> is_limit x | None -> false)
let[@def] asked_by (q : choice) (above : limit) : asked = { what = q.what_of; p = q.p_of; above; no_image = q.image_is; no_value = q.value_is; none_kept = q.kept_is; a = q.a_of; b = q.b_of }
let (read_is @ total) (q : {q : choice | fine_choice q}) (v : t option list) : {u : unit | match limit_of q.how_of q.limit_is q.why_is with None -> false | Some x -> figure_read (line_for q v) === Some { asked = asked_by q x; given = v }} =
  fine_choice_def q; line_for_def q v; let l = line_for q v in figure_read_def l; all_of_up v; match limit_of q.how_of q.limit_is q.why_is with None -> () | Some x -> asked_by_def q x; is_asked_def (asked_by q x)
let (figure_answers @ total) (q : {q : choice | fine_choice q}) (v : {v : t option list | small_values v && all_of v <= 10_000Z}) :
    {u : unit | let a = figure_for q v in Figure_plain.figure_right (line_for q v) (Some 0Z :: a) && (match a with [ _; Some _; _; _; _ ] -> true | _ -> false)
      && (match limit_of q.how_of q.limit_is q.why_is with None -> false | Some x -> let known = known_values v in let k = kept_values x known in let d = asked_by q x in a === figure_put d (all_of v) (long_ known) k (sorted_for d k))} =
  let l = line_for q v in read_is q v; figure_for_def q v; behind_first_def (figure_reply l); Figure_laws.figure_told l; fine_choice_def q; small_known v; is_percent_def q; figure_reply_def l;
  match limit_of q.how_of q.limit_is q.why_is with
  | None -> ()
  | Some x -> asked_by_def q x; let d = asked_by q x in let known = known_values v in figure_refusal_def d (all_of v) known; let k = kept_values x known in figure_put_def d (all_of v) (long_ known) k (sorted_for d k)
(* The figure of the other window is a limit: twice a value from -10^9 to 10^9, or the mark with a reason. *)
let (figure_limits @ total) (q : {q : choice | fine_choice q && from_to 2Z q.what_of 4Z && is_choice q.how_of && q.why_is = 0Z && q.image_is = 0Z && q.value_is = 0Z && q.kept_is = 0Z && q.a_of = 2Z && q.b_of = 1Z}) (v : {v : t option list | small_values v && all_of v <= 10_000Z}) :
    {u : unit | match figure_for q v with w :: Some why :: _ -> (match w with Some x -> from_to (-2_000_000_000Z) x 2_000_000_000Z && why = 0Z | None -> 1Z <= why && why <= 3Z) | _ -> false} =
  figure_answers q v; fine_choice_def q; small_known v; from_to_def 2Z q.what_of 4Z; is_percent_def q; from_to_def 0Z q.p_of 100Z; is_choice_def q.how_of; from_to_def 0Z q.how_of 1Z; limit_of_def q.how_of q.limit_is q.why_is;
  match limit_of q.how_of q.limit_is q.why_is with
  | None -> ()
  | Some x ->
    let d = asked_by q x in asked_by_def q x; let known = known_values v in let k = kept_values x known in let s = sorted_for d k in small_kept x (-1_000_000_000Z) 1_000_000_000Z known; long__def k;
    let why = reason_of (all_of v) (long_ known) (long_ k) in figure_put_def d (all_of v) (long_ known) k s; reason_of_def (all_of v) (long_ known) (long_ k); without_def d why;
    if why = 0Z then begin
      let p = if q.what_of = 4Z then q.p_of else 0Z in Heart_laws.figure_between q.what_of p (-1_000_000_000Z) 1_000_000_000Z k 2Z 1Z; nearest_def (-1_000_000_000Z * 2Z) 1Z; nearest_def (1_000_000_000Z * 2Z) 1Z; sorted_for_def d k;
      figure_of_def q.what_of q.p_of k s; figure_of_def q.what_of p k (in_order k); let r = scaled 2Z 1Z (figure_of q.what_of q.p_of k s) in from_to_def (-2_000_000_000Z) r 2_000_000_000Z
    end
    else ()
let (other_is_fine @ total) (q : {q : choice | from_to 0Z q.what_of 4Z && is_choice q.image_is && is_choice q.value_is && is_choice q.kept_is && is_percent q && is_factor q.a_of && is_factor q.b_of})
    (a : {a : t option list | match a with w :: Some why :: _ -> (match w with Some x -> from_to (-2_000_000_000Z) x 2_000_000_000Z && why = 0Z | None -> 1Z <= why && why <= 3Z) | _ -> false}) : {u : unit | fine_choice (above_other q a)} =
  above_other_def q a; let z = above_other q a in fine_choice_def z; is_percent_def q; is_percent_def z; limit_of_def 2Z z.limit_is z.why_is; from_to_def 0Z z.why_is 3Z; from_to_def 1Z z.why_is 3Z;
  match limit_of 2Z z.limit_is z.why_is with Some x -> is_limit_def x | None -> ()

(* {1 Windows} *)

(* The line about windows with seven numbers. *)
let[@def] windows_words (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) (zone : t) : word list = [ Word (Some 1Z); Word (Some way); Word (Some p); Word (Some q); Word (Some r); Word (Some s); Word (Some how); Word (Some zone) ]
let (windows_places @ total) (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) (zone : t) :
    {u : unit | let l = windows_words way p q r s how zone in amount l = 8Z && all_numbers l 1Z 7Z && number_at l 1Z = way && number_at l 2Z = p && number_at l 3Z = q && number_at l 4Z = r && number_at l 5Z = s && number_at l 6Z = how && number_at l 7Z = zone} =
  let l = windows_words way p q r s how zone in windows_words_def way p q r s how zone; words_from_def l 0Z; word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z; word_on l 6Z; word_on l 7Z; Window_laws.all_seven l;
  let r0 = words_from l 8Z in amount_from l 8Z; words_up l; step_on l 8Z; amount_def l; let t1 = words_from l 1Z in amount_def t1; let t2 = words_from l 2Z in amount_def t2; let t3 = words_from l 3Z in amount_def t3; let t4 = words_from l 4Z in amount_def t4;
  let t5 = words_from l 5Z in amount_def t5; let t6 = words_from l 6Z in amount_def t6; let t7 = words_from l 7Z in amount_def t7; amount_def r0
(* What the definition reads and refuses there, the second statement does too, and it finds the windows right. *)
let (windows_read @ total) (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) (zone : t) :
    {u : unit | let l = windows_words way p q r s how zone in
      match way_of way p q r s how with
      | None -> not (Window_plain.windows_question l)
      | Some x -> Window_plain.windows_question l && bad_ways x === Window_plain.windows_window l && (bad_ways x || bad_number x === Window_plain.windows_size l)} =
  let l = windows_words way p q r s how zone in windows_places way p q r s how zone; way_of_def way p q r s how; Window_plain.windows_question_def l; outside_def 0Z way 3Z; range_is 0Z how 2Z; outside_def 0Z how 2Z;
  match way_of way p q r s how with None -> () | Some x -> Window_laws.same_ways_def l x; Window_laws.ways_window l x; if bad_ways x then () else Window_laws.ways_size l x
let (windows_right_there @ total) (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) (zone : {z : t | not (no_zone z)}) :
    {u : unit | match way_of way p q r s how with
      | None -> true
      | Some x -> bad_ways x || bad_number x || (let ws = windows_of x in Window_plain.windows_right (windows_words way p q r s how zone) (Some 0Z :: Some (amount_of ws) :: days_of ws))} =
  let l = windows_words way p q r s how zone in windows_words_def way p q r s how zone; Window_laws.windows_told l; windows_reply_def l; zone_is zone

(* {1 Windows with too many images} *)

let (crowded_is @ total) (l : {l : word list | are_triples (words_from l 27Z)}) (w : window) : {u : unit | is_crowded l w.from w.behind === (10_000Z < shots_in (number_at l 7Z) w (shots_of (words_from l 27Z)))} = is_crowded_def l w.from w.behind; within_are l w (words_from l 27Z)
let rec (months_crowded @ total) (l : {l : word list | are_triples (words_from l 27Z)}) (k : {k : t | 23_640Z <= k}) (n : t) : {u : unit | some_crowded (number_at l 7Z) (months_from k n) (shots_of (words_from l 27Z)) === month_crowded l k n} =
  let s = shots_of (words_from l 27Z) in let ws = months_from k n in months_from_def k n; some_crowded_def (number_at l 7Z) ws s; month_crowded_def l k n;
  if n <= 0Z then () else begin Common_laws.first_is k; month_longer k; month_window_def k (k + 1Z); let w = month_window k (k + 1Z) in crowded_is l w; months_crowded l (k + 1Z) (n - 1Z) end
[@@decreases if n < 0Z then 0Z else n]
let rec (steps_crowded @ total) (l : {l : word list | are_triples (words_from l 27Z)}) (s : {s : steps | Window_laws.same_steps l s && 0Z <= s.how && s.how <= 2Z}) (at_ : t) : {u : unit | some_crowded (number_at l 7Z) (steps_from s at_) (shots_of (words_from l 27Z)) === step_crowded l at_} =
  Window_laws.same_steps_def l s; let sh = shots_of (words_from l 27Z) in let ws = steps_from s at_ in steps_from_def s at_; some_crowded_def (number_at l 7Z) ws sh; step_crowded_def l at_;
  if s.last < at_ then () else begin
    steps_crowded l s (at_ + s.step); let stop = at_ + s.length in crowded_is l { from = at_; behind = (if s.how = 0Z && s.last < stop then s.last else stop) } end
[@@decreases if s.last < at_ then 0Z else s.last - at_ + 1Z]
let (all_crowded @ total) (l : {l : word list | are_triples (words_from l 27Z)}) (x : {x : ways | Window_laws.same_ways l x && not (bad_ways x)}) : {u : unit | some_crowded (number_at l 7Z) (windows_of x) (shots_of (words_from l 27Z)) === some_window_crowded l} =
  let zone = number_at l 7Z in let sh = shots_of (words_from l 27Z) in Window_laws.same_ways_def l x; bad_ways_def x; windows_of_def x; some_window_crowded_def l; let ws = windows_of x in some_crowded_def zone ws sh; some_crowded_def zone [] sh;
  match x with
  | One w -> crowded_is l w
  | Months (y, m, n) -> from_to_def 1_970Z y 2_199Z; from_to_def 1Z m 12Z; count_of_def y m; months_crowded l (count_of y m) n
  | Year y -> from_to_def 1_970Z y 2_199Z; let w = year_window y in year_window_def y; count_of_def y 7Z; count_of_def (y + 1Z) 7Z; month_window_def (count_of y 7Z) (count_of (y + 1Z) 7Z); Common_laws.first_is (12Z * y + 6Z); Common_laws.first_is (12Z * y + 18Z); crowded_is l w
  | Steps s -> from_to_def 1Z s.step 366Z; from_to_def 1Z s.length 366Z; Window_laws.same_steps_def l s; steps_crowded l s s.first

(* {1 What the words of a line ask} *)

let[@def] first_asked (l : word list) : choice = { what_of = number_at l 11Z; p_of = number_at l 12Z; how_of = number_at l 13Z; limit_is = Some (number_at l 14Z); why_is = 0Z; image_is = number_at l 21Z; value_is = number_at l 22Z; kept_is = number_at l 23Z; a_of = number_at l 24Z; b_of = number_at l 25Z }
let[@def] other_asked (l : word list) : choice = { what_of = number_at l 17Z; p_of = number_at l 18Z; how_of = number_at l 19Z; limit_is = Some (number_at l 20Z); why_is = 0Z; image_is = 0Z; value_is = 0Z; kept_is = 0Z; a_of = 2Z; b_of = 1Z }
let[@def] making_asked (l : word list) : making = { step_ = number_at l 8Z; c_ = number_at l 9Z; d_ = number_at l 10Z }
let[@def] drawn_asked (l : word list) (x : ways) : drawn = { ways_of = x; zone_of = number_at l 7Z; making = making_asked l; asked_ = first_asked l; frame = { from = number_at l 15Z; behind = number_at l 16Z }; up = other_asked l }
let[@def] ways_asked (l : word list) : ways option = way_of (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z)
let (ways_line_is @ total) (l : word list) : {u : unit | ways_line l === windows_words (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z)} =
  ways_line_def l; windows_words_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z); copied_def l 1Z; copied_def l 2Z; copied_def l 3Z; copied_def l 4Z; copied_def l 5Z; copied_def l 6Z; copied_def l 7Z
let (choice_said @ total) (v : t) : {u : unit | is_choice v === (v = 0Z || v = 1Z)} = is_choice_def v; from_to_def 0Z v 1Z
(* The conditions on the numbers. *)
let (drawn_is @ total) (l : word list) (x : ways) :
    {u : unit | (is_drawn (drawn_asked l x) && fits (making_asked l) (shots_of (words_from l 27Z)) && are_triples (words_from l 27Z))
      === (step_question l && not (outside 0Z (number_at l 11Z) 4Z) && ceiling_question l && is_yes_or_no l 21Z && is_yes_or_no l 22Z && is_yes_or_no l 23Z && are_triples (words_from l 27Z))} =
  let q = drawn_asked l x in let m = making_asked l in drawn_asked_def l x; making_asked_def l; first_asked_def l; other_asked_def l; is_drawn_def q; is_making_def m; let w = words_from l 27Z in fits_def m (shots_of w); shots_up w; step_question_def l; ceiling_question_def l;
  is_yes_or_no_def l 21Z; is_yes_or_no_def l 22Z; is_yes_or_no_def l 23Z; is_yes_or_no_def l 19Z; choice_said (number_at l 9Z); choice_said (number_at l 21Z); choice_said (number_at l 22Z); choice_said (number_at l 23Z); choice_said (number_at l 19Z);
  is_nil_def l 14Z; is_nil_def l 15Z; is_nil_def l 16Z; is_nil_def l 17Z; is_nil_def l 18Z; is_nil_def l 19Z; is_nil_def l 20Z; is_nought_def (Some (number_at l 14Z)); is_nought_def (Some (number_at l 20Z));
  range_is 0Z (number_at l 11Z) 4Z; range_is 0Z (number_at l 13Z) 2Z; range_is 2Z (number_at l 17Z) 4Z; from_to_def 0Z (number_at l 13Z) 2Z
let (drawn_read_is @ total) (l : word list) :
    {u : unit | match drawn_read l with
      | None -> not (figures_question l)
      | Some r -> figures_question l && (match ways_asked l with Some x -> r.drawn === drawn_asked l x | None -> false) && r.shots === shots_of (words_from l 27Z)} =
  drawn_read_def l; figures_question_def l; numbers_split l; first_group_is l; second_group_is l; third_group_is l; fourth_group_is l; ways_line_is l; ways_asked_def l;
  windows_read (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z); let w = words_from l 27Z in shots_up w; (if 27Z <= amount l then amount_from l 27Z else ());
  match first_of l with
  | None -> ()
  | Some g ->
    (match ways_asked l with
     | None -> ()
     | Some x ->
       drawn_is l x; drawn_asked_def l x; making_asked_def l; first_asked_def l; other_asked_def l;
       (match second_of g.later with None -> () | Some h -> (match third_of h.later_two with None -> () | Some o -> (match fourth_of o.later_three with None -> () | Some e -> drawn_of_def g x h o e))))

(* {1 The refusals} *)

let (seven_reasons @ total) (a : bool) (b : bool) (c : bool) (d : bool) (e : bool) (f : bool) (g : bool) :
    {u : unit | first_reason [ { code = 11Z; holds_ = a }; { code = 12Z; holds_ = b }; { code = 13Z; holds_ = c }; { code = 14Z; holds_ = d }; { code = 15Z; holds_ = e }; { code = 16Z; holds_ = f }; { code = 17Z; holds_ = g } ]
      = (if a then 11Z else if b then 12Z else if c then 13Z else if d then 14Z else if e then 15Z else if f then 16Z else if g then 17Z else 0Z)} =
  let c2 = { code = 12Z; holds_ = b } in let c3 = { code = 13Z; holds_ = c } in let c4 = { code = 14Z; holds_ = d } in let c5 = { code = 15Z; holds_ = e } in let c6 = { code = 16Z; holds_ = f } in let c7 = { code = 17Z; holds_ = g } in
  first_reason_def [ { code = 11Z; holds_ = a }; c2; c3; c4; c5; c6; c7 ]; first_reason_def [ c2; c3; c4; c5; c6; c7 ]; first_reason_def [ c3; c4; c5; c6; c7 ]; first_reason_def [ c4; c5; c6; c7 ]; first_reason_def [ c5; c6; c7 ]; first_reason_def [ c6; c7 ]; first_reason_def [ c7 ]; first_reason_def []
let (scale_is @ total) (l : word list) (i : t) : {u : unit | Figure_plain.odd_scale l i === not (is_factor (number_at l i) && is_factor (number_at l (i + 1Z)))} =
  Figure_plain.odd_scale_def l i; is_factor_def (number_at l i); is_factor_def (number_at l (i + 1Z)); from_to_def 1Z (number_at l i) 100_000Z; from_to_def 1Z (number_at l (i + 1Z)) 100_000Z
let (ends_are @ total) (l : word list) : {u : unit | ends_fine (making_asked l) === not (odd_ends l)} =
  let m = making_asked l in making_asked_def l; ends_fine_def m; odd_ends_def l; range_is (-1_000_000_000Z) m.c_ 1_000_000_000Z; range_is (-1_000_000_000Z) m.d_ 1_000_000_000Z
let (drawn_refused @ total) (l : {l : word list | figures_question l}) (x : {x : ways | ways_asked l === Some x}) : {u : unit | drawn_refusal (drawn_asked l x) (shots_of (words_from l 27Z)) = first_reason (figures_checks l)} =
  let q = drawn_asked l x in let w = words_from l 27Z in let s = shots_of w in figures_question_def l; ways_asked_def l; drawn_asked_def l x; is_other_def q; drawn_refusal_def q s; figures_checks_def l; ways_line_is l; shots_up w; numbers_split l; fourth_group_is l; amount_from l 27Z;
  let u1 = number_at l 15Z in let u2 = number_at l 16Z in let win = { from = u1; behind = u2 } in let other = number_at l 13Z = 2Z in first_asked_def l; other_asked_def l; making_asked_def l;
  windows_read (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z); window_is win; zone_is (number_at l 7Z); crowded_is l win;
  (if bad_ways x then () else begin Window_laws.same_ways_def l x; way_of_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z); from_to_def 0Z (number_at l 6Z) 2Z; all_crowded l x end);
  largest_stored_def (making_asked l); stored_are (largest_stored (making_asked l)) w; ends_are l; Value_spec.is_up_to_def 2_000_000_000Z (Some (number_at l 14Z)); Value_spec.is_up_to_def 2_000_000_000Z (Some (number_at l 20Z)); range_is (-2_000_000_000Z) (number_at l 14Z) 2_000_000_000Z; range_is (-2_000_000_000Z) (number_at l 20Z) 2_000_000_000Z;
  is_percent_def (first_asked l); is_percent_def (other_asked l); range_is 0Z (number_at l 12Z) 100Z; range_is 0Z (number_at l 18Z) 100Z; scale_is l 24Z;
  seven_reasons (Window_plain.windows_window (ways_line l) || (other && no_window u1 u2)) (no_zone (number_at l 7Z)) (Window_plain.windows_size (ways_line l) || 100_001Z <= number_at l 26Z || some_window_crowded l || (other && is_crowded l u1 u2)) (odd_moment w)
    (odd_stored (if number_at l 8Z = 2Z then 500_000_000Z else 1_000_000_000Z) w || odd_ends l || outside (-2_000_000_000Z) (number_at l 14Z) 2_000_000_000Z || outside (-2_000_000_000Z) (number_at l 20Z) 2_000_000_000Z)
    ((number_at l 11Z = 4Z && outside 0Z (number_at l 12Z) 100Z) || (number_at l 17Z = 4Z && outside 0Z (number_at l 18Z) 100Z)) (Figure_plain.odd_scale l 24Z)

(* {1 The answer} *)

(* The windows in front, and what stands behind them. *)
let rec (days_apart @ total) (ws : window list) (r : t option list) : {u : unit | let n = 2Z * amount_of ws in 0Z <= amount_of ws && front_of (joined (days_of ws) r) n === days_of ws && back_of (joined (days_of ws) r) n === r} =
  let d = days_of ws in days_of_def ws; amount_of_def ws; joined_def d r; let a = joined d r in let n = 2Z * amount_of ws in front_of_def a n; back_of_def a n;
  match ws with [] -> () | w :: rest -> days_apart rest r; let e = days_of rest in let b = Some w.behind :: e in joined_def b r; Window_laws.amount_of_up rest; let c = joined b r in front_of_def c (n - 1Z); back_of_def c (n - 1Z)
let (parts_are @ total) (ws : window list) (r : t option list) :
    {u : unit | let n = Some (amount_of ws) in let a = Some 0Z :: n :: joined (days_of ws) r in windows_part a === Some 0Z :: n :: days_of ws && figures_part a === r && back_of (windows_part a) 2Z === days_of ws} =
  let n = amount_of ws in let d = days_of ws in let b = Some n :: joined d r in let a = Some 0Z :: b in days_apart ws r; windows_part_def a; figures_part_def a; value_def a 1Z; out_def a 1Z; out_def b 0Z; let k = 2Z + 2Z * n in
  front_of_def a k; front_of_def b (k - 1Z); back_of_def a k; back_of_def b (k - 1Z); let e = Some n :: d in back_of_def (Some 0Z :: e) 2Z; back_of_def e 1Z; back_of_def d 0Z
(* The ceiling of the second statement for a choice of the definition. *)
let[@def] ceiling_of (q : choice) : ceiling = { given_as = q.how_of; double = q.limit_is; because = q.why_is }
let[@def] same_choice (l : word list) (q : choice) : bool = q.what_of = number_at l 11Z && q.p_of = number_at l 12Z && q.image_is = number_at l 21Z && q.value_is = number_at l 22Z && q.kept_is = number_at l 23Z && q.a_of = number_at l 24Z && q.b_of = number_at l 25Z
let (figure_line_is @ total) (l : word list) (q : {q : choice | same_choice l q}) (v : t option list) : {u : unit | line_for q v === figure_line l (ceiling_of q) (words_put v)} =
  same_choice_def l q; ceiling_of_def q; line_for_def q v; figure_line_def l (ceiling_of q) (words_put v); all_of_up v; copied_def l 11Z; copied_def l 12Z; copied_def l 21Z; copied_def l 22Z; copied_def l 23Z; copied_def l 24Z; copied_def l 25Z
let (other_line_is @ total) (l : word list) (v : t option list) : {u : unit | line_for (other_asked l) v === other_line l (words_put v)} =
  other_asked_def l; line_for_def (other_asked l) v; other_line_def l (words_put v); all_of_up v; copied_def l 17Z; copied_def l 18Z; copied_def l 19Z; copied_def l 20Z
let rec (each_told @ total) (l : {l : word list | let w = words_from l 27Z in are_triples w && not (odd_stored (most_of l) w)}) (m : {m : making | as_said l m}) (q : {q : choice | same_choice l q && fine_choice q})
    (ws : {ws : window list | not (some_crowded (number_at l 7Z) ws (shots_of (words_from l 27Z)))}) : {u : unit | each_right l (ceiling_of q) (days_of ws) (figures_for q m (number_at l 7Z) (shots_of (words_from l 27Z)) ws)} =
  let zone = number_at l 7Z in let w = words_from l 27Z in let s = shots_of w in some_crowded_def zone ws s; days_of_def ws; let r = figures_for q m zone s ws in figures_for_def q m zone s ws; each_right_def l (ceiling_of q) (days_of ws) r;
  match ws with
  | [] -> ()
  | win :: rest ->
    let v = made_in m zone win s in values_are l m win w; within_are l win w; figure_answers q v; figure_line_is l q v; each_told l m q rest; let later = figures_for q m zone s rest in let a = figure_for q v in joined_def a later;
    (match a with [ a1; a2; a3; a4; a5 ] -> joined_def [ a2; a3; a4; a5 ] later; joined_def [ a3; a4; a5 ] later; joined_def [ a4; a5 ] later; joined_def [ a5 ] later; joined_def [] later | _ -> ())
let (behind_told @ total) (l : {l : word list | figures_question l && first_reason (figures_checks l) = 0Z}) (x : {x : ways | ways_asked l === Some x}) : {u : unit | figures_behind l (days_of (windows_of x)) (drawn_figures (drawn_asked l x) (shots_of (words_from l 27Z)))} =
  let q = drawn_asked l x in let w = words_from l 27Z in let s = shots_of w in let ws = windows_of x in let zone = number_at l 7Z in let m = making_asked l in drawn_refused l x; drawn_refusal_def q s; drawn_is l x; figures_question_def l; drawn_asked_def l x; is_drawn_def q; is_other_def q; drawn_figures_def q s;
  let r = drawn_figures q s in figures_behind_def l (days_of ws) r; making_asked_def l; as_said_def l m; most_of_def l; largest_stored_def m; stored_are (most_of l) w; let f = first_asked l in let u = other_asked l in first_asked_def l; other_asked_def l; same_choice_def l f;
  limit_of_def f.how_of f.limit_is 0Z; limit_of_def u.how_of u.limit_is 0Z; Value_spec.is_up_to_def 2_000_000_000Z f.limit_is; Value_spec.is_up_to_def 2_000_000_000Z u.limit_is; is_limit_def (Above (number_at l 14Z)); is_limit_def (Above (number_at l 20Z)); is_limit_def Free; is_nought_def f.limit_is; is_nought_def u.limit_is;
  from_to_def 0Z f.how_of 2Z; is_choice_def u.how_of; from_to_def 0Z u.how_of 1Z;
  if number_at l 13Z = 2Z then begin
    let win = { from = number_at l 15Z; behind = number_at l 16Z } in let v = made_in m zone win s in values_are l m win w; within_are l win w; fine_choice_def u; choice_said 0Z; is_factor_def 2Z; is_factor_def 1Z; from_to_def 1Z 2Z 100_000Z; from_to_def 1Z 1Z 100_000Z; from_to_def 2Z u.what_of 4Z; from_to_def 0Z u.what_of 4Z;
    figure_answers u v; figure_limits u v; other_line_is l v; let a = figure_for u v in other_is_fine f a; let q2 = above_other f a in above_other_def f a; same_choice_def l q2; ceiling_of_def q2; each_told l m q2 ws; let later = figures_for q2 m zone s ws in joined_def a later;
    (match a with [ a1; a2; a3; a4; a5 ] -> joined_def [ a2; a3; a4; a5 ] later; joined_def [ a3; a4; a5 ] later; joined_def [ a4; a5 ] later; joined_def [ a5 ] later; joined_def [] later | _ -> ())
  end
  else begin fine_choice_def f; ceiling_of_def f; each_told l m f ws end
let (figures_told @ total) (l : word list) : {u : unit | figures_right l (drawn_reply l)} =
  let a = drawn_reply l in figures_right_def l a; drawn_reply_def l; drawn_read_is l; ends_right_def (figures_question l) (figures_checks l) (figures_say l a) a; alone_told 2Z;
  match drawn_read l, ways_asked l with
  | Some r, Some x ->
    let q = drawn_asked l x in let s = shots_of (words_from l 27Z) in drawn_refused l x; let why = drawn_refusal q s in alone_told why;
    if why <> 0Z then () else begin
      drawn_refusal_def q s; drawn_asked_def l x; ways_asked_def l; behind_told l x; let ws = windows_of x in let r = drawn_figures q s in begins_told (Some (amount_of ws) :: joined (days_of ws) r); parts_are ws r; figures_say_def l a; ways_line_is l; zone_is (number_at l 7Z);
      windows_right_there (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) end
  | _ -> ()

(* {1 No other answer} *)

let rec (joined_back @ total) (a : t option list) (n : t) : {u : unit | a === joined (front_of a n) (back_of a n)} =
  let f = front_of a n in let b = back_of a n in front_of_def a n; back_of_def a n; joined_def f b; if n <= 0Z then () else match a with [] -> () | _ :: rest -> joined_back rest (n - 1Z)
let (front_two @ total) (a : t option list) (k : t) : {u : unit | let f = front_of a k in size f <= 1Z || (2Z <= k && value a 1Z = value f 1Z)} =
  let f = front_of a k in front_of_def a k; size_def f; value_def a 1Z; value_def f 1Z; out_def a 1Z; out_def f 1Z; if k <= 0Z then () else match a with [] -> () | _ :: r -> let g = front_of r (k - 1Z) in front_of_def r (k - 1Z); out_def r 0Z; out_def g 0Z; size_def g; size_def []
(* Two answers whose parts with the windows are right for one line begin alike, and are equal when what stands behind is. *)
let (same_windows @ total) (l : {l : word list | Window_plain.windows_question l && not (Window_plain.windows_window l) && not (no_zone (number_at l 7Z)) && not (Window_plain.windows_size l)})
    (a : {a : t option list | Window_plain.windows_right l (windows_part a)}) (b : {b : t option list | Window_plain.windows_right l (windows_part b)}) :
    {u : unit | windows_part a === windows_part b && (not (figures_part a === figures_part b) || a === b)} =
  let f = windows_part a in let g = windows_part b in Window_laws.windows_one l f g; Window_plain.windows_right_def l f; let r = [ { code = 11Z; holds_ = Window_plain.windows_window l }; { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = Window_plain.windows_size l } ] in
  ends_right_def (Window_plain.windows_question l) r (Window_plain.windows_say l f) f; first_reason_def r; first_reason_def [ { code = 12Z; holds_ = no_zone (number_at l 7Z) }; { code = 13Z; holds_ = Window_plain.windows_size l } ]; first_reason_def [ { code = 13Z; holds_ = Window_plain.windows_size l } ]; first_reason_def [];
  Window_plain.windows_say_def l f; gives_def f 1Z (value f 1Z); out_def f 1Z; size_def f; (match f with [] -> () | _ :: r -> out_def r 0Z; size_def r; (match r with [] -> () | _ :: r -> values_up r));
  windows_part_def a; windows_part_def b; figures_part_def a; figures_part_def b; let ka = 2Z + 2Z * value a 1Z in let kb = 2Z + 2Z * value b 1Z in front_two a ka; front_two b kb; joined_back a ka; joined_back b kb
let rec (each_one @ total) (l : word list) (x : ceiling) (days : t option list) (r : {r : t option list | each_right l x days r}) (s : {s : t option list | each_right l x days s}) : {u : unit | r === s} =
  each_right_def l x days r; each_right_def l x days s;
  match days with
  | Some from :: Some behind :: more ->
    (match r, s with
     | v :: why :: images :: known :: kept :: later, v' :: why' :: images' :: known' :: kept' :: later' ->
       Figure_laws.figure_one (figure_line l x (window_values l from behind (words_from l 27Z))) [ Some 0Z; v; why; images; known; kept ] [ Some 0Z; v'; why'; images'; known'; kept' ]; each_one l x more later later'
     | _ -> ())
  | _ -> ()
let (behind_one @ total) (l : word list) (days : t option list) (r : {r : t option list | figures_behind l days r}) (s : {s : t option list | figures_behind l days s}) : {u : unit | r === s} =
  figures_behind_def l days r; figures_behind_def l days s;
  if number_at l 13Z = 2Z then
    (match r, s with
     | v :: why :: images :: known :: kept :: later, v' :: why' :: images' :: known' :: kept' :: later' ->
       Figure_laws.figure_one (other_line l (window_values l (number_at l 15Z) (number_at l 16Z) (words_from l 27Z))) [ Some 0Z; v; why; images; known; kept ] [ Some 0Z; v'; why'; images'; known'; kept' ];
       each_one l { given_as = 2Z; double = v; because = (match why with Some why -> why | None -> 0Z) } days later later'
     | _ -> ())
  else each_one l { given_as = number_at l 13Z; double = Some (number_at l 14Z); because = 0Z } days r s
let (figures_one @ total) (l : word list) (a : {a : t option list | figures_right l a}) (b : {b : t option list | figures_right l b}) : {u : unit | a === b} =
  figures_right_def l a; figures_right_def l b;
  ends_one (figures_question l) (figures_checks l) a b (figures_say l a) (figures_say l b) (fun _ ->
    figures_say_def l a; figures_say_def l b; figures_question_def l; figures_checks_def l; ways_line_is l; windows_places (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z);
    first_reason_def (figures_checks l); (match figures_checks l with _ :: r -> first_reason_def r; (match r with _ :: r -> first_reason_def r | [] -> ()) | [] -> ());
    same_windows (ways_line l) a b; behind_one l (back_of (windows_part a) 2Z) (figures_part a) (figures_part b))
