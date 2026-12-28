(* The windows of a season: each one, the labels and drought weeks, and how many windows have a cause, as plain.ml says them of the line. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws

(* {1 One window}  The numbers of the windows from week [w] on are [ws]. *)

let[@def] from_week (l : t list) (w : t) (ws : window list) : bool = 19Z <= w && w <= 41Z && how_many ws = 41Z - w && spelled l (place w 0Z) ws && flags_right ws && values_right ws
(* The onset and the level of the area sown are those of the line. *)
let[@def] is_season (l : t list) (onset : t) (area : t) : bool = 19Z <= onset && onset <= 43Z && number_at l 1Z = onset && area = sowing l

let (sowing_is @ total) (l : t list) : {u : unit | not (is_area (number_at l 3Z)) || sown_level (number_at l 3Z) (number_at l 4Z) = sowing l} =
  is_area_def (number_at l 3Z); sown_level_def (number_at l 3Z) (number_at l 4Z); sowing_def l
let (sowing_range @ total) (l : t list) : {u : unit | 0Z <= sowing l && sowing l <= 2Z} = sowing_def l

let[@def] traits_from (c : cause) : traits = { t_class = c.cls; t_dry = c.is_dry; t_scanty = c.is_scanty; t_low = c.is_low; t_vci = c.of_vci; t_mai = c.of_mai; t_sown = c.of_sown }
let[@def] is_good (c : cause) : bool =
  1Z <= c.cls && c.cls <= 3Z && 0Z <= c.is_dry && c.is_dry <= 1Z && 0Z <= c.is_scanty && c.is_scanty <= 1Z && 0Z <= c.is_low && c.is_low <= 1Z && 1Z <= c.is_dry + c.is_scanty + c.is_low
  && 0Z <= c.of_vci && c.of_vci <= 2Z && 0Z <= c.of_mai && c.of_mai <= 2Z && 0Z <= c.of_sown && c.of_sown <= 2Z

let (window_is @ total) (l : t list) (onset : t) (area : {a : t | is_season l onset a}) (w : t) (x : window) (rest : {r : window list | from_week l w (x :: r)}) :
    {u : unit | is_counted l w === counts onset w x && traits_of_window l w === traits_from (cause_of area x) && grade l w = (cause_of area x).cls && 1Z <= grade l w && grade l w <= 3Z
      && (w <= 40Z && from_week l (w + 1Z) rest) && (not (is_counted l w) || is_good (cause_of area x)) && class_of_window onset area w x = (if is_counted l w then grade l w else 0Z)} =
  from_week_def l w (x :: rest); from_week_def l (w + 1Z) rest; is_season_def l onset area; how_many_def (x :: rest); how_many_up rest; spelled_def l (place w 0Z) (x :: rest); flags_right_def (x :: rest); values_right_def (x :: rest);
  choice_def x.dry; choice_def x.scanty; window_right_def x; place_def w 0Z; place_def w 1Z; place_def w 2Z; place_def w 3Z; place_def w 4Z; place_def (w + 1Z) 0Z;
  of_window_def l w 0Z; of_window_def l w 1Z; of_window_def l w 2Z; of_window_def l w 3Z; of_window_def l w 4Z;
  let c = cause_of area x in cause_of_def area x; spi_is_low_def x.spi; vci_level_def x.vci; mai_level_def x.mai; one_if_def true; one_if_def false; class_of_levels_def (vci_level x.vci) (mai_level x.mai) area; sowing_range l;
  rain_is_low_def l w; green_def l w; moist_def l w; grade_def l w; is_counted_def l w; counts_def onset w x; traits_of_window_def l w; traits_from_def c; is_good_def c; class_of_window_def onset area w x

(* {1 Labels and drought weeks} *)

let rec (class_at_is @ total) (l : t list) (onset : t) (area : {a : t | is_season l onset a}) (w : t) (ws : {r : window list | from_week l w r}) (at : t) :
    {u : unit | let c = class_at onset area w ws at in
      0Z <= c && c <= 3Z && (if at < w then c = 0Z else agree (1Z <= c) (hits l 1Z at) && agree (2Z <= c) (hits l 2Z at) && agree (3Z <= c) (hits l 3Z at))} =
  class_at_def onset area w ws at; from_week_def l w ws; how_many_def ws; hits_def l 1Z at; hits_def l 2Z at; hits_def l 3Z at; is_counted_def l at;
  match ws with [] -> () | x :: rest -> window_is l onset area w x rest; class_at_is l onset area (w + 1Z) rest at
let (label_is @ total) (l : t list) (onset : t) (area : {a : t | is_season l onset a}) (ws : {r : window list | from_week l 19Z r}) (w : t) :
    {u : unit | label_says l w (label onset area ws w) && agree (2Z <= label onset area ws w) (is_hit l 2Z w)} =
  let c0 = class_at onset area 19Z ws w in let c1 = class_at onset area 19Z ws (w - 1Z) in let c2 = class_at onset area 19Z ws (w - 2Z) in let c3 = class_at onset area 19Z ws (w - 3Z) in
  label_def onset area ws w; label_says_def l w (label onset area ws w); is_hit_def l 1Z w; is_hit_def l 2Z w; is_hit_def l 3Z w;
  larger_def c3 c2; larger_def c1 c0; larger_def (larger c3 c2) (larger c1 c0);
  let one (at : t) : {u : unit | let c = class_at onset area 19Z ws at in 0Z <= c && c <= 3Z && agree (1Z <= c) (hits l 1Z at) && agree (2Z <= c) (hits l 2Z at) && agree (3Z <= c) (hits l 3Z at)} =
    class_at_is l onset area 19Z ws at; hits_def l 1Z at; hits_def l 2Z at; hits_def l 3Z at; is_counted_def l at in
  one w; one (w - 1Z); one (w - 2Z); one (w - 3Z)
let rec (drought_weeks_are @ total) (l : t list) (onset : t) (area : {a : t | is_season l onset a}) (ws : {r : window list | from_week l 19Z r}) (w : t) :
    {u : unit | drought_weeks onset area ws w = weeks_hit l w} =
  drought_weeks_def onset area ws w; weeks_hit_def l w; one_if_def true; one_if_def false; label_is l onset area ws w;
  if w <= 43Z then drought_weeks_are l onset area ws (w + 1Z) else ()
[@@decreases if w <= 43Z then 44Z - w else 0Z]
(* The labels stand in the answer from place 3 on, and [onto] behind them. *)
let rec (labels_are @ total) (l : t list) (onset : t) (area : {a : t | is_season l onset a}) (ws : {r : window list | from_week l 19Z r}) (a : t list) (onto : t list) (w : {w : t | 19Z <= w && w <= 44Z && rest_at a (w - 16Z) === put_before (labels onset area ws w) onto}) :
    {u : unit | labels_say l a w && rest_at a 28Z === onto} =
  let k = labels onset area ws w in
  labels_def onset area ws w; put_before_def k onto; labels_say_def l a w; step a (w - 16Z); label_is l onset area ws w;
  if w <= 43Z then labels_are l onset area ws a onto (w + 1Z) else ()
[@@decreases 44Z - w]

(* {1 How many windows have a cause} *)

let[@def] second_of (kind : kind) : bool = match kind with Heavy -> false | Mild -> true
let[@def] rec all_good (l : cause list) : bool = match l with [] -> true | c :: rest -> is_good c && all_good rest
let (alike_is @ total) (c : cause) (d : cause) : {u : unit | alike (traits_from c) (traits_from d) === same_cause c d} = alike_def (traits_from c) (traits_from d); same_cause_def c d; traits_from_def c; traits_from_def d
let rec (causes_are @ total) (l : t list) (onset : t) (area : {a : t | is_season l onset a}) (kind : kind) (w : t) (ws : {r : window list | from_week l w r}) (c : cause) :
    {u : unit | let all = causes kind onset area w ws in let second = second_of kind in
      times c all = windows_with l second (traits_from c) w && size all = windows_listed l second w && all_good all && 0Z <= times c all && 0Z <= size all} =
  let all = causes kind onset area w ws in let second = second_of kind in
  causes_def kind onset area w ws; from_week_def l w ws; how_many_def ws; times_def c all; size_def all; all_good_def all; windows_with_def l second (traits_from c) w; windows_listed_def l second w; second_of_def kind;
  one_if_def true; one_if_def false;
  match ws with
  | [] -> ()
  | x :: rest ->
    let d = cause_of area x in
    window_is l onset area w x rest; belongs_def l second w; of_kind_def kind d.cls; alike_is c d; causes_are l onset area kind (w + 1Z) rest c
