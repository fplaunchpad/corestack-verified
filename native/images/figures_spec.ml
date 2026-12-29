(* Section 6b of rule_1.md: from the stored numbers of the images to a figure for each window. Definition. It is made of the questions about windows, about the
   value of one image and about a figure: for each window the words of the question about a figure are put together, and its answer is handed on.

   A question is [10 way p q r s how zone  step c d what p how limit  from to what p how limit  no_image no_value none_kept a b n] and [n] images, each its time
   and two stored numbers. The second group of six is that of the window whose figure is the limit. What is not used is 0, and the second number of an image that
   has one only is M. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec

(* {1 The images} *)

type shot = { at : t; one_ : t option; two_ : t option }
let[@def] rec are_shots (l : word list) : bool = match l with [] -> true | Word (Some _) :: Word _ :: Word _ :: rest -> are_shots rest | _ -> false
let[@def] rec shots_of (l : word list) : shot list = match l with Word (Some at) :: Word one_ :: Word two_ :: rest -> { at; one_; two_ } :: shots_of rest | _ -> []
let[@def] rec shots_many (l : shot list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + shots_many rest

(* What is done to each image: [step_] is 0 for nothing, 1 for a difference, whose choice is [c_], 2 for a speed, and 3 for valid from [c_] to [d_]. *)
type making = { step_ : t; c_ : t; d_ : t }
let[@def] is_making (m : making) : bool =
  if m.step_ = 1Z then is_choice m.c_ && m.d_ = 0Z else if m.step_ = 3Z then true else (m.step_ = 0Z || m.step_ = 2Z) && m.c_ = 0Z && m.d_ = 0Z
let[@def] made (m : making) (x : t option) (y : t option) : t option =
  if m.step_ = 1Z then Value_spec.difference m.c_ x y else if m.step_ = 2Z then Value_spec.speed x y else if m.step_ = 3Z then Value_spec.valid m.c_ m.d_ x else x
(* An image that has one number has the mark in the place of the second. *)
let[@def] rec single (l : shot list) : bool = match l with [] -> true | x :: rest -> (match x.two_ with None -> single rest | Some _ -> false)
let[@def] fits (m : making) (l : shot list) : bool = m.step_ = 1Z || m.step_ = 2Z || single l
(* The values of the images of a window. *)
let[@def] rec made_in (m : making) (zone : t) (w : window) (l : shot list) : t option list =
  match l with [] -> [] | x :: rest -> if is_in zone w x.at then made m x.one_ x.two_ :: made_in m zone w rest else made_in m zone w rest

(* {1 The question about one window} *)

type choice = { what_of : t; p_of : t; how_of : t; limit_is : t option; why_is : t; image_is : t; value_is : t; kept_is : t; a_of : t; b_of : t }
let[@def] rec words_put (l : t option list) : word list = match l with [] -> [] | v :: rest -> Word v :: words_put rest
let[@def] line_for (q : choice) (l : t option list) : word list =
  Word (Some 3Z) :: Word (Some q.what_of) :: Word (Some q.p_of) :: Word (Some q.how_of) :: Word q.limit_is :: Word (Some q.why_is) :: Word (Some q.image_is) :: Word (Some q.value_is) :: Word (Some q.kept_is)
  :: Word (Some q.a_of) :: Word (Some q.b_of) :: Word (Some (all_of l)) :: words_put l
let[@def] behind_first (a : t option list) : t option list = match a with _ :: rest -> rest | [] -> []
let[@def] rec joined (a : t option list) (b : t option list) : t option list = match a with [] -> b | v :: rest -> v :: joined rest b
let[@def] figure_for (q : choice) (l : t option list) : t option list = behind_first (figure_reply (line_for q l))

(* {1 The question} *)

(* [asked_.how_of] is 0 for no limit, 1 for a limit, and 2 for the figure of the window [frame], which is asked for with [up] and given twice. *)
type drawn = { ways_of : ways; zone_of : t; making : making; asked_ : choice; frame : window; up : choice }
let[@def] is_other (q : drawn) : bool = q.asked_.how_of = 2Z
let[@def] is_nought (v : t option) : bool = match v with Some v -> v = 0Z | None -> false
let[@def] is_drawn (q : drawn) : bool =
  let x = q.asked_ in let u = q.up in
  is_making q.making && from_to 0Z x.what_of 4Z && from_to 0Z x.how_of 2Z && (x.how_of = 1Z || is_nought x.limit_is) && is_choice x.image_is && is_choice x.value_is && is_choice x.kept_is
  && (if x.how_of = 2Z then from_to 2Z u.what_of 4Z && is_choice u.how_of && (u.how_of = 1Z || is_nought u.limit_is)
      else q.frame.from = 0Z && q.frame.behind = 0Z && u.what_of = 0Z && u.p_of = 0Z && u.how_of = 0Z && is_nought u.limit_is)

(* The words by groups: the windows, what is done and asked, the other window, and the rest. *)
type first_group = { way_ : t; p_ : t; q_ : t; r_ : t; s_ : t; end_ : t; zone_ : t; later : word list }
let[@def] first_of (l : word list) : first_group option =
  match l with
  | _ :: Word (Some way_) :: Word (Some p_) :: Word (Some q_) :: Word (Some r_) :: Word (Some s_) :: Word (Some end_) :: Word (Some zone_) :: later -> Some { way_; p_; q_; r_; s_; end_; zone_; later }
  | _ -> None
type second_group = { does : making; what_ : t; p_what : t; how_ : t; limit_ : t; later_two : word list }
let[@def] second_of (l : word list) : second_group option =
  match l with
  | Word (Some step_) :: Word (Some c_) :: Word (Some d_) :: Word (Some what_) :: Word (Some p_what) :: Word (Some how_) :: Word (Some limit_) :: later_two -> Some { does = { step_; c_; d_ }; what_; p_what; how_; limit_; later_two }
  | _ -> None
type third_group = { other : window; what_up : t; p_up : t; how_up : t; limit_up : t; later_three : word list }
let[@def] third_of (l : word list) : third_group option =
  match l with
  | Word (Some from) :: Word (Some behind) :: Word (Some what_up) :: Word (Some p_up) :: Word (Some how_up) :: Word (Some limit_up) :: later_three -> Some { other = { from; behind }; what_up; p_up; how_up; limit_up; later_three }
  | _ -> None
type fourth_group = { image_ : t; value_none : t; kept_ : t; a_ : t; b_ : t; count_ : t; images_ : word list }
let[@def] fourth_of (l : word list) : fourth_group option =
  match l with
  | Word (Some image_) :: Word (Some value_none) :: Word (Some kept_) :: Word (Some a_) :: Word (Some b_) :: Word (Some count_) :: images_ -> Some { image_; value_none; kept_; a_; b_; count_; images_ }
  | _ -> None
type drawn_reading = { drawn : drawn; shots : shot list }
let[@def] drawn_of (g : first_group) (ways_of : ways) (h : second_group) (o : third_group) (e : fourth_group) : drawn =
  { ways_of; zone_of = g.zone_; making = h.does; frame = o.other;
    asked_ = { what_of = h.what_; p_of = h.p_what; how_of = h.how_; limit_is = Some h.limit_; why_is = 0Z; image_is = e.image_; value_is = e.value_none; kept_is = e.kept_; a_of = e.a_; b_of = e.b_ };
    up = { what_of = o.what_up; p_of = o.p_up; how_of = o.how_up; limit_is = Some o.limit_up; why_is = 0Z; image_is = 0Z; value_is = 0Z; kept_is = 0Z; a_of = 2Z; b_of = 1Z } }
let[@def] drawn_read (l : word list) : drawn_reading option =
  match first_of l with
  | None -> None
  | Some g ->
    (match way_of g.way_ g.p_ g.q_ g.r_ g.s_ g.end_ with
     | None -> None
     | Some x ->
       (match second_of g.later with
        | None -> None
        | Some h ->
          (match third_of h.later_two with
           | None -> None
           | Some o ->
             (match fourth_of o.later_three with
              | None -> None
              | Some e -> let drawn = drawn_of g x h o e in let shots = shots_of e.images_ in if is_drawn drawn && are_shots e.images_ && shots_many shots = e.count_ && fits h.does shots then Some { drawn; shots } else None))))

(* {1 Refusals}  Reasons: 11 Window, 12 Zone, 13 Size, 14 Time, 15 Value, 16 Percent, 17 Scale. *)

let[@def] rec shots_in (zone : t) (w : window) (l : shot list) : t = match l with [] -> 0Z | x :: rest -> (if is_in zone w x.at then 1Z else 0Z) + shots_in zone w rest
let[@def] rec some_crowded (zone : t) (ws : window list) (l : shot list) : bool = match ws with [] -> false | w :: rest -> 10_000Z < shots_in zone w l || some_crowded zone rest l
let[@def] rec times_fine (l : shot list) : bool = match l with [] -> true | x :: rest -> is_time x.at && times_fine rest
let[@def] largest_stored (m : making) : t = if m.step_ = 2Z then 500_000_000Z else 1_000_000_000Z
let[@def] rec stored_fine (most : t) (l : shot list) : bool = match l with [] -> true | x :: rest -> Value_spec.is_up_to most x.one_ && Value_spec.is_up_to most x.two_ && stored_fine most rest
let[@def] ends_fine (m : making) : bool = m.step_ <> 3Z || (from_to (-1_000_000_000Z) m.c_ 1_000_000_000Z && from_to (-1_000_000_000Z) m.d_ 1_000_000_000Z && m.c_ <= m.d_)
let[@def] is_percent (q : choice) : bool = q.what_of <> 4Z || from_to 0Z q.p_of 100Z
let[@def] drawn_refusal (q : drawn) (l : shot list) : t =
  if bad_ways q.ways_of || (is_other q && not (is_window q.frame)) then 11Z
  else if not (is_zone q.zone_of) then 12Z
  else if bad_number q.ways_of || 100_000Z < shots_many l || some_crowded q.zone_of (windows_of q.ways_of) l || (is_other q && 10_000Z < shots_in q.zone_of q.frame l) then 13Z
  else if not (times_fine l) then 14Z
  else if not (stored_fine (largest_stored q.making) l && ends_fine q.making && Value_spec.is_up_to 2_000_000_000Z q.asked_.limit_is && Value_spec.is_up_to 2_000_000_000Z q.up.limit_is) then 15Z
  else if not (is_percent q.asked_ && is_percent q.up) then 16Z
  else if not (is_factor q.asked_.a_of && is_factor q.asked_.b_of) then 17Z
  else 0Z

(* {1 The answer}  The windows, the five values of the other window if there is one, and then five for each window. *)

let[@def] rec figures_for (q : choice) (m : making) (zone : t) (l : shot list) (ws : window list) : t option list = match ws with [] -> [] | w :: rest -> joined (figure_for q (made_in m zone w l)) (figures_for q m zone l rest)
(* What is asked for when the figure [a] of the other window is the limit. *)
let[@def] above_other (q : choice) (a : t option list) : choice =
  match a with
  | v :: Some why :: _ -> { what_of = q.what_of; p_of = q.p_of; how_of = 2Z; limit_is = v; why_is = why; image_is = q.image_is; value_is = q.value_is; kept_is = q.kept_is; a_of = q.a_of; b_of = q.b_of }
  | _ -> q
let[@def] drawn_figures (q : drawn) (l : shot list) : t option list =
  let ws = windows_of q.ways_of in
  if is_other q then (let a = figure_for q.up (made_in q.making q.zone_of q.frame l) in joined a (figures_for (above_other q.asked_ a) q.making q.zone_of l ws)) else figures_for q.asked_ q.making q.zone_of l ws
let[@def] drawn_reply (l : word list) : t option list =
  match drawn_read l with
  | None -> refuse 2Z
  | Some r ->
    let q = r.drawn in let why = drawn_refusal q r.shots in
    if why <> 0Z then refuse why else let ws = windows_of q.ways_of in Some 0Z :: Some (amount_of ws) :: joined (days_of ws) (drawn_figures q r.shots)
