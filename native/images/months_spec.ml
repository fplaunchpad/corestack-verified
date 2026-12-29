(* Section 6b of rule_1.md: from the stored numbers of the images to the months of each pixel of a cell, and to the mean of the cell. Definition.

   A question is [11 way p q r s how  step lo hi by what least a b  a b m n], then the first day and the span of each of the [n] images, and then for each of the [m]
   pixels its weight and [n] stored numbers. The second scale is that of the cell. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Month_spec

(* {1 The images and the pixels} *)

type date = { begins : t; lasts : t }
type dates_read = { dates : date list; behind_dates : word list }
(* The first [n] pairs of words are dates. *)
let[@def] rec dates_of (n : t) (l : word list) : dates_read option =
  if n <= 0Z then Some { dates = []; behind_dates = l }
  else match l with Word (Some begins) :: Word (Some lasts) :: rest -> (match dates_of (n - 1Z) rest with Some r -> Some { dates = { begins; lasts } :: r.dates; behind_dates = r.behind_dates } | None -> None) | _ -> None
[@@decreases if n < 0Z then 0Z else n]
(* The words of a pixel as the images of the question about a month: one stored number for each date. [low] and [high] are the ends of what is valid. *)
type validity = { looked_at : bool; low : t; high : t }
let[@def] taken_as (x : validity) (v : t option) : t option = if x.looked_at then Value_spec.valid x.low x.high v else v
type series_read = { sums_ : sum list; stored : t option list; behind_series : word list }
let[@def] rec series_of (x : validity) (d : date list) (l : word list) : series_read option =
  match d with
  | [] -> Some { sums_ = []; stored = []; behind_series = l }
  | e :: more ->
    (match l with
     | Word v :: rest -> (match series_of x more rest with Some r -> Some { sums_ = { first_ = e.begins; value_ = taken_as x v; span = e.lasts } :: r.sums_; stored = v :: r.stored; behind_series = r.behind_series } | None -> None)
     | _ -> None)
type pixel = { weight_ : t; sums : sum list; numbers : t option list }
let[@def] rec pixels_of (x : validity) (d : date list) (m : t) (l : word list) : pixel list option =
  if m <= 0Z then (match l with [] -> Some [] | _ -> None)
  else
    match l with
    | Word (Some weight_) :: rest ->
      (match series_of x d rest with
       | Some r -> (match pixels_of x d (m - 1Z) r.behind_series with Some p -> Some ({ weight_; sums = r.sums_; numbers = r.stored } :: p) | None -> None)
       | None -> None)
    | _ -> None
[@@decreases if m < 0Z then 0Z else m]

(* {1 The question} *)

(* The words by groups: the windows, the month, and the cell. *)
type ways_group = { way_ : t; p_ : t; q_ : t; r_ : t; s_ : t; end_ : t; later : word list }
let[@def] ways_first (l : word list) : ways_group option =
  match l with _ :: Word (Some way_) :: Word (Some p_) :: Word (Some q_) :: Word (Some r_) :: Word (Some s_) :: Word (Some end_) :: later -> Some { way_; p_; q_; r_; s_; end_; later } | _ -> None
type month_group = { step_ : t; low_ : t; high_ : t; by_ : t; what_by : t; least_ : t; a_month : t; b_month : t; later_two : word list }
let[@def] month_second (l : word list) : month_group option =
  match l with
  | Word (Some step_) :: Word (Some low_) :: Word (Some high_) :: Word (Some by_) :: Word (Some what_by) :: Word (Some least_) :: Word (Some a_month) :: Word (Some b_month) :: later_two -> Some { step_; low_; high_; by_; what_by; least_; a_month; b_month; later_two }
  | _ -> None
type cell_group = { a_cell : t; b_cell : t; pixels_ : t; images_ : t; later_three : word list }
let[@def] cell_third (l : word list) : cell_group option =
  match l with Word (Some a_cell) :: Word (Some b_cell) :: Word (Some pixels_) :: Word (Some images_) :: later_three -> Some { a_cell; b_cell; pixels_; images_; later_three } | _ -> None
let[@def] is_month_group (g : month_group) : bool = is_choice g.step_ && is_choice g.by_ && is_choice g.what_by && (g.step_ = 1Z || (g.low_ = 0Z && g.high_ = 0Z))

type cell_asked = { ways_in : ways; month_in : month_group; cell_in : cell_group }
type cell_reading = { cell_asked : cell_asked; days_in : date list; pixels : pixel list }
let[@def] validity_of (g : month_group) : validity = { looked_at = g.step_ = 1Z; low = g.low_; high = g.high_ }
let[@def] cell_read (l : word list) : cell_reading option =
  match ways_first l with
  | None -> None
  | Some g ->
    (match way_of g.way_ g.p_ g.q_ g.r_ g.s_ g.end_ with
     | None -> None
     | Some ways_in ->
       (match month_second g.later with
        | None -> None
        | Some month_in ->
          (match cell_third month_in.later_two with
           | None -> None
           | Some cell_in ->
             if not (is_month_group month_in && 0Z <= cell_in.pixels_ && 0Z <= cell_in.images_) then None
             else
               (match dates_of cell_in.images_ cell_in.later_three with
                | None -> None
                | Some r ->
                  (match pixels_of (validity_of month_in) r.dates cell_in.pixels_ r.behind_dates with
                   | None -> None
                   | Some pixels -> Some { cell_asked = { ways_in; month_in; cell_in }; days_in = r.dates; pixels })))))

(* {1 Refusals}  Reasons: 11 Window, 13 Size, 19 Image, 15 Value, 20 Least, 17 Scale, 31 Weight. *)

let[@def] rec dates_fine (l : date list) : bool =
  match l with [] -> true | x :: rest -> is_day x.begins && from_to 1Z x.lasts 8Z && (match rest with [] -> true | y :: _ -> x.begins + x.lasts <= y.begins) && dates_fine rest
let[@def] rec numbers_fine (l : t option list) : bool = match l with [] -> true | v :: rest -> Value_spec.is_up_to 1_000_000Z v && numbers_fine rest
let[@def] rec pixels_fine (l : pixel list) : bool = match l with [] -> true | x :: rest -> numbers_fine x.numbers && pixels_fine rest
let[@def] rec weights_fine (l : pixel list) : bool = match l with [] -> true | x :: rest -> from_to 1Z x.weight_ 1_000_000_000_000Z && weights_fine rest
let[@def] validity_fine (x : validity) : bool = from_to (-1_000_000_000Z) x.low 1_000_000_000Z && from_to (-1_000_000_000Z) x.high 1_000_000_000Z && x.low <= x.high
let[@def] cell_refusal (q : cell_asked) (d : date list) (p : pixel list) : t =
  let g = q.month_in in let c = q.cell_in in
  if bad_ways q.ways_in then 11Z
  else if bad_number q.ways_in || 1_000Z < c.images_ || not (from_to 1Z c.pixels_ 1_000Z) then 13Z
  else if not (dates_fine d) then 19Z
  else if not (pixels_fine p && validity_fine (validity_of g)) then 15Z
  else if not (from_to 1Z g.least_ 366Z) then 20Z
  else if not (is_factor g.a_month && is_factor g.b_month && is_factor c.a_cell && is_factor c.b_cell) then 17Z
  else if not (weights_fine p) then 31Z
  else 0Z

(* {1 The answer} *)

(* What is asked about one pixel in one window. *)
let[@def] asked_of (g : month_group) (w : window) : month_asked = { ways = One w; by = g.by_; what_ = g.what_by; least = g.least_; a_ = g.a_month; b_ = g.b_month }
(* The sum of two quotients. When they are over the same number it stays. *)
let[@def] plus (e : exact) (f : exact) : exact = if e.under = f.under then { over_ = e.over_ + f.over_; under = e.under } else { over_ = e.over_ * f.under + f.over_ * e.under; under = e.under * f.under }
(* Over the pixels that have a figure: how many they are, their weights, and the sum of weight times the exact figure, before its scale and its rounding. *)
type gathered = { number_of : t; weighed : t; product : exact }
let[@def] rec gathered_in (g : month_group) (w : window) (l : pixel list) : gathered =
  match l with
  | [] -> { number_of = 0Z; weighed = 0Z; product = { over_ = 0Z; under = 1Z } }
  | x :: rest ->
    let r = gathered_in g w rest in let f = found_in g.by_ w x.sums in
    if month_reason g.by_ g.least_ f = 0Z then (let e = month_figure g.by_ g.what_by f in { number_of = r.number_of + 1Z; weighed = r.weighed + x.weight_; product = plus { over_ = x.weight_ * e.over_; under = e.under } r.product }) else r
let[@def] cell_values (c : cell_group) (g : gathered) : t option list =
  [ (if g.number_of = 0Z then None else Some (nearest (g.product.over_ * c.a_cell) (g.product.under * (g.weighed * c.b_cell)))); Some (if g.number_of = 0Z then 1Z else 0Z); Some g.number_of; Some g.weighed ]
(* The four values of each pixel, and then [r]. *)
let[@def] rec each_pixel (g : month_group) (w : window) (l : pixel list) (r : t option list) : t option list =
  match l with [] -> r | x :: rest -> (match month_answer (asked_of g w) x.sums with [ v; why; n; days ] -> v :: why :: n :: days :: each_pixel g w rest r | _ -> [])
let[@def] rec cells_for (q : cell_asked) (l : pixel list) (ws : window list) : t option list =
  match ws with
  | [] -> []
  | w :: rest -> (match cell_values q.cell_in (gathered_in q.month_in w l) with [ v; why; n; weighed ] -> v :: why :: n :: weighed :: each_pixel q.month_in w l (cells_for q l rest) | _ -> [])
let[@def] cell_reply (l : word list) : t option list =
  match cell_read l with
  | None -> refuse 2Z
  | Some r ->
    let q = r.cell_asked in let why = cell_refusal q r.days_in r.pixels in
    if why <> 0Z then refuse why else let ws = windows_of q.ways_in in Some 0Z :: Some (amount_of ws) :: Figures_spec.joined (days_of ws) (cells_for q r.pixels ws)
