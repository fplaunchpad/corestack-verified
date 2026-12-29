(* Section 6b of rule_1.md a second time: from the stored numbers of the images to the months of the pixels of a cell and to its mean. What is right for a pixel is said
   by the second statement about a month, for a line whose words are put together here.

   Places: 1 way, 2 to 5 its numbers, 6 how windows end. 7 step, 8 lo, 9 hi. 10 by, 11 what, 12 least, 13 a, 14 b. 15 and 16 the scale of the cell. 17 how many pixels, 18
   how many images. From place 19 on the first day and the span of each image, and behind them for each pixel its weight and one stored number for each image. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Figures_plain

(* {1 The lines about windows and months} *)

let[@def] zoneless_line (l : word list) : word list = [ Word (Some 1Z); copied l 1Z; copied l 2Z; copied l 3Z; copied l 4Z; copied l 5Z; copied l 6Z; Word (Some 0Z) ]
let[@def] valid_word (l : word list) (v : t option) : t option = match v with Some x -> if number_at l 7Z = 1Z && outside (number_at l 8Z) x (number_at l 9Z) then None else v | None -> None
(* [n] images: day and span from [d], and the stored number between them from [w]. *)
let[@def] rec braided (l : word list) (d : word list) (w : word list) (n : t) : word list =
  if n <= 0Z then [] else match d, w with day :: span :: days, Word v :: more -> day :: Word (valid_word l v) :: span :: braided l days more (n - 1Z) | _ -> []
[@@decreases if n < 0Z then 0Z else n]
(* The line about the pixel whose weight stands at place [o]. *)
let[@def] pixel_line (l : word list) (from : t) (behind : t) (o : t) : word list =
  Word (Some 5Z) :: Word (Some 0Z) :: Word (Some from) :: Word (Some behind) :: copied l 10Z :: copied l 11Z :: copied l 12Z :: copied l 13Z :: copied l 14Z :: copied l 18Z
  :: braided l (words_from l 19Z) (words_from l (o + 1Z)) (number_at l 18Z)

(* {1 Which lines are a question} *)

let[@def] rec all_words (l : word list) (i : t) (n : t) : bool = n <= 0Z || (Value_plain.is_word l i && all_words l (i + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
(* [m] pixels from place [o] on, each a number and [n] words. *)
let[@def] rec are_pixels (l : word list) (o : t) (m : t) (n : t) : bool = m <= 0Z || (is_number l o && all_words l (o + 1Z) n && are_pixels l (o + 1Z + n) (m - 1Z) n)
[@@decreases if m < 0Z then 0Z else m]
let[@def] pixels_at (l : word list) : t = 19Z + 2Z * number_at l 18Z
let[@def] months_question (l : word list) : bool =
  let m = number_at l 17Z in let n = number_at l 18Z in
  all_numbers l 1Z 18Z && Window_plain.windows_question (zoneless_line l) && is_yes_or_no l 7Z && (number_at l 7Z = 1Z || (is_nil l 8Z && is_nil l 9Z)) && is_yes_or_no l 10Z && is_yes_or_no l 11Z
  && 0Z <= m && 0Z <= n && amount l = pixels_at l + m * (n + 1Z) && all_numbers l 19Z (2Z * n) && are_pixels l (pixels_at l) m n

(* {1 The refusals} *)

(* One of [n] images from place [i] on has a day or a span outside its range, or the next one begins before its last day is over. *)
let[@def] rec dates_wrong (l : word list) (i : t) (n : t) : bool =
  1Z <= n
  && (outside 0Z (number_at l i) 84_005Z || outside 1Z (number_at l (i + 1Z)) 8Z || (2Z <= n && number_at l (i + 2Z) < number_at l i + number_at l (i + 1Z)) || dates_wrong l (i + 2Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec some_too_far (l : word list) (i : t) (n : t) : bool = 1Z <= n && (Value_plain.too_far l i 1_000_000Z || some_too_far l (i + 1Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec odd_numbers (l : word list) (o : t) (m : t) (n : t) : bool = 1Z <= m && (some_too_far l (o + 1Z) n || odd_numbers l (o + 1Z + n) (m - 1Z) n)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec odd_weights (l : word list) (o : t) (m : t) (n : t) : bool = 1Z <= m && (outside 1Z (number_at l o) 1_000_000_000_000Z || odd_weights l (o + 1Z + n) (m - 1Z) n)
[@@decreases if m < 0Z then 0Z else m]
let[@def] months_checks (l : word list) : check list =
  let m = number_at l 17Z in let n = number_at l 18Z in let wl = zoneless_line l in let lo = number_at l 8Z in let hi = number_at l 9Z in
  [ { code = 11Z; holds_ = Window_plain.windows_window wl }; { code = 13Z; holds_ = Window_plain.windows_size wl || 1_001Z <= n || outside 1Z m 1_000Z }; { code = 19Z; holds_ = dates_wrong l 19Z n };
    { code = 15Z; holds_ = odd_numbers l (pixels_at l) m n || outside (-1_000_000_000Z) lo 1_000_000_000Z || outside (-1_000_000_000Z) hi 1_000_000_000Z || hi < lo };
    { code = 20Z; holds_ = outside 1Z (number_at l 12Z) 366Z }; { code = 17Z; holds_ = Figure_plain.odd_scale l 13Z || Figure_plain.odd_scale l 15Z }; { code = 31Z; holds_ = odd_weights l (pixels_at l) m n } ]

(* {1 The answer} *)

(* The figure of a pixel as a fraction, with nothing rounded and no scale. [w] are the words of its images. *)
let[@def] true_figure (l : word list) (from : t) (behind : t) (w : word list) : Month_plain.fraction =
  let by_days = number_at l 10Z = 1Z in let x = { Month_plain.by_days; start = from; stop = behind } in let f = Month_plain.sum_of_shares x w in
  let over = if number_at l 11Z = 0Z then 1Z else if by_days then Month_plain.weights x w else 8Z * Month_plain.with_value x w in
  { Month_plain.above_ = f.Month_plain.above_; below_ = f.Month_plain.below_ * over }
(* The [m] pixels from place [o] on have their four values in [r], one after the other, and [later] stands behind them. *)
let[@def] rec pixels_right (l : word list) (from : t) (behind : t) (o : t) (m : t) (r : t option list) : bool =
  m <= 0Z || (match r with v :: why :: number :: days :: more -> Month_plain.month_right (pixel_line l from behind o) [ Some 0Z; v; why; number; days ] && pixels_right l from behind (o + 1Z + number_at l 18Z) (m - 1Z) more | _ -> false)
[@@decreases if m < 0Z then 0Z else m]
(* Over the pixels whose reason in [r] is 0: how many, their weights, and the sum of weight times figure as a fraction. *)
type together = { known_ : t; heavy : t; share : Month_plain.fraction }
let[@def] rec together_of (l : word list) (from : t) (behind : t) (o : t) (m : t) (r : t option list) : together =
  if m <= 0Z then { known_ = 0Z; heavy = 0Z; share = { Month_plain.above_ = 0Z; below_ = 1Z } }
  else
    match r with
    | _ :: why :: _ :: _ :: more ->
      let s = together_of l from behind (o + 1Z + number_at l 18Z) (m - 1Z) more in
      if Figure_plain.is_value why 0Z then begin
        let g = number_at l o in let f = s.share in let e = true_figure l from behind (braided l (words_from l 19Z) (words_from l (o + 1Z)) (number_at l 18Z)) in
        { known_ = s.known_ + 1Z; heavy = s.heavy + g; share = { Month_plain.above_ = f.Month_plain.above_ * e.Month_plain.below_ + g * e.Month_plain.above_ * f.Month_plain.below_; below_ = f.Month_plain.below_ * e.Month_plain.below_ } }
      end
      else s
    | _ -> { known_ = 0Z; heavy = 0Z; share = { Month_plain.above_ = 0Z; below_ = 1Z } }
[@@decreases if m < 0Z then 0Z else m]
let[@def] cell_right (l : word list) (s : together) (v : t option) (why : t option) (number : t option) (weight : t option) : bool =
  Figure_plain.is_value number s.known_ && Figure_plain.is_value weight s.heavy && Figure_plain.is_value why (if s.known_ = 0Z then 1Z else 0Z)
  && (match v with None -> s.known_ = 0Z | Some r -> s.known_ <> 0Z && is_nearest (s.share.Month_plain.above_ * number_at l 15Z) (s.share.Month_plain.below_ * (s.heavy * number_at l 16Z)) r)
let[@def] rec cells_right (l : word list) (days : t option list) (r : t option list) : bool =
  let m = number_at l 17Z in
  match days with
  | Some from :: Some behind :: more ->
    (match r with
     | v :: why :: number :: weight :: later ->
       pixels_right l from behind (pixels_at l) m later && cell_right l (together_of l from behind (pixels_at l) m later) v why number weight && 4Z * m <= size later && cells_right l more (back_of later (4Z * m))
     | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)
let[@def] months_right (l : word list) (a : t option list) : bool =
  ends_right (months_question l) (months_checks l) (Window_plain.windows_right (zoneless_line l) (windows_part a) && cells_right l (back_of (windows_part a) 2Z) (figures_part a)) a
