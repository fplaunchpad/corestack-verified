(* The figures and the votes that come from the images of a year, a second time. An image is said by the place of its time. The images of Dynamic World are the last
   words of a line, and are said by these words. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain

(* {1 Days}  Months are counted from January of the year 0 on. A span is that of class_plain.ml of native/images: the first day, the day behind the last, and the zone. *)

(* From the first day of month [k] on, up to the last day but one of the months before month [m]. *)
let[@def] all_but_last (zone : t) (k : t) (m : t) : Class_plain.span = { from_ = month_first k; behind_ = month_first m - 1Z; zone_ = zone }
let[@def] july (y : t) : t = 12Z * y + 6Z

(* {1 The largest index}  An image of Sentinel-2 is a time, the share of clouds of the whole image, the quality number QA60, and the bands 3, 4 and 8. The wet index is (band 3 - band 8) / (band 3 + band 8), and green is
   (band 8 - band 4) / (band 8 + band 4). *)

let[@def] plus_place (wet : bool) (p : t) : t = if wet then p + 3Z else p + 5Z
let[@def] minus_place (wet : bool) (p : t) : t = if wet then p + 5Z else p + 4Z
(* A number without its bits from 4,096 on. *)
let[@def] rec below_4096 (q : t) : t = if q < 4_096Z then q else below_4096 (q - 4_096Z)
[@@decreases if q < 0Z then 0Z else q]
(* The share of clouds is below [cloud], and QA60 has neither the bit 1,024 nor 2,048, as less than 1,024 is left without the higher bits. *)
let[@def] clear_at (l : word list) (cloud : t) (p : t) : bool =
  is_number l (p + 1Z) && number_at l (p + 1Z) < cloud && is_number l (p + 2Z) && 0Z <= number_at l (p + 2Z) && below_4096 (number_at l (p + 2Z)) < 1_024Z
(* The image has an index: its day is in the span, it counts, the pixel is clear, and both bands are there and not below 0. *)
let[@def] has_index (l : word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) : bool =
  let i = plus_place wet p in let j = minus_place wet p in Class_plain.votes_at s (number_at l p) && clear_at l cloud p && is_number l i && is_number l j && 0Z <= number_at l i && 0Z <= number_at l j
(* The index in millionths is at most [r] when it is less than half a millionth above it. *)
let[@def] index_up_to (l : word list) (wet : bool) (p : t) (r : t) : bool =
  let x = number_at l (plus_place wet p) in let y = number_at l (minus_place wet p) in if x + y = 0Z then 0Z <= r else 2Z * (1_000_000Z * (x - y)) < (2Z * r + 1Z) * (x + y)
let[@def] index_is (l : word list) (wet : bool) (p : t) (r : t) : bool =
  let x = number_at l (plus_place wet p) in let y = number_at l (minus_place wet p) in if x + y = 0Z then r = 0Z else is_nearest (1_000_000Z * (x - y)) (x + y) r
let[@def] rec no_index (l : word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) (n : t) : bool = n <= 0Z || (not (has_index l wet cloud s p) && no_index l wet cloud s (p + 6Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec none_higher (l : word list) (wet : bool) (cloud : t) (s : Class_plain.span) (r : t) (p : t) (n : t) : bool =
  n <= 0Z || ((not (has_index l wet cloud s p) || index_up_to l wet p r) && none_higher l wet cloud s r (p + 6Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec one_as_high (l : word list) (wet : bool) (cloud : t) (s : Class_plain.span) (r : t) (p : t) (n : t) : bool =
  1Z <= n && ((has_index l wet cloud s p && index_is l wet p r) || one_as_high l wet cloud s r (p + 6Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
(* [v] is the largest index of the [n] images from place [p] on, or missing when none has one. *)
let[@def] top_say (l : word list) (wet : bool) (cloud : t) (s : Class_plain.span) (p : t) (n : t) (v : t option) : bool =
  match v with None -> no_index l wet cloud s p n | Some r -> none_higher l wet cloud s r p n && one_as_high l wet cloud s r p n

(* {1 The radar}  An image is a time and a value. How many in the span have a value, and how many a value below -16 dB. *)

let[@def] rec waves (l : word list) (s : Class_plain.span) (p : t) (n : t) : t = if n <= 0Z then 0Z else waves l s (p + 2Z) (n - 1Z) + flag (Class_plain.votes_at s (number_at l p) && is_number l (p + 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec low_waves (l : word list) (s : Class_plain.span) (p : t) (n : t) : t =
  if n <= 0Z then 0Z else low_waves l s (p + 2Z) (n - 1Z) + flag (Class_plain.votes_at s (number_at l p) && is_number l (p + 1Z) && number_at l (p + 1Z) < -16_000_000Z)
[@@decreases if n < 0Z then 0Z else n]
(* More than half of them are needed. *)
let[@def] radar_say (l : word list) (s : Class_plain.span) (p : t) (n : t) (v : t option) : bool =
  let all = waves l s p n in match v with None -> all = 0Z | Some v -> all <> 0Z && v = flag (all < 2Z * low_waves l s p n)

(* {1 Dynamic World}  [w] are the words of its images. *)

(* No class has more votes than [c], and none that is lower has as many. *)
let[@def] usual_say (s : Class_plain.span) (w : word list) (v : t option) : bool =
  match v with
  | None -> Class_plain.voters s w = 0Z
  | Some c -> let m = Class_plain.support s c w in Class_plain.voters s w <> 0Z && m = Class_plain.most s w w && not (Class_plain.some_lower s w m c w)
(* A month without an image is without water. In any other it is water when no class has more votes than class 0. *)
let[@def] wet_say (s : Class_plain.span) (w : word list) (v : t option) : bool =
  if Window_plain.number_in_window s.from_ s.behind_ s.zone_ w = 0Z then is_value v 0Z
  else if Class_plain.voters s w = 0Z then is_gone v
  else is_value v (flag (Class_plain.support s 0Z w = Class_plain.most s w w))

(* {1 The images of a line}  From place [p] on [r] of the radar, then [n] of Sentinel-2, and then [i] of Dynamic World up to the end of the line. *)

let[@def] rec all_timed (l : word list) (p : t) (n : t) (values : t) : bool = n <= 0Z || (is_number l p && all_words l (p + 1Z) values && all_timed l (p + values + 1Z) (n - 1Z) values)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec odd_timed (l : word list) (p : t) (n : t) (values : t) : bool = 1Z <= n && (outside 0Z (number_at l p) 10_000_000_000_000Z || odd_timed l (p + values + 1Z) (n - 1Z) values)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec odd_values (l : word list) (p : t) (n : t) (values : t) (most : t) : bool = 1Z <= n && (some_wrong l (p + 1Z) values (0Z - most) most || odd_values l (p + values + 1Z) (n - 1Z) values most)
[@@decreases if n < 0Z then 0Z else n]
(* The share of clouds, QA60 and the bands of [n] images of Sentinel-2. *)
let[@def] rec odd_scenes (l : word list) (p : t) (n : t) : bool =
  1Z <= n && (wrong_at l (p + 1Z) 0Z 100_000_000Z || wrong_at l (p + 2Z) 0Z 65_535Z || some_wrong l (p + 3Z) 3Z (-1_000_000_000Z) 1_000_000_000Z || odd_scenes l (p + 6Z) (n - 1Z))
[@@decreases if n < 0Z then 0Z else n]
let[@def] images_there (l : word list) (p : t) (r : t) (n : t) (i : t) : bool =
  0Z <= r && 0Z <= n && 0Z <= i && amount l = p + 2Z * r + 6Z * n + 2Z * i && all_timed l p r 1Z && all_timed l (p + 2Z * r) n 5Z && Window_plain.are_pairs (words_from l (p + 2Z * r + 6Z * n))
let[@def] images_checks (l : word list) (y : t) (zone : t) (cloud : t) (p : t) (r : t) (n : t) (i : t) : check list =
  let w = words_from l (p + 2Z * r + 6Z * n) in
  [ { code = 30Z; holds_ = outside 1_970Z y 2_199Z }; { code = 12Z; holds_ = no_zone zone }; { code = 13Z; holds_ = 100_001Z <= r || 10_001Z <= n || 100_001Z <= i };
    { code = 14Z; holds_ = odd_timed l p r 1Z || odd_timed l (p + 2Z * r) n 5Z || Window_plain.odd_time w };
    { code = 15Z; holds_ = outside 0Z cloud 100_000_000Z || odd_values l p r 1Z 1_000_000_000_000Z || odd_scenes l (p + 2Z * r) n }; { code = 18Z; holds_ = Class_plain.odd_class w } ]
