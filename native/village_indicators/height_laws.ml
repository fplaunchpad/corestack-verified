(* Section 5: relief, the mean of the tehsil and the heights against it are those of plain.ml. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Row_laws

(* {1 One watershed} *)

let[@def] fits (l : word list) (s : section_5) : bool @ ghost = ghost_ (stands l (Heights s) && refusal (Heights s) = 0Z)
let (spot_told @ total) (l : word list) (s : {s : section_5 | fits l s}) (v : t) :
    {u : unit | let x = spot s.heights s.areas v in let h = heights_at l v in let a = area_at l v in
      x.lo.why = why h 0Z && x.hi.why = why h 1Z && x.mean.why = why h 2Z && x.area.why = why a 0Z
      && (x.lo.why <> 0Z || (num x.lo = seen h 0Z && -1_000_000Z <= num x.lo && num x.lo <= 10_000_000Z)) && (x.hi.why <> 0Z || (num x.hi = seen h 1Z && -1_000_000Z <= num x.hi && num x.hi <= 10_000_000Z))
      && (x.mean.why <> 0Z || (num x.mean = seen h 2Z && -1_000_000Z <= num x.mean && num x.mean <= 10_000_000Z)) && (x.area.why <> 0Z || (num x.area = seen a 0Z && (s.weigh = 0Z || 0Z <= num x.area)))} =
  fits_def l s; stands_def l (Heights s); refusal_def (Heights s); spot_def s.heights s.areas v; heights_at_def l v; area_at_def l v;
  let h = heights_at l v in let a = area_at l v in
  let at (j : {j : t | 0Z <= j && j < 3Z}) : {u : unit | let c = cell s.heights v j in c.why = why h j && (c.why <> 0Z || (num c = seen h j && -1_000_000Z <= num c && num c <= 10_000_000Z))} =
    Cell_laws.cell_told h s.heights j; number_is h j (cell s.heights v j); number_right Height s.heights v j in
  at 0Z; at 1Z; at 2Z; Cell_laws.cell_told a s.areas 0Z; number_is a 0Z (cell s.areas v 0Z); if s.weigh = 0Z then () else number_right Areas s.areas v 0Z
let (place_told @ total) (l : word list) (s : {s : section_5 | fits l s}) (v : t) :
    {u : unit | let x = spot s.heights s.areas v in let w = s.weigh in (w = 1Z) === by_area l && (w = 0Z || w = 1Z) && why_spot w x = place_why l v
      && (place_why l v <> 0Z || (weight w x = weighs l v && 0Z <= weight w x && num x.mean = seen (heights_at l v) 2Z && -1_000_000Z <= num x.mean && num x.mean <= 10_000_000Z))} =
  let x = spot s.heights s.areas v in spot_told l s v; fits_def l s; stands_def l (Heights s); refusal_def (Heights s); zero_or_one_def s.weigh; by_area_def l; why_spot_def s.weigh x; place_why_def l v; weight_def s.weigh x; weighs_def l v;
  first_missing_def [ x.mean; x.area ]; first_missing_def [ x.area ]; first_missing_def [ x.mean ]; first_missing_def []

(* {1 The tehsil} *)

let (times_between @ total) (h : {h : t | -1_000_000Z <= h && h <= 10_000_000Z}) (w : {w : t | 0Z <= w}) : {u : unit | -1_000_000Z * w <= h * w && h * w <= 10_000_000Z * w} =
  let _ : {u : unit | 0Z <= (h + 1_000_000Z) * w && 0Z <= (10_000_000Z - h) * w} = () in ()
let rec (sums_told @ total) (l : word list) (s : {s : section_5 | fits l s}) (v : t) (w : t) :
    {u : unit | let x = spots s.heights s.areas v w in let r = whys s.weigh x in let b = weighed s.weigh x in let d = weights s.weigh x in
      length r = (if w < v then 0Z else w - v + 1Z) && knowns r = places_known l v w && first_reason r = place_lost l v w && b = sum_heights l v w && d = sum_weights l v w
      && 0Z <= d && -1_000_000Z * d <= b && b <= 10_000_000Z * d && 0Z <= knowns r && (first_reason r <> 0Z || knowns r = length r)} =
  let x = spots s.heights s.areas v w in
  spots_def s.heights s.areas v w; whys_def s.weigh x; weighed_def s.weigh x; weights_def s.weigh x; let r = whys s.weigh x in length_def r; knowns_def r; first_reason_def r;
  places_known_def l v w; place_lost_def l v w; sum_heights_def l v w; sum_weights_def l v w; one_if_def true; one_if_def false;
  if w < v then () else begin
    place_told l s v; sums_told l s (v + 1Z) w; let y = spot s.heights s.areas v in if place_why l v = 0Z then times_between (num y.mean) (weight s.weigh y) else () end
[@@decreases if w < v then 0Z else w - v + 1Z]

let[@def] all_spots (s : section_5) : spot list = spots s.heights s.areas 1Z s.w
let (mean_told @ total) (l : word list) (s : {s : section_5 | fits l s}) :
    {u : unit | let x = all_spots s in let d = weights s.weigh x in why_mean s.gaps s.weigh x = mean_why l && s.w = number_at l 3Z && 1Z <= s.w && (mean_why l <> 0Z || 0Z < d)} =
  let x = all_spots s in all_spots_def s; sums_told l s 1Z s.w; fits_def l s; stands_def l (Heights s); refusal_def (Heights s); from_to_def 1Z s.w 100_000Z; zero_or_one_def s.gaps;
  why_mean_def s.gaps s.weigh x; gap_reason_def s.gaps (whys s.weigh x); mean_why_def l

(* {1 The answer} *)

let (relief_told @ total) (l : word list) (s : {s : section_5 | fits l s}) (v : t) :
    {u : unit | let f = relief (spot s.heights s.areas v) in let h = heights_at l v in let lo = seen h 0Z in let hi = seen h 1Z in
      f.reason = or_else (why h 1Z) (or_else (why h 0Z) (if hi < lo then 5Z else 0Z)) && f.v = (if f.reason = 0Z then hi - lo else gone ())} =
  let x = spot s.heights s.areas v in spot_told l s v; relief_def x; let c = [ x.hi; x.lo ] in first_missing_def c; first_missing_def [ x.lo ]; first_missing_def [];
  let ok = num x.lo <= num x.hi in let d = num x.hi - num x.lo in figure_if_def c ok d; let why = first_missing c in unless_is (if why <> 0Z then why else if ok then 0Z else 5Z) d
let rec (heights_told @ total) (l : word list) (s : {s : section_5 | fits l s}) (v : t) (a : t list)
    (o : {o : t | let x = all_spots s in let f = heights_of (why_mean s.gaps s.weigh x) (weighed s.weigh x) (weights s.weigh x) (spots s.heights s.areas v s.w) in outs a o f && size a = o + size f}) : {u : unit | heights_say l v a o} =
  let all = all_spots s in let why = why_mean s.gaps s.weigh all in let b = weighed s.weigh all in let d = weights s.weigh all in let w = s.w in let here = spots s.heights s.areas v w in
  spots_def s.heights s.areas v w; heights_of_def why b d here; heights_say_def l v a o; mean_told l s; size_def (heights_of why b d here);
  if w < v then ()
  else begin
    let x = spot s.heights s.areas v in let rest = heights_of why b d (spots s.heights s.areas (v + 1Z) w) in let f = relief x in let g = relative why b d x in
    all_spots_def s; sums_told l s 1Z w; spot_told l s v; relief_told l s v;
    relative_def why b d x; let p = num x.mean * d - b in unless_is (if x.mean.why <> 0Z then x.mean.why else why) (nearest p d);
    put_told a o f (put g rest); put_told a (o + 2Z) g rest; Feature_laws.put_size g rest; Feature_laws.put_size f (put g rest);
    let h = heights_at l v in
    figure_is a o (or_else (Plain.why h 1Z) (or_else (Plain.why h 0Z) (if seen h 1Z < seen h 0Z then 5Z else 0Z))) (seen h 1Z - seen h 0Z) f;
    quotient_is a (o + 2Z) (or_else (Plain.why h 2Z) (mean_why l)) (sum_weights l 1Z w * seen h 2Z - sum_heights l 1Z w) d g;
    heights_told l s (v + 1Z) a (o + 4Z) end
[@@decreases if s.w < v then 0Z else s.w - v + 1Z]
let (tehsil_told @ total) (l : word list) (s : {s : section_5 | fits l s}) (a : {a : t list | let f = relief_and_height s.gaps s.weigh (spots s.heights s.areas 1Z s.w) in outs a 1Z f && size a = 1Z + size f}) : {u : unit | tehsil_says l a} =
  let x = all_spots s in all_spots_def s; let r = whys s.weigh x in let b = weighed s.weigh x in let d = weights s.weigh x in let why = why_mean s.gaps s.weigh x in let rest = heights_of why b d x in
  relief_and_height_def s.gaps s.weigh x; tehsil_says_def l a; mean_told l s; sums_told l s 1Z s.w; let f = unless why (nearest b d) in unless_is why (nearest b d);
  counted_told a 1Z f (knowns r) (length r) rest; quotient_is a 1Z (mean_why l) b d f;
  counted_def f (knowns r) (length r) rest; size_def (counted f (knowns r) (length r) rest); size_def (f.reason :: knowns r :: length r :: rest); size_def (knowns r :: length r :: rest); size_def (length r :: rest);
  heights_told l s 1Z a 5Z
