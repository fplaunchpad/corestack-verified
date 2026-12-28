(* The risk of deforestation. Definition only: what the inputs are and what every result has to be.

   Distances are in metres and areas in square millimetres. The section numbers are those of the
   rule. A sum or product that can leave 63 bits is written in [Bigint], and a fraction is a real
   number of [Vox_real]. Of this file the proved code runs only [room], [test_stage] and
   [application_stage]. So the proof of the code cannot find a mistake in these three. For [room] the
   existence of a level for every amount up to it, and [Meaning.full_room], leave no other number. For
   the two stages the laws at the end of [Totals] name the columns of the map again. *)
open Values
module Real = Vox_real

type column = int iarray

(* {1 Section 2: inputs} *)

type maps = {
  inside : column; division : column;
  s1 : column; s2 : column; s3 : column;
  d1 : column; d2 : column; d3 : column;
  year1 : int; year2 : int; year3 : int;
  gap : int; ahead : int;
}

let[@def transparent] size (m : maps) = Iarray.length m.inside

(* Eight columns of one length. The number of pixels is that length. *)
type input = {m : maps |
  Iarray.length m.division = size m && Iarray.length m.s1 = size m && Iarray.length m.s2 = size m
  && Iarray.length m.s3 = size m && Iarray.length m.d1 = size m && Iarray.length m.d2 = size m
  && Iarray.length m.d3 = size m}

(* A state and its distance. The distance of a state that is not known is not read. *)
let[@def] year_fits (state : int) (distance : int) =
  (state = 1 && 25 <= distance && distance <= 100_000) || (state = 0 && distance = 0) || state = -1

(* Pixel [i], of which [v] is the entry of [inside]. Outside nothing else is read. *)
let[@def] pixel_fits : maps @ immutable total -> (int -> int -> bool) @ total stateless = fun m i v ->
  v = 0
  || (v = 1 && 0 <= item m.division i && item m.division i <= 999
      && year_fits (item m.s1 i) (item m.d1 i) && year_fits (item m.s2 i) (item m.d2 i)
      && year_fits (item m.s3 i) (item m.d3 i))

(* The years can be any numbers, so their difference is taken without a bound. *)
let[@def] years_fit (a : int) (b : int) (c : int) =
  a < b && b < c && Bigint.sub (Bigint.of_int c) (Bigint.of_int a) <= 100Z

let[@def] valid (m : maps) =
  1 <= size m && size m <= 16_777_216
  && years_fit m.year1 m.year2 m.year3
  && 0 <= m.gap && m.gap <= 2 && 1 <= m.ahead && m.ahead <= 100
  && Fill.every (pixel_fits m) m.inside 0 (size m)

(* {1 Section 3: losses}  [before] and [after] are the states at the two ends of a period. *)

let[@def] counted (inside : column) (before : column) (after : column) (i : int) =
  item inside i = 1 && item before i = 1 && (item after i = 0 || item after i = 1)

let[@def] lost (inside : column) (before : column) (after : column) (i : int) =
  counted inside before after i && item after i = 0

(* How many of the first [n] pixels are lost. *)
let[@def] rec losses (inside : column) (before : column) (after : column) (n : int) =
  if 0 < n then losses inside before after (n - 1) + (if lost inside before after (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Section 4: the threshold}  It looks at the pixels lost from the first year to the last. *)

let[@def] lost_in_all (m : maps) (i : int) = lost m.inside m.s1 m.s3 i

(* The smallest [d1] of those among the first [n] pixels, and 0 when there are none. *)
let[@def] rec least (m : maps) (n : int) =
  if 0 < n then
    if lost_in_all m (n - 1) then
      (if losses m.inside m.s1 m.s3 (n - 1) = 0 || item m.d1 (n - 1) < least m (n - 1) then item m.d1 (n - 1) else least m (n - 1))
    else least m (n - 1)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The bin of a lost pixel when the smallest distance is [low], and -1 for all others. *)
let[@def] bin : maps @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun m low i ->
  if lost_in_all m i then Int.Refined.div (item m.d1 i - low) 25 else -1

(* The losses in the bins 0 to [k]. *)
let[@def] up_to (m : maps) (low : int) (k : int) = By_key.all_keys ((bin m) low) By_key.one (k + 1) (size m)

let[@def] enough (m : maps) (low : int) (k : int) =
  1000 * up_to m low k >= 995 * losses m.inside m.s1 m.s3 (size m)

(* None of the first [k] bins is enough. *)
let[@def] rec none_before (m : maps) (low : int) (k : int) =
  if 0 < k then not (enough m low (k - 1)) && none_before m low (k - 1) else true
[@@decreases let k : int = k in if 0 < k then k else 0]

(* [m] of the rule, the bin [k], and [N]. *)
type threshold = { low : int; k : int; far : int }

let[@def] is_threshold (m : maps) (t : threshold) =
  t.low = least m (size m) && 0 <= t.k && enough m t.low t.k && none_before m t.low t.k
  && t.far = t.low + 25 * t.k + 12

(* {1 Section 5: classes of distance} *)

let[@def] rec power (x : Bigint.t) (e : int) : Bigint.t =
  if 0 < e then Bigint.mul x (power x (e - 1)) else 1Z
[@@decreases let e : int = e in if 0 < e then e else 0]

(* The distance [d] is at or above limit [i]: d^29 >= N^(29-i) * 25^i. *)
let[@def] reaches (far : int) (i : int) (d : int) =
  power (Bigint.of_int d) 29 >= Bigint.mul (power (Bigint.of_int far) (29 - i)) (power 25Z i)

(* The smallest number from [i] to 29 whose limit [d] reaches. At 29 the limit is 25. *)
let[@def] rec first_limit (far : int) (d : int) (i : int) =
  if 29 <= i then 29 else if reaches far i d then i else first_limit far d (i + 1)
[@@decreases let i : int = i in -1 - i]

let[@def] class_of (far : int) (d : int) = if far <= d then 1 else first_limit far d 1 + 1

(* {1 Section 6: regions and rates}

   A stage is what the test and the application have in common: the period that is learnt from,
   with the distances at its start, and the map from which the prediction starts. *)

type stage = {
  within : column; part : column;
  before : column; after : column; near : column;
  now : column; near_now : column;
  limit : int; choice : int; amount : int;
}

(* A region is a class from 1 to 30 with a division from 0 to 999. The regions have the numbers 0 to
   29,999, in the order of class and then division. *)
let[@def] number (cls : int) (division : int) = 1000 * (cls - 1) + division
let[@def] class_in (r : int) = Int.Refined.div r 1000 + 1
let[@def] division_in (r : int) = r - 1000 * Int.Refined.div r 1000

(* The region of a counted pixel, by the distance at the start of the period, and -1 for others. *)
let[@def] learnt : stage @ immutable total -> (int -> int) @ total stateless = fun s i ->
  if counted s.within s.before s.after i then number (class_of s.limit (item s.near i)) (item s.part i) else -1

let[@def] loss : stage @ immutable total -> (int -> int) @ total stateless = fun s i ->
  if lost s.within s.before s.after i then 1 else 0

(* The region of a pixel that can lose forest, and -1 for others. *)
let[@def] place : stage @ immutable total -> (int -> int) @ total stateless = fun s i ->
  if item s.within i = 1 && item s.now i = 1 then number (class_of s.limit (item s.near_now i)) (item s.part i) else -1

(* [A], [L] and the number of pixels of the prediction, for region [r]. *)
let[@def] all_of (s : stage) (r : int) = By_key.count (learnt s) r (Iarray.length s.within)
let[@def] lost_of (s : stage) (r : int) = By_key.sum (learnt s) (loss s) r (Iarray.length s.within)
let[@def] pixels_of (s : stage) (r : int) = By_key.count (place s) r (Iarray.length s.within)

(* The sums over the first [g] divisions with class [c]. *)
let[@def] rec class_all (s : stage) (c : int) (g : int) =
  if 0 < g then class_all s c (g - 1) + all_of s (number c (g - 1)) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]
let[@def] rec class_lost (s : stage) (c : int) (g : int) =
  if 0 < g then class_lost s c (g - 1) + lost_of s (number c (g - 1)) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* Class [c] is in the table in some division. *)
let[@def] in_table (s : stage) (c : int) = 1 <= class_all s c 1000

(* The nearest class of the table from [c] up and from [c] down, and 0 when there is none. *)
let[@def] rec upwards (s : stage) (c : int) =
  if 30 < c then 0 else if in_table s c then c else upwards s (c + 1)
[@@decreases let c : int = c in -1 - c]
let[@def] rec downwards (s : stage) (c : int) =
  if c < 1 then 0 else if in_table s c then c else downwards s (c - 1)
[@@decreases let c : int = c in if 0 < c then c else 0]

(* The class whose rate class [c] gets when it is not in the table, and 0 for none. *)
let[@def] instead (s : stage) (c : int) =
  let up = upwards s (c + 1) in
  let down = downwards s (c - 1) in
  if s.choice = 0 then 0
  else if up = 0 then down
  else if down = 0 || s.choice = 2 then up
  else if up - c <= c - down then up else down

(* A rate [lost / all] with the class from which it comes. *)
type rate = { origin : int; hit : int; out_of : int }

let[@def] rate_of (s : stage) (r : int) : rate option =
  if 1 <= all_of s r then Some { origin = class_in r; hit = lost_of s r; out_of = all_of s r }
  else
    let c = if in_table s (class_in r) then class_in r else instead s (class_in r) in
    if c = 0 then None else Some { origin = c; hit = class_lost s c 1000; out_of = class_all s c 1000 }

(* {2 The lists}  Each from region [r] on, in the order of the regions. *)

type entry = { cls : int; div : int; losses : int; counted : int }

let[@def] rec table (s : stage) (r : int) : entry list =
  if r < 30_000 then
    if 1 <= all_of s r then
      { cls = class_in r; div = division_in r; losses = lost_of s r; counted = all_of s r } :: table s (r + 1)
    else table s (r + 1)
  else []
[@@decreases let r : int = r in -1 - r]

type spot = { in_class : int; in_division : int; pixels : int }

let[@def] rec spots (s : stage) (r : int) : spot list =
  if r < 30_000 then
    if 1 <= pixels_of s r then
      { in_class = class_in r; in_division = division_in r; pixels = pixels_of s r } :: spots s (r + 1)
    else spots s (r + 1)
  else []
[@@decreases let r : int = r in -1 - r]

(* A region of the prediction has no rate. *)
let[@def] rec no_rate (s : stage) (r : int) =
  r < 30_000 && ((1 <= pixels_of s r && (match rate_of s r with None -> true | Some _ -> false)) || no_rate s (r + 1))
[@@decreases let r : int = r in -1 - r]

(* {1 Section 7: spreading the amount}  For any list of regions with their pixels and rates. *)

type share = { n : int; l : int; a : {a : int | 1 <= a} }

(* The exact density of a pixel with the rate [l / a]: the smaller of P and x * l / a. *)
let[@def] exact (x : Real.t) (l : int) (a : int) : Real.t @ ghost = ghost_ (
  if 1 <= a then
    let y = Real.mul x (Real.of_fraction (Bigint.of_int l) (Bigint.of_int a)) in
    if Real.le (Real.of_bigint 625_000_000Z) y then Real.of_bigint 625_000_000Z else y
  else Real.of_bigint 0Z)

(* The sum of the exact densities over all pixels. *)
let[@def] rec exact_sum (x : Real.t) (p : share list) : Real.t @ ghost = ghost_ (
  match p with
  | [] -> Real.of_bigint 0Z
  | h :: t -> Real.add (Real.mul (Real.of_bigint (Bigint.of_int h.n)) (exact x h.l h.a)) (exact_sum x t))

(* P times the number of pixels whose rate is above 0. *)
let[@def] rec room (p : share list) : Bigint.t =
  match p with
  | [] -> 0Z
  | h :: t -> Bigint.add (if 0 < h.l then Bigint.mul 625_000_000Z (Bigint.of_int h.n) else 0Z) (room t)

(* [x] is the number of the rule for the amount [t]. For 0 it is 0, which makes every density 0. *)
let[@def] is_level (p : share list) (t : int) (x : Real.t) : bool @ ghost = ghost_ (
  if t = 0 then x === Real.of_bigint 0Z
  else Real.lt (Real.of_bigint 0Z) x && exact_sum x p === Real.of_bigint (Bigint.of_int t))

(* [d] is [y] rounded down. *)
let[@def] down (y : Real.t) (d : int) : bool @ ghost = ghost_ (
  Real.le (Real.of_bigint (Bigint.of_int d)) y
  && Real.lt y (Real.of_bigint (Bigint.add (Bigint.of_int d) 1Z)))

(* {2 The amount} *)

(* For the test: P for every pixel lost from the second year to the third. *)
let[@def] is_seen (m : maps) (t : int) =
  Bigint.of_int t = Bigint.mul 625_000_000Z (Bigint.of_int (losses m.inside m.s2 m.s3 (size m)))

(* For the application: P * ahead * losses / years, rounded down. *)
let[@def] is_expected (m : maps) (t : int) =
  Bigint.of_int t = Bigint.div
    (Bigint.mul (Bigint.mul 625_000_000Z (Bigint.of_int m.ahead)) (Bigint.of_int (losses m.inside m.s1 m.s3 (size m))))
    (Bigint.sub (Bigint.of_int m.year3) (Bigint.of_int m.year1))

(* {2 The regions of a stage, and its pixels} *)

let[@def] rec shares (s : stage) (r : int) : share list =
  if r < 30_000 then
    if 1 <= pixels_of s r then
      match rate_of s r with
      | Some f -> if 1 <= f.out_of then { n = pixels_of s r; l = f.hit; a = f.out_of } :: shares s (r + 1) else shares s (r + 1)
      | None -> shares s (r + 1)
    else shares s (r + 1)
  else []
[@@decreases let r : int = r in -1 - r]

(* The density of a pixel of region [r]. *)
let[@def] density_of (s : stage) (x : Real.t) (r : int) (d : int) : bool @ ghost = ghost_ (
  match rate_of s r with Some f -> down (exact x f.hit f.out_of) d | None -> false)

(* What is given for a region of the prediction with status 0. *)
type outcome = { o_class : int; o_division : int; o_pixels : int; o_origin : int; o_lost : int; o_counted : int; o_density : int }

(* [l] has one line for every region of the prediction from [r] on. *)
let[@def] rec are_outcomes (s : stage) (x : Real.t) (r : int) (l : outcome list) : bool @ ghost = ghost_ (
  if r < 30_000 then
    if 1 <= pixels_of s r then
      match l, rate_of s r with
      | h :: t, Some f ->
        h.o_class = class_in r && h.o_division = division_in r && h.o_pixels = pixels_of s r
        && h.o_origin = f.origin && h.o_lost = f.hit && h.o_counted = f.out_of
        && density_of s x r h.o_density && are_outcomes s x (r + 1) t
      | _ -> false
    else are_outcomes s x (r + 1) l
  else l === [])
[@@decreases let r : int = r in -1 - r]

(* The density of pixel [i]: -1 outside or where the state is not known, 0 without forest, and
   otherwise that of its region. *)
let[@def] pixel_density (s : stage) (x : Real.t) (i : int) (d : int) : bool @ ghost = ghost_ (
  if item s.within i = 1 && item s.now i = 1 then density_of s x (place s i) d
  else if item s.within i = 1 && item s.now i = 0 then d = 0
  else d = -1)

(* That holds for the first [n] pixels. *)
let[@def] rec pixel_densities (s : stage) (x : Real.t) (densities : column) (n : int) : bool @ ghost = ghost_ (
  if 0 < n then pixel_densities s x densities (n - 1) && pixel_density s x (n - 1) (item densities (n - 1)) else true)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The sum of the densities over the pixels that can lose forest. *)
let[@def] rec handed_out (s : stage) (densities : column) (n : int) =
  if 0 < n then handed_out s densities (n - 1) + (if 0 <= place s (n - 1) then item densities (n - 1) else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Section 8: results} *)

(* Status 0 of a stage. [level] is the number x of section 7. It is not kept when the program runs. *)
type spread = { outcomes : outcome list; densities : column; rest : int; level : Real.t @@ ghost }

type answer = No_rate | No_room | Spread of spread

type stage_result = { fitted : entry list; asked : spot list; total : int; answer : answer }

let[@def] is_spread (s : stage) (p : spread) : bool @ ghost = ghost_ (
  is_level (shares s 0) s.amount p.level
  && are_outcomes s p.level 0 p.outcomes
  && Iarray.length p.densities = Iarray.length s.within
  && pixel_densities s p.level p.densities (Iarray.length s.within)
  && p.rest = s.amount - handed_out s p.densities (Iarray.length s.within))

let[@def] too_much (s : stage) = room (shares s 0) < Bigint.of_int s.amount

let[@def] is_stage (s : stage) (r : stage_result) : bool @ ghost = ghost_ (
  r.fitted === table s 0 && r.asked === spots s 0 && r.total = s.amount
  && (match r.answer with
      | No_rate -> no_rate s 0
      | No_room -> not (no_rate s 0) && too_much s
      | Spread p -> not (no_rate s 0) && not (too_much s) && is_spread s p))

(* The test learns from the first period and spreads the loss of the second. *)
let[@def] test_stage (m : maps) (far : int) (t : int) : stage = {
  within = m.inside; part = m.division; before = m.s1; after = m.s2; near = m.d1; now = m.s2; near_now = m.d2;
  limit = far; choice = m.gap; amount = t }

(* The application learns from both periods and spreads what is expected in [ahead] years. *)
let[@def] application_stage (m : maps) (far : int) (t : int) : stage = {
  within = m.inside; part = m.division; before = m.s1; after = m.s3; near = m.d1; now = m.s3; near_now = m.d3;
  limit = far; choice = m.gap; amount = t }

type whole = { threshold : threshold; test : stage_result; application : stage_result }

type result = Bad_input | No_loss | Risk of whole

(* Status 1, 2 and 0, in this order. *)
let[@def] is_result (m : maps) (r : result) : bool @ ghost = ghost_ (
  match r with
  | Bad_input -> not (valid m)
  | No_loss -> valid m && losses m.inside m.s1 m.s3 (size m) = 0
  | Risk w ->
    let far = w.threshold.far in
    valid m && losses m.inside m.s1 m.s3 (size m) <> 0 && is_threshold m w.threshold
    && is_seen m w.test.total && is_stage (test_stage m far w.test.total) w.test
    && is_expected m w.application.total && is_stage (application_stage m far w.application.total) w.application)
