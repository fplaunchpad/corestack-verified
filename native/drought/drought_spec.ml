(* Weekly drought classes. Specification, in whole numbers.

   The weeks of a season are numbered from 0. A window is four weeks and has the
   number of its first week. Rain is in micrometres for each week, the
   vegetation index (VCI) and the moisture index (MAI) in hundredths of a
   percent, the rainfall index (SPI) in thousandths. -1 stands for a missing value,
   and -1,000,000 for a missing SPI, which can be negative. *)

(* The value [i] of a series, from 0 to [most]. Anything else is missing. *)
let[@def] at (s : int iarray) (most : int) (i : int) =
  if 0 <= i && i < Iarray.length s then
    let j : {i : int | 0 <= i && i < Iarray.length s} = i in
    let v : int = Iarray.Refined.get s j in
    if 0 <= v && v <= most then v else -1
  else -1

let[@def] rain_at (s : int iarray) (w : int) = at s 1_000_000_000 w

let[@def] spi_at (s : int iarray) (i : int) =
  if 0 <= i && i < Iarray.length s then
    let j : {i : int | 0 <= i && i < Iarray.length s} = i in
    let v : int = Iarray.Refined.get s j in
    if -100_000 <= v && v <= 100_000 then v else -1_000_000
  else -1_000_000

(* {1 Rainfall trigger} *)

(* Less than half the normal rain. A week with missing rain is not dry. *)
let[@def] dry (rain : int iarray) (normal : int iarray) (w : int) =
  let r : int = rain_at rain w in
  let n : int = rain_at normal w in
  0 <= r && 0 <= n && 2 * r < n

(* Rain of the four weeks from week [w], missing when one of them is. *)
let[@def] four (s : int iarray) (w : int) =
  let a : int = rain_at s w in
  let b : int = rain_at s (w + 1) in
  let c : int = rain_at s (w + 2) in
  let d : int = rain_at s (w + 3) in
  if a < 0 || b < 0 || c < 0 || d < 0 then -1 else a + b + c + d

(* Four weeks with at least 60% less rain than normal. *)
let[@def] scanty (rain : int iarray) (normal : int iarray) (w : int) =
  let r : int = four rain w in
  let n : int = four normal w in
  0 <= r && 0 < n && 5 * r <= 2 * n

(* An SPI under -1.5. *)
let[@def] low_spi (spi : int iarray) (w : int) =
  let x : int = spi_at spi w in
  -1_000_000 < x && x < -1_500

let[@def] trigger (rain : int iarray) (normal : int iarray) (spi : int iarray) (w : int) =
  (dry rain normal w && dry rain normal (w + 1) && dry rain normal (w + 2) && dry rain normal (w + 3))
  || scanty rain normal w || low_spi spi w

(* {1 Indicators} 0 is normal, 1 moderate, 2 severe. A missing one counts as normal. *)

let[@def] vci_level (x : int) = if x < 0 then 0 else if x < 4_000 then 2 else if x < 6_000 then 1 else 0
let[@def] mai_level (x : int) = if x < 0 then 0 else if x <= 5_000 then 2 else if x <= 7_500 then 1 else 0

(* [sown] out of [usual], in any one unit: 75% or less is severe, and under 85%
   moderate. *)
let[@def] sown_level (sown : int) (usual : int) =
  if sown < 0 || usual <= 0 then 0
  else if 4 * sown <= 3 * usual then 2
  else if 20 * sown < 17 * usual then 1
  else 0

let[@def] one_if (b : bool) = if b then 1 else 0
let[@def] at_least (k : int) (a : int) (b : int) (c : int) =
  one_if (k <= a) + one_if (k <= b) + one_if (k <= c)

(* 0 none, 1 mild, 2 moderate, 3 severe. Severe needs two severe indicators and
   the third at least moderate. Moderate needs two at least moderate. *)
let[@def] class_of (triggered : bool) (a : int) (b : int) (c : int) =
  if triggered = false then 0
  else if 2 <= at_least 2 a b c && at_least 1 a b c = 3 then 3
  else if 2 <= at_least 1 a b c then 2
  else 1

(* {1 The season} *)

(* An area in any unit, or -1 for a missing one. The products in [sown_level] fit. *)
type extent = {a : int | -1 <= a && a <= 100_000_000_000_000_000}

(* What a season gives. [onset] is the week in which the rains set in, -1 when they
   did not. *)
type season = {
  onset : int;
  rain : int iarray;
  normal : int iarray;
  spi : int iarray;
  vci : int iarray;
  mai : int iarray;
  sown : extent;
  usual : extent;
}

(* The class of the window that starts in week [w], 0 before the onset. *)
let[@def] window (x : season) (w : int) =
  if x.onset < 0 then 0
  else
    class_of (x.onset <= w && trigger x.rain x.normal x.spi w)
      (vci_level (at x.vci 10_000 w)) (mai_level (at x.mai 100_000 w)) (sown_level x.sown x.usual)

let[@def] larger (a : int) (b : int) = if a < b then b else a

(* The class of window [w] of a season with [n] weeks, 0 for a window that is not
   all in the season. *)
let[@def] in_season (x : season) (n : int) (w : int) = if 0 <= w && w <= n - 4 then window x w else 0

(* The worst class of the windows that hold week [w]. *)
let[@def] label (x : season) (n : int) (w : int) =
  larger (larger (larger (in_season x n (w - 3)) (in_season x n (w - 2))) (in_season x n (w - 1)))
    (in_season x n w)

type weeks = {n : int | 0 <= n && n <= 60}

let[@def] rec labels (x : season) (n : weeks) (w : weeks) : int list =
  if w < n then label x n w :: labels x n (w + 1) else []
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

let[@def] rec windows (x : season) (n : weeks) (w : weeks) : int list =
  if w + 3 < n then window x w :: windows x n (w + 1) else []
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

let[@def] dry_after_onset (x : season) (w : int) =
  0 <= x.onset && x.onset <= w && dry x.rain x.normal w

(* The longest run of dry weeks from week [w] on, with [c] dry weeks just before it. *)
let[@def] rec longest (x : season) (n : weeks) (c : int) (w : weeks) : int =
  if w < n then
    if dry_after_onset x w then longest x n (c + 1) (w + 1) else larger c (longest x n 0 (w + 1))
  else c
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

(* Runs shorter than four weeks are no dry spell. *)
let[@def] dry_spell (x : season) (n : weeks) =
  let l : int = longest x n 0 0 in
  if 4 <= l then l else 0
