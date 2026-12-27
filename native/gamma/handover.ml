(* The side of -1.5 on which the SPI of a window lies, from the record of images that native/indices reads. Definition,
   laws and code. No bound of the gamma distribution is given: [Gamma.bounds] works it out from the same record. *)
open Values
open Indices_spec
open Indices_green
open Indices_water
open Gamma_spec

(* {1 Definition} *)

(* The rain of the window from week [s] in the first [n] years, the last year first. *)
let[@def] rec totals (x : images) (first : int) (cells : int iarray) (s : int) (n : int) : int list =
  if 0 < n then fallen x first cells 4 s (n - 1) :: totals x first cells s (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The years one by one: number [k] of the list is the rain of the days of week [s] to week [s] + 3 in
   the year that lies [k] + 1 years before
   [first] + [n], and there are [n] of them. *)
let[@def] rec number (l : int list) (k : int) = match l with [] -> -1 | v :: rest -> if k = 0 then v else number rest (k - 1)
let[@def] rec length (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: rest -> Bigint.( + ) 1Z (length rest)
let[@def] rain_of_days (x : images) (cells : int iarray) (j : int) (year : int) (s : int) =
  let l : int = leap_day year in pixels x j (week_start l s) (week_start l (s + 4) - week_start l s) cells (Iarray.length cells)
let rec (years_are @ total) (x : images) (first : int) (cells : int iarray) (s : int) (n : {n : int | 0 <= n
  && n <= 200}) (k : {k : int | 0 <= k && k <= n}) :
    {u : unit | number (totals x first cells s n) k = (if k = n then -1 else rain_of_days x cells (n - 1 - k) (first + n - 1 -
      k) s)
      && length (totals x first cells s n) = Bigint.of_int n} =
  totals_def x first cells s n; number_def (totals x first cells s n) k; length_def (totals x first cells s n);
  if n = 0 then () else begin
    fallen_def x first cells 4 s (n - 1); rain_of_days_def x cells (n - 1) (first + n - 1) s;
    if k = 0 then years_are x first cells s (n - 1) 0 else years_are x first cells s (n - 1) (k - 1)
  end
[@@decreases let n : int = n in n]

(* The bounds for the years before [season] and the window of that year. All that is known of [Gamma.bounds] is its
   contract: they are [bounded], so that by lean/Answer.lean the distribution lies between them. *)
let[@def] bounds_in (x : images) (first : int) (cells : int iarray) (s : int) (season : int) : answer =
  Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season)

let[@def] side (x : images) (first : int) (cells : int iarray) (s : int) (season : int) : verdict =
  let b : answer = bounds_in x first cells s season in
  verdict x first cells s season b.g_low b.g_high

(* {1 Laws} *)

(* The years with rain are as many here as in [verdict]. *)
let rec (same_count @ total) (x : images) (first : int) (cells : int iarray) (s : int) (n : {n : int | 0 <= n}) :
    {u : unit | count (totals x first cells s n) = Bigint.of_int (wet x first cells s n) && 0 <= wet x first cells s n
      && wet x first cells s n <= n} =
  totals_def x first cells s n; count_def (totals x first cells s n); wet_def x first cells s n;
  if n = 0 then () else same_count x first cells s (n - 1)
[@@decreases let n : int = n in n]

let rec (product @ total) (g : billionths) (n : season) :
    {u : unit | Bigint.of_int (times g n) = Bigint.mul (Bigint.of_int g) (Bigint.of_int n) && 0 <= times g n
      && times g n <= 1_000_000_000 * n} =
  times_def g n; if n = 0 then () else product g (n - 1)
[@@decreases let n : int = n in n]

(* What a side says, for any record, watershed, window and year. The window has the four weeks from week [s] on, the same as those
   of the past years. Each line is the premise of a theorem in lean/Answer.lean:
   [low_verdict] and [not_low_verdict] with rain, and [low_is_right] and [not_low_is_right] of native/indices without. *)
let[@def] supported (x : images) (first : int) (cells : int iarray) (s : int) (season : int) (v : verdict) =
  let p : int list = totals x first cells s season in
  let b : answer = bounds_in x first cells s season in
  let w : Bigint.t = count p in
  let n : Bigint.t = Bigint.of_int season in
  let now : int = rain_of_days x cells season (first + season) s in
  let rain : bool = 0 < now in
  let least : Bigint.t = Bigint.( + ) (Bigint.( * ) 1_000_000_000Z (Bigint.( - ) n w))
    (Bigint.( * ) (if rain then Bigint.of_int b.g_low else 0Z) w) in
  let most : Bigint.t = Bigint.( + ) (Bigint.( * ) 1_000_000_000Z (Bigint.( - ) n w))
    (Bigint.( * ) (if rain then Bigint.of_int b.g_high else 0Z) w) in
  bounded p now b
  && (match v with
    | Missing -> not (has_spi x first cells s season)
    | Low -> has_spi x first cells s season && Bigint.( < ) most (Bigint.( * ) 66_807_201Z n)
    | Not_low -> has_spi x first cells s season && Bigint.( <= ) (Bigint.( * ) 66_807_202Z n) least
    | Open -> has_spi x first cells s season && rain && Bigint.( < ) least (Bigint.( * ) 66_807_202Z n)
      && Bigint.( <= ) (Bigint.( * ) 66_807_201Z n) most)

(* So a window without rain is never open, and one with rain only when the bounds leave room on both sides of N(-1.5). *)
let (side_is_supported @ total) (x : images) (first : int) (cells : int iarray) (s : int) (season : season) :
    {u : unit | supported x first cells s season (side x first cells s season)} =
  let p = totals x first cells s season in let now = fallen x first cells 4 s season in
  let b = Gamma.bounds p now in
  bounds_in_def x first cells s season; side_def x first cells s season; bounded_def p now b;
  fallen_def x first cells 4 s season; rain_of_days_def x cells season (first + season) s;
  supported_def x first cells s season (side x first cells s season); same_count x first cells s season;
  let w = wet x first cells s season in
  verdict_def x first cells s season b.g_low b.g_high; has_spi_def x first cells s season;
  chance_def (season - w) w b.g_low; chance_def (season - w) w b.g_high; chance_def (season - w) w 0;
  product b.g_low w; product b.g_high w; product 0 w

(* {1 Code} *)

let rec (totals_of @ total) (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (n : season) :
    {p : int list | p === totals x first cells s n} =
  ghost_ (totals_def x first cells s n);
  if n = 0 then [] else fallen_of x first cells 4 s (n - 1) :: totals_of x first cells s (n - 1)
[@@decreases let n : int = n in n]

(* What a window says when nothing is known of G holds for any bounds. *)
let (sure @ total) (x : images) (first : int) (cells : int iarray) (s : int) (season : season) (low : billionths) (high :
  billionths) :
    {u : unit | verdict x first cells s season 0 1_000_000_000 === Open
      || verdict x first cells s season 0 1_000_000_000 === verdict x first cells s season low high} =
  let w = wet x first cells s season in
  same_count x first cells s season;
  verdict_def x first cells s season 0 1_000_000_000; verdict_def x first cells s season low high;
  let one (g : billionths) : {u : unit | chance (season - w) w g = 1_000_000_000 * (season - w) + times g w
      && 0 <= times g w && times g w <= 1_000_000_000 * w && times 0 w = 0 && times 1_000_000_000 w = 1_000_000_000 * w} =
    chance_def (season - w) w g; product g w; product 0 w; product 1_000_000_000 w in
  one low; one high; one 0; one 1_000_000_000

(* The bounds are worked out only for a window that needs them. *)
let (side_of @ total) (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (season : season) :
    {v : verdict | v === side x first cells s season} =
  ghost_ (
    let b = Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season) in
    bounds_in_def x first cells s season; side_def x first cells s season;
    bounded_def (totals x first cells s season) (fallen x first cells 4 s season) b;
      sure x first cells s season b.g_low b.g_high);
  match verdict_of x first cells s season 0 1_000_000_000 with
  | Open ->
    let b = Gamma.bounds (totals_of x first cells s season) (fallen_of x first cells 4 s season) in
    verdict_of x first cells s season b.g_low b.g_high
  | Missing -> Missing
  | Low -> Low
  | Not_low -> Not_low
