(* Whether a drought class is certain: whether it would be the same whatever the missing indices were.

   A missing index counts as normal for the class, so class 0, or one under severe, can also stand for "not known". Here each
   missing number is put at its worst. No filling of the gaps gives a higher class than that, and none a lower one than the class
   itself. So the class is certain when these two are the same. The laws say this for every season that fills the gaps, and in
   both directions. *)
open Drought_spec

(* {1 Definition} *)

(* The first [n] numbers of a series, with [bad] for each that is missing. *)
let[@def] rec filled (a : int iarray) (most : int) (bad : int) (n : int) : int iarray =
  if 0 < n then
    let b : int iarray = filled a most bad (n - 1) in if at a most (n - 1) < 0 then Vox_iarray.updated b (n - 1) bad else b
  else a
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec filled_spi (a : int iarray) (n : int) : int iarray =
  if 0 < n then
    let b : int iarray = filled_spi a (n - 1) in if spi_at a (n - 1) = -1_000_000 then Vox_iarray.updated b (n - 1) (-2_000) else b
  else a
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The land sown has no share when one of the two areas is missing, or when none is usual. *)
let[@def] no_share (x : season) = x.sown < 0 || x.usual <= 0

(* The season with each missing number at its worst: no rain, much normal rain, and every index severe. *)
let[@def] worst (x : season) : season =
  { onset = x.onset; rain = filled x.rain 1_000_000_000 0 25; normal = filled x.normal 1_000_000_000 1_000_000_000 25;
    spi = filled_spi x.spi 22; vci = filled x.vci 10_000 0 22; mai = filled x.mai 100_000 0 22;
    sown = (if no_share x then 0 else x.sown); usual = (if no_share x then 1 else x.usual) }

(* The class of window [w], and the label of week [w] of a season of 25 weeks. *)
let[@def] window_certain (x : season) (w : int) = window (worst x) w = window x w
let[@def] week_certain (x : season) (w : int) = label (worst x) 25 w = label x 25 w

(* {1 Laws} *)

(* A season with all its places, as the stages make it. *)
let[@def] whole (x : season) =
  Iarray.length x.rain = 25 && Iarray.length x.normal = 25 && Iarray.length x.spi = 22 && Iarray.length x.vci = 22
  && Iarray.length x.mai = 22

let rec (filled_at @ total) (a : int iarray) (most : int) (bad : {b : int | 0 <= b && b <= most})
    (n : {n : int | 0 <= n && n <= Iarray.length a}) (i : {i : int | 0 <= i && i < Iarray.length a}) :
    {u : unit | Iarray.length (filled a most bad n) = Iarray.length a
      && at (filled a most bad n) most i = (if i < n && at a most i < 0 then bad else at a most i)} =
  filled_def a most bad n; at_def a most i; at_def (filled a most bad n) most i;
  if n = 0 then () else begin
    filled_at a most bad (n - 1) i; let b = filled a most bad (n - 1) in
    at_def b most i; at_def a most (n - 1); Vox_iarray.updated_length b (n - 1) bad;
    if at a most (n - 1) < 0 then begin Vox_iarray.updated_read b (n - 1) bad i; Vox_iarray.at_get b i;
      Vox_iarray.at_get (Vox_iarray.updated b (n - 1) bad) i end else ()
  end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (filled_spi_at @ total) (a : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length a})
    (i : {i : int | 0 <= i && i < Iarray.length a}) :
    {u : unit | Iarray.length (filled_spi a n) = Iarray.length a
      && spi_at (filled_spi a n) i = (if i < n && spi_at a i = -1_000_000 then -2_000 else spi_at a i)} =
  filled_spi_def a n; spi_at_def a i; spi_at_def (filled_spi a n) i;
  if n = 0 then () else begin
    filled_spi_at a (n - 1) i; let b = filled_spi a (n - 1) in
    spi_at_def b i; spi_at_def a (n - 1); Vox_iarray.updated_length b (n - 1) (-2_000);
    if spi_at a (n - 1) = -1_000_000 then begin Vox_iarray.updated_read b (n - 1) (-2_000) i; Vox_iarray.at_get b i;
      Vox_iarray.at_get (Vox_iarray.updated b (n - 1) (-2_000)) i end else ()
  end
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [y] has every number that window [w] of [x] reads and has. Where [x] has none, [y] has any number or none. *)
let[@def] keeps (a : int iarray) (b : int iarray) (most : int) (i : int) = at a most i < 0 || at b most i = at a most i
let[@def] fills (x : season) (y : season) (w : int) =
  y.onset = x.onset
  && keeps x.rain y.rain 1_000_000_000 w && keeps x.rain y.rain 1_000_000_000 (w + 1)
  && keeps x.rain y.rain 1_000_000_000 (w + 2) && keeps x.rain y.rain 1_000_000_000 (w + 3)
  && keeps x.normal y.normal 1_000_000_000 w && keeps x.normal y.normal 1_000_000_000 (w + 1)
  && keeps x.normal y.normal 1_000_000_000 (w + 2) && keeps x.normal y.normal 1_000_000_000 (w + 3)
  && (spi_at x.spi w = -1_000_000 || spi_at y.spi w = spi_at x.spi w)
  && keeps x.vci y.vci 10_000 w && keeps x.mai y.mai 100_000 w
  && (x.sown < 0 || x.usual <= 0 || (y.sown = x.sown && y.usual = x.usual))
(* The same for the windows that have week [w]. *)
let[@def] fills_in (x : season) (y : season) (w : int) = w < 0 || 21 < w || fills x y w
let[@def] fills_week (x : season) (y : season) (w : int) =
  fills_in x y (w - 3) && fills_in x y (w - 2) && fills_in x y (w - 1) && fills_in x y w

type window_number = {w : int | 0 <= w && w < 22}
type week_number = {w : int | 0 <= w && w < 25}

let (worst_at @ total) (x : {x : season | whole x}) (i : week_number) :
    {u : unit | let y : season = worst x in
      rain_at y.rain i = (if rain_at x.rain i < 0 then 0 else rain_at x.rain i)
      && rain_at y.normal i = (if rain_at x.normal i < 0 then 1_000_000_000 else rain_at x.normal i)
      && (21 < i || (spi_at y.spi i = (if spi_at x.spi i = -1_000_000 then -2_000 else spi_at x.spi i)
        && at y.vci 10_000 i = (if at x.vci 10_000 i < 0 then 0 else at x.vci 10_000 i)
        && at y.mai 100_000 i = (if at x.mai 100_000 i < 0 then 0 else at x.mai 100_000 i)))} =
  whole_def x; worst_def x; let y = worst x in
  rain_at_def x.rain i; rain_at_def x.normal i; rain_at_def y.rain i; rain_at_def y.normal i;
  filled_at x.rain 1_000_000_000 0 25 i; filled_at x.normal 1_000_000_000 1_000_000_000 25 i;
  if i < 22 then begin filled_spi_at x.spi 22 i; filled_at x.vci 10_000 0 22 i; filled_at x.mai 100_000 0 22 i end else ()

(* The worst season is one that fills the gaps. *)
let (worst_fills @ total) (x : {x : season | whole x}) (w : window_number) : {u : unit | fills x (worst x) w} =
  let y = worst x in fills_def x y w; worst_def x; no_share_def x; worst_at x w; worst_at x (w + 1); worst_at x (w + 2); worst_at x (w + 3);
  let (one @ total) (i : week_number) : {u : unit | keeps x.rain y.rain 1_000_000_000 i && keeps x.normal y.normal 1_000_000_000 i} =
    worst_at x i; keeps_def x.rain y.rain 1_000_000_000 i; keeps_def x.normal y.normal 1_000_000_000 i;
    rain_at_def x.rain i; rain_at_def x.normal i; rain_at_def y.rain i; rain_at_def y.normal i in
  one w; one (w + 1); one (w + 2); one (w + 3); keeps_def x.vci y.vci 10_000 w; keeps_def x.mai y.mai 100_000 w

(* A trigger and worse levels never give a milder class. *)
let (higher @ total) (t : bool) (a : int) (b : int) (c : int) (t' : {t' : bool | not t || t'}) (a' : {v : int | a <= v})
    (b' : {v : int | b <= v}) (c' : {v : int | c <= v}) : {u : unit | class_of t a b c <= class_of t' a' b' c'} =
  Drought_laws.class_mono t a b c a' b' c'; Drought_laws.class_range t' a' b' c'; class_of_def t a b c

(* No filling has a lower class than the one with the gaps, and none a higher one than the worst. *)
let (between @ total) (x : {x : season | whole x}) (w : window_number) (y : {y : season | fills x y w}) :
    {u : unit | window x w <= window y w && window y w <= window (worst x) w} =
  let z = worst x in fills_def x y w; worst_def x; no_share_def x;
  let (rains @ total) (i : week_number) : {u : unit |
      not (keeps x.rain y.rain 1_000_000_000 i && keeps x.normal y.normal 1_000_000_000 i)
      || ((rain_at x.rain i < 0 || rain_at y.rain i = rain_at x.rain i) && (rain_at x.normal i < 0 || rain_at y.normal i = rain_at x.normal i)
        && -1 <= rain_at y.rain i && -1 <= rain_at y.normal i && rain_at y.rain i <= 1_000_000_000 && rain_at y.normal i <= 1_000_000_000
        && 0 <= rain_at z.rain i && (rain_at y.rain i < 0 || rain_at z.rain i <= rain_at y.rain i) && rain_at y.normal i <= rain_at z.normal i
        && rain_at z.rain i <= 1_000_000_000 && 0 <= rain_at z.normal i && rain_at z.normal i <= 1_000_000_000
        && (not (dry x.rain x.normal i) || dry y.rain y.normal i) && (not (dry y.rain y.normal i) || dry z.rain z.normal i))} =
    worst_at x i; keeps_def x.rain y.rain 1_000_000_000 i; keeps_def x.normal y.normal 1_000_000_000 i;
    rain_at_def x.rain i; rain_at_def x.normal i; rain_at_def y.rain i; rain_at_def y.normal i;
    at_def x.rain 1_000_000_000 i; at_def x.normal 1_000_000_000 i; at_def y.rain 1_000_000_000 i; at_def y.normal 1_000_000_000 i;
    dry_def x.rain x.normal i; dry_def y.rain y.normal i; dry_def z.rain z.normal i in
  rains w; rains (w + 1); rains (w + 2); rains (w + 3); worst_at x w;
  let (indices @ total) (u : unit) : {u : unit | (not (scanty x.rain x.normal w) || scanty y.rain y.normal w)
      && (not (scanty y.rain y.normal w) || scanty z.rain z.normal w)} =
    scanty_def x.rain x.normal w; scanty_def y.rain y.normal w; scanty_def z.rain z.normal w;
    four_def x.rain w; four_def x.normal w; four_def y.rain w; four_def y.normal w; four_def z.rain w; four_def z.normal w in
  indices ();
  low_spi_def x.spi w; low_spi_def y.spi w; low_spi_def z.spi w; spi_at_def x.spi w; spi_at_def y.spi w;
  keeps_def x.vci y.vci 10_000 w; keeps_def x.mai y.mai 100_000 w;
  trigger_def x.rain x.normal x.spi w; trigger_def y.rain y.normal y.spi w; trigger_def z.rain z.normal z.spi w;
  window_def x w; window_def y w; window_def z w;
  vci_level_def (at x.vci 10_000 w); vci_level_def (at y.vci 10_000 w); vci_level_def (at z.vci 10_000 w);
  mai_level_def (at x.mai 100_000 w); mai_level_def (at y.mai 100_000 w); mai_level_def (at z.mai 100_000 w);
  sown_level_def x.sown x.usual; sown_level_def y.sown y.usual; sown_level_def z.sown z.usual;
  let r = x.onset <= w && trigger x.rain x.normal x.spi w in let r' = y.onset <= w && trigger y.rain y.normal y.spi w in
  let r'' = z.onset <= w && trigger z.rain z.normal z.spi w in
  higher r (vci_level (at x.vci 10_000 w)) (mai_level (at x.mai 100_000 w)) (sown_level x.sown x.usual)
    r' (vci_level (at y.vci 10_000 w)) (mai_level (at y.mai 100_000 w)) (sown_level y.sown y.usual);
  higher r' (vci_level (at y.vci 10_000 w)) (mai_level (at y.mai 100_000 w)) (sown_level y.sown y.usual)
    r'' (vci_level (at z.vci 10_000 w)) (mai_level (at z.mai 100_000 w)) (sown_level z.sown z.usual)

(* In both directions, for a window: a certain class is that of every filling, and for one that is not there is a filling with
   another class. *)
let (window_same @ total) (x : {x : season | whole x}) (w : {w : window_number | window_certain x w}) (y : {y : season | fills x y w}) :
    {u : unit | window y w = window x w} = window_certain_def x w; between x w y
let (window_other @ total) (x : {x : season | whole x}) (w : {w : window_number | not (window_certain x w)}) :
    {y : season | fills x y w && not (window y w = window x w)} = window_certain_def x w; worst_fills x w; worst x

(* The same for the label of a week, where one filling is for all windows that have the week. *)
let (inside @ total) (x : {x : season | whole x}) (y : season) (w : {w : int | -3 <= w && w < 25 && fills_in x y w}) :
    {u : unit | in_season x 25 w <= in_season y 25 w && in_season y 25 w <= in_season (worst x) 25 w} =
  fills_in_def x y w; in_season_def x 25 w; in_season_def y 25 w; in_season_def (worst x) 25 w;
  if 0 <= w && w < 22 then between x w y else ()
let (label_between @ total) (x : {x : season | whole x}) (w : week_number) (y : {y : season | fills_week x y w}) :
    {u : unit | label x 25 w <= label y 25 w && label y 25 w <= label (worst x) 25 w} =
  fills_week_def x y w; inside x y (w - 3); inside x y (w - 2); inside x y (w - 1); inside x y w;
  let (is @ total) (s : season) : {u : unit | let a : int = in_season s 25 (w - 3) in let b : int = in_season s 25 (w - 2) in
      let c : int = in_season s 25 (w - 1) in let d : int = in_season s 25 w in let l : int = label s 25 w in
      a <= l && b <= l && c <= l && d <= l && (l = a || l = b || l = c || l = d)} =
    label_def s 25 w; let a = in_season s 25 (w - 3) in let b = in_season s 25 (w - 2) in let c = in_season s 25 (w - 1) in
    larger_def a b; larger_def (larger a b) c; larger_def (larger (larger a b) c) (in_season s 25 w) in
  is x; is y; is (worst x)
let (week_same @ total) (x : {x : season | whole x}) (w : {w : week_number | week_certain x w}) (y : {y : season | fills_week x y w}) :
    {u : unit | label y 25 w = label x 25 w} = week_certain_def x w; label_between x w y
let (week_other @ total) (x : {x : season | whole x}) (w : {w : week_number | not (week_certain x w)}) :
    {y : season | fills_week x y w && not (label y 25 w = label x 25 w)} =
  let y = worst x in week_certain_def x w; fills_week_def x y w;
  let (one @ total) (k : {k : int | k < 25}) : {u : unit | fills_in x y k} = fills_in_def x y k; if 0 <= k && k < 22 then worst_fills x k else () in
  one (w - 3); one (w - 2); one (w - 1); one w; y

(* {1 For each window and week of a season}  Windows 0 to 21 and weeks 0 to 24. *)

type marks = { windows : bool list; weeks : bool list }

let[@def] rec windows_from (x : season) (w : int) : bool list =
  if 0 <= w && w < 22 then window_certain x w :: windows_from x (w + 1) else []
[@@decreases let w : int = w in if 0 <= w && w < 22 then 22 - w else 0]
let[@def] rec weeks_from (x : season) (w : int) : bool list =
  if 0 <= w && w < 25 then week_certain x w :: weeks_from x (w + 1) else []
[@@decreases let w : int = w in if 0 <= w && w < 25 then 25 - w else 0]
let[@def] marks (x : season) : marks = { windows = windows_from x 0; weeks = weeks_from x 0 }

let[@def] rec mark_at (l : bool list) (n : int) = match l with [] -> false | b :: rest -> if n = 0 then b else mark_at rest (n - 1)
let rec (window_mark @ total) (x : season) (w : {w : int | 0 <= w && w <= 22}) (k : {k : int | w <= k && k < 22}) :
    {u : unit | mark_at (windows_from x w) (k - w) = window_certain x k} =
  windows_from_def x w; mark_at_def (windows_from x w) (k - w); if k = w then () else window_mark x (w + 1) k
[@@decreases let w : int = w in 22 - w]
let rec (week_mark @ total) (x : season) (w : {w : int | 0 <= w && w <= 25}) (k : {k : int | w <= k && k < 25}) :
    {u : unit | mark_at (weeks_from x w) (k - w) = week_certain x k} =
  weeks_from_def x w; mark_at_def (weeks_from x w) (k - w); if k = w then () else week_mark x (w + 1) k
[@@decreases let w : int = w in 25 - w]

(* The worst season is worked out once. *)
let (find @ total) (x : season) : {m : marks | m === marks x} =
  let y : {y : season | y === worst x} = worst x in
  let rec (windows @ total) (w : {w : int | 0 <= w && w <= 22}) : {l : bool list | l === windows_from x w} =
    ghost_ (windows_from_def x w); if w < 22 then begin ghost_ (window_certain_def x w);
      let b : {b : bool | b = window_certain x w} = window y w = window x w in b :: windows (w + 1) end else []
  [@@decreases let w : int = w in 22 - w] in
  let rec (weeks @ total) (w : {w : int | 0 <= w && w <= 25}) : {l : bool list | l === weeks_from x w} =
    ghost_ (weeks_from_def x w); if w < 25 then begin ghost_ (week_certain_def x w);
      let b : {b : bool | b = week_certain x w} = label y 25 w = label x 25 w in b :: weeks (w + 1) end else []
  [@@decreases let w : int = w in 25 - w] in
  ghost_ (marks_def x); { windows = windows 0; weeks = weeks 0 }
