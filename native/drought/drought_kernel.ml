(* The code that ships. Every result is proved equal to its definition in
   [Drought_spec]. *)
open Drought_spec

let (read @ total) (s : int iarray) (most : int) (i : int) : {v : int | v = at s most i} =
  ghost_ (at_def s most i);
  if 0 <= i && i < Iarray.length s then
    let v = Iarray.Refined.get s i in
    if 0 <= v && v <= most then v else -1
  else -1

let (read_rain @ total) (s : int iarray) (w : int) :
    {v : int | v = rain_at s w && -1 <= v && v <= 1_000_000_000} =
  ghost_ (rain_at_def s w; at_def s 1_000_000_000 w);
  read s 1_000_000_000 w

let (read_spi @ total) (s : int iarray) (i : int) : {v : int | v = spi_at s i} =
  ghost_ (spi_at_def s i);
  if 0 <= i && i < Iarray.length s then
    let v = Iarray.Refined.get s i in
    if -100_000 <= v && v <= 100_000 then v else -1_000_000
  else -1_000_000

let (is_dry @ total) (rain : int iarray) (normal : int iarray) (w : int) : {b : bool | b = dry rain normal w} =
  ghost_ (dry_def rain normal w);
  let r = read_rain rain w in
  let n = read_rain normal w in
  0 <= r && 0 <= n && 2 * r < n

let (four_weeks @ total) (s : int iarray) (w : int) :
    {t : int | t = four s w && -1 <= t && t <= 4_000_000_000} =
  ghost_ (four_def s w);
  let a = read_rain s w in
  let b = read_rain s (w + 1) in
  let c = read_rain s (w + 2) in
  let d = read_rain s (w + 3) in
  if a < 0 || b < 0 || c < 0 || d < 0 then -1 else a + b + c + d

let (is_scanty @ total) (rain : int iarray) (normal : int iarray) (w : int) :
    {b : bool | b = scanty rain normal w} =
  ghost_ (scanty_def rain normal w);
  let r = four_weeks rain w in
  let n = four_weeks normal w in
  0 <= r && 0 < n && 5 * r <= 2 * n

let (triggered @ total) (rain : int iarray) (normal : int iarray) (spi : int iarray) (w : int) :
    {b : bool | b = trigger rain normal spi w} =
  ghost_ (trigger_def rain normal spi w; low_spi_def spi w);
  let x = read_spi spi w in
  (is_dry rain normal w && is_dry rain normal (w + 1) && is_dry rain normal (w + 2)
   && is_dry rain normal (w + 3))
  || is_scanty rain normal w || (-1_000_000 < x && x < -1_500)

let (vci @ total) (x : int) : {l : int | l = vci_level x} =
  ghost_ (vci_level_def x);
  if x < 0 then 0 else if x < 4_000 then 2 else if x < 6_000 then 1 else 0

let (mai @ total) (x : int) : {l : int | l = mai_level x} =
  ghost_ (mai_level_def x);
  if x < 0 then 0 else if x <= 5_000 then 2 else if x <= 7_500 then 1 else 0

let (sown_land @ total) (sown : extent) (usual : extent) : {l : int | l = sown_level sown usual} =
  ghost_ (sown_level_def sown usual);
  if sown < 0 || usual <= 0 then 0
  else if 4 * sown <= 3 * usual then 2
  else if 20 * sown < 17 * usual then 1
  else 0

let[@inline] (one @ total) (b : bool) : {k : int | k = one_if b} = ghost_ (one_if_def b); if b then 1 else 0

let (how_many @ total) (k : int) (a : int) (b : int) (c : int) : {n : int | n = at_least k a b c} =
  ghost_ (at_least_def k a b c);
  one (k <= a) + one (k <= b) + one (k <= c)

let (classify @ total) (t : bool) (a : int) (b : int) (c : int) : {k : int | k = class_of t a b c} =
  ghost_ (class_of_def t a b c);
  if t = false then 0
  else
    let affected = how_many 1 a b c in
    if 2 <= how_many 2 a b c && affected = 3 then 3 else if 2 <= affected then 2 else 1

let (window_class @ total) (x : season) (w : int) : {k : int | k = window x w} =
  ghost_ (window_def x w);
  if x.onset < 0 then 0
  else
    let t = x.onset <= w && triggered x.rain x.normal x.spi w in
    classify t (vci (read x.vci 10_000 w)) (mai (read x.mai 100_000 w)) (sown_land x.sown x.usual)

let (inside @ total) (x : season) (n : int) (w : int) : {k : int | k = in_season x n w} =
  ghost_ (in_season_def x n w);
  if 0 <= w && w <= n - 4 then window_class x w else 0

let[@inline] (worse @ total) (a : int) (b : int) : {m : int | m = larger a b} =
  ghost_ (larger_def a b);
  if a < b then b else a

let (week @ total) (x : season) (n : int) (w : int) : {k : int | k = label x n w} =
  ghost_ (label_def x n w);
  worse (worse (worse (inside x n (w - 3)) (inside x n (w - 2))) (inside x n (w - 1))) (inside x n w)

let rec (all_weeks @ total) (x : season) (n : weeks) (w : weeks) : {l : int list | l === labels x n w} =
  ghost_ (labels_def x n w);
  if w < n then
    let k = week x n w in
    let rest = all_weeks x n (w + 1) in
    k :: rest
  else []
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

let rec (all_windows @ total) (x : season) (n : weeks) (w : weeks) : {l : int list | l === windows x n w} =
  ghost_ (windows_def x n w);
  if w + 3 < n then
    let k = window_class x w in
    let rest = all_windows x n (w + 1) in
    k :: rest
  else []
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

let rec (run_length @ total) (x : season) (n : weeks) (c : int) (w : weeks) :
    {l : int | l = longest x n c w} =
  ghost_ (longest_def x n c w; dry_after_onset_def x w);
  if w < n then
    if 0 <= x.onset && x.onset <= w && is_dry x.rain x.normal w then run_length x n (c + 1) (w + 1)
    else worse c (run_length x n 0 (w + 1))
  else c
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

let (spell @ total) (x : season) (n : weeks) : {l : int | l = dry_spell x n} =
  ghost_ (dry_spell_def x n);
  let l = run_length x n 0 0 in
  if 4 <= l then l else 0
