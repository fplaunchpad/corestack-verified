(* The code for the onset. For each day and row there is an array with the rain from each column to the last one, so that a row of a box is one
   number less another one. *)
open Borrow_iarray
open Numbers
open Sums
open Common_spec
open Common
open Onset_spec

(* {1 The rain of each row, from each column on} *)

type tail = { of_strip : strip; width : int }
let[@def] is_tail : tail @ total immutable -> (int -> int -> bool) @ total = fun k c v -> v = sum (rain_heard k.of_strip) c k.width
type picture = { p_b : bytes; p_j : job; t : int }
let[@def] is_row : picture @ total immutable -> (int -> int iarray -> bool) @ total = fun k r v ->
  Iarray.length v = k.p_j.across + 1 && Fill.every (is_tail { of_strip = strip k.p_b k.p_j k.t r; width = k.p_j.across }) v 0 (k.p_j.across + 1)
type whole = { w_b : bytes; w_j : job }
let[@def] is_picture : whole @ total immutable -> (int -> int iarray iarray -> bool) @ total = fun k t v -> Iarray.length v = k.w_j.down && Fill.every (is_row { p_b = k.w_b; p_j = k.w_j; t }) v 0 k.w_j.down

(* Arrays of the right lengths, whatever they hold. *)
type rooms = { one_row : int iarray; one_picture : int iarray iarray; all_days : int iarray iarray iarray }

let[@inline] (heard_of @ total) (s : string) (k : {k : strip | k.in_file === View.contents s} @ ghost) (m : {m : int | m = k.marks_from}) (a : {a : int | a = k.rain_from}) (c : int) :
    {v : int | v = rain_heard k c} =
  ghost_ (rain_heard_def k c);
  if num_of s (m + c) = 1 then (let v = num_of s (a + c) in if v = -1 then 0 else v) else 0

let rec (tails @ total) (s : string) (k : {k : tail | k.of_strip.in_file === View.contents s && 0 <= k.width} @ ghost) (n : {n : int | n = k.width}) (m : {m : int | m = k.of_strip.marks_from})
    (a : {a : int | a = k.of_strip.rain_from}) (c : {c : int | 0 <= c && c <= n}) (sum_ : {v : int | v = sum (rain_heard k.of_strip) c k.width})
    (r : {r : int Owned_array.t | Iarray.length (Owned_array.contents r) = n + 1 && Fill.every (is_tail k) (Owned_array.contents r) c (n + 1)} @ unique) :
    {r : int Owned_array.t | Iarray.length (Owned_array.contents r) = n + 1 && Fill.every (is_tail k) (Owned_array.contents r) 0 (n + 1)} @ unique =
  if c = 0 then r
  else begin
    let i = c - 1 in
    ghost_ (sum_def (rain_heard k.of_strip) i k.width);
    let v = heard_of s (ghost_ k.of_strip) m a i + sum_ in
    ghost_ (is_tail_def k i v);
    tails s k n m a i v (Arrays.put is_tail k (n + 1) i r v)
  end
[@@decreases let c : int = c in c]

let (row_of @ total) (s : string) (k : {k : picture | k.p_b === View.contents s && 1 <= k.p_j.across && k.p_j.across <= 1_000} @ ghost)
    (w : {w : int | w = k.p_j.across}) (m : {m : int | m = marks_at k.p_j}) (a : {a : int | a = rain_at k.p_j + k.t * cells k.p_j}) (r : int)
    (room : {t : int iarray | Iarray.length t = w + 1}) : {v : int iarray | is_row k r v} =
  let z = ghost_ (strip k.p_b k.p_j k.t r) in
  ghost_ (strip_def k.p_b k.p_j k.t r);
  let t = ghost_ { of_strip = z; width = k.p_j.across } in
  ghost_ (sum_def (rain_heard z) w w; is_tail_def t w 0; Fill.every_def (is_tail t) room (w + 1) (w + 1));
  let start = Arrays.put is_tail t (w + 1) w (Owned_array.of_iarray room) 0 in
  let v = Owned_array.into_iarray (tails s t w (m + r * w) (a + r * w) w 0 start) in
  ghost_ (is_row_def k r v); v

let (picture_of @ total) (s : string) (k : {k : whole | k.w_b === View.contents s && 1 <= k.w_j.across && k.w_j.across <= 1_000 && 0 <= k.w_j.down} @ ghost)
    (w : {w : int | w = k.w_j.across}) (h : {h : int | h = k.w_j.down}) (m : {m : int | m = marks_at k.w_j}) (a : {a : int | a = rain_at k.w_j}) (n : {n : int | n = cells k.w_j}) (t : int)
    (room : {t : int iarray | Iarray.length t = w + 1}) (rooms : {t : int iarray iarray | Iarray.length t = h}) : {v : int iarray iarray | is_picture k t v} =
  let p = ghost_ { p_b = k.w_b; p_j = k.w_j; t } in
  let from = a + t * n in
  let v = Arrays.table is_row p h (fun r -> row_of s p w m from r room) rooms in
  ghost_ (is_picture_def k t v); v

(* {1 The box} *)

type sides = { lo : int; hi : int }

(* A row of the box: the rain from its first column on less that from behind its last one on. *)
let[@inline] (part_of @ total) (z : whole @ ghost) (t : int @ ghost) (v : {v : int iarray iarray | is_picture z t v}) (x : {x : box | x.of_file === z.w_b && x.of_job === z.w_j && x.image = t} @ ghost)
    (from : {f : int | f = x.from && 0 <= f}) (upto : {u : int | u = x.upto && from <= u && u <= z.w_j.across}) (r : {r : int | 0 <= r && r < z.w_j.down}) : {n : int | n = row_rain x r} =
  ghost_ (is_picture_def z t v);
  let row = Iarray.Refined.get v r in
  ghost_ (
    let p = { p_b = z.w_b; p_j = z.w_j; t } in let w = z.w_j.across in
    Fill.every_at (is_row p) v r 0 z.w_j.down; is_row_def p r row;
    let f = strip z.w_b z.w_j t r in let l = { of_strip = f; width = w } in
    Fill.every_at (is_tail l) row from 0 (w + 1); Fill.every_at (is_tail l) row upto 0 (w + 1); is_tail_def l from (Iarray.Refined.get row from); is_tail_def l upto (Iarray.Refined.get row upto);
    row_rain_def x r; split (rain_heard f) from upto w);
  Iarray.Refined.get row from - Iarray.Refined.get row upto

(* The settings of the search for one cell. [m] is how many cells count. *)
type here = { hy : int; hr : int; hc : int; limit : int; m : int; rows : sides; cols : sides }
let[@def] is_frame (k : spot) (h : here) =
  h.hr = k.r && h.hc = k.c && h.limit = k.least && h.rows.lo = low_side k.r && h.rows.hi = high_side k.r k.q.down && h.cols.lo = low_side k.c && h.cols.hi = high_side k.c k.q.across
let[@def] is_here (k : spot) (h : here) = h.hy = k.year && is_frame k h

let (counted_same @ total) (k : spot) (d : int) (e : int) : {u : unit | counted k d = counted k e} =
  counted_def k d; counted_def k e; let x = box_of k d in let y = box_of k e in box_of_def k d; box_of_def k e;
  if low_side k.r < 0 then () else ();
  low_side_def k.r; larger_def 0 (k.r - 10);
  same (row_count x) (row_count y) (low_side k.r) (high_side k.r k.q.down) (fun r ->
    row_count_def x r; row_count_def y r; low_side_def k.c; larger_def 0 (k.c - 10);
    let a = strip k.f k.q x.image r in let b = strip k.f k.q y.image r in
    strip_def k.f k.q x.image r; strip_def k.f k.q y.image r;
    same (is_heard a) (is_heard b) x.from x.upto (fun c -> is_heard_def a c; is_heard_def b c))

(* A spot of the part, and pictures of all its days. [n] is how many days there are. *)
let[@def] is_place (z : whole) (k : spot) : bool @ ghost = ghost_ (
  k.f === z.w_b && k.q === z.w_j && 0 <= k.r && k.r < z.w_j.down && 0 <= k.c && k.c < z.w_j.across && z.w_j.down <= 1_000 && z.w_j.across <= 1_000)
let[@def] is_spot (z : whole) (n : int) (k : spot) : bool @ ghost = ghost_ (is_place z k && 0 <= k.year && k.year <= 119 && 117 * k.year + 117 <= n)

let (fallen_of @ total) (z : whole @ ghost) (n : int @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = n && Fill.every (is_picture z) v 0 n})
    (k : {k : spot | is_spot z n k} @ ghost) (h : {h : here | is_here k h}) (d : {d : int | 0 <= d && d <= 116}) : {v : int | v = fallen k d} =
  let t = 117 * h.hy + d in
  let x = ghost_ (box_of k d) in
  ghost_ (is_spot_def z n k; is_place_def z k; is_here_def k h; is_frame_def k h; box_of_def k d; fallen_def k d; Fill.every_at (is_picture z) days t 0 n;
    low_side_def k.r; larger_def 0 (k.r - 10); high_side_def k.r k.q.down; smaller_def k.q.down (k.r + 11);
    low_side_def k.c; larger_def 0 (k.c - 10); high_side_def k.c k.q.across; smaller_def k.q.across (k.c + 11));
  let v = Iarray.Refined.get days t in
  let f = ghost_ (row_rain x) in
  ghost_ (sum_def f h.rows.hi h.rows.hi);
  Sums.total f h.rows.lo h.rows.hi (fun r -> part_of z t v x h.cols.lo h.cols.hi r) h.rows.hi 0

let (wet_of @ total) (z : whole @ ghost) (n : int @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = n && Fill.every (is_picture z) v 0 n})
    (k : {k : spot | is_spot z n k} @ ghost) (h : {h : here | is_here k h && h.m = counted k 0}) (d : {d : int | 0 <= d && d <= 116}) : {v : bool | v = is_wet k d} =
  ghost_ (is_wet_def k d; is_here_def k h; is_frame_def k h; counted_same k d 0);
  0 < h.m && h.limit * h.m <= fallen_of z n days k h d

(* [before] says whether the day before [d] is wet, so that no day is added up twice. *)
let rec (first_of @ total) (wet : (int -> bool) @ total ghost) (is : ((d : {d : int | 0 <= d && d <= 116}) -> {v : bool | v = wet d}) @ total) (d : {d : int | 1 <= d && d <= 117})
    (before : {v : bool | v = wet (d - 1)}) : {f : int | f = first wet d && d <= f && f <= 117} =
  ghost_ (first_def wet d);
  if d = 117 then 117 else begin let on = is d in if before && on then d else first_of wet is (d + 1) on end
[@@decreases let d : int = d in 117 - d]

let (search_of @ total) (z : whole @ ghost) (n : int @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = n && Fill.every (is_picture z) v 0 n})
    (k : {k : spot | is_spot z n k} @ ghost) (h : {h : here | is_here k h && h.m = counted k 0}) (e : {e : int | 15 <= e}) : {f : found | f === search k e && 15 <= f.day && f.day <= 116} =
  ghost_ (search_def k e; is_here_def k h; is_frame_def k h; smaller_def e 116);
  if h.limit = -1 then { day = (if e < 116 then e else 116); mark = 2 }
  else if 116 < e then { day = 116; mark = 3 }
  else begin
    let w = ghost_ (is_wet k) in
    let is (d : {d : int | 0 <= d && d <= 116}) : {v : bool | v = w d} = wet_of z n days k h d in
    let f = first_of w is e (is (e - 1)) in
    if f <= 116 then { day = f; mark = 1 } else { day = e; mark = 3 }
  end

(* {1 The Kerala days} *)

let (kerala_of @ total) (s : string) (j : job) (y : int) : {d : int | d = kerala (View.contents s) j y && 15 <= d && d <= 117} =
  let k = ghost_ { b = View.contents s; j; y } in
  let from = marks_at j + j.marks + 1_404 * y in
  let w = ghost_ (wet_in_kerala k) in
  let is (d : {d : int | 0 <= d && d <= 116}) : {v : bool | v = w d} =
    let at = from + 12 * d in
    let q = ghost_ { file = View.contents s; at } in
    let f = ghost_ (is_heavy q) in
    ghost_ (wet_in_kerala_def k d; stations_at_def j; sum_def f 12 12);
    6 <= Sums.total f 0 12 (fun i -> ghost_ (is_heavy_def q i); if 15_000 <= num_of s (at + i) then 1 else 0) 12 0 in
  ghost_ (kerala_def (View.contents s) j y);
  first_of w is 15 (is 14)

(* The Kerala days of the years from [y] up to and without [n]. *)
let[@def] rec are_dates (b : bytes) (j : job) (y : int) (n : int) (l : int list) =
  match l with [] -> n <= y | d :: later -> y < n && d = kerala b j y && 15 <= d && d <= 117 && are_dates b j (y + 1) n later
let rec (dates_of @ total) (s : string) (j : job) (y : {y : int | 0 <= y}) (n : int) : {l : int list | are_dates (View.contents s) j y n l} =
  if y < n then begin
    let d = kerala_of s j y in let l = d :: dates_of s j (y + 1) n in ghost_ (are_dates_def (View.contents s) j y n l); l end
  else begin let l : int list = [] in ghost_ (are_dates_def (View.contents s) j y n l); l end
[@@decreases let y : int = y in let n : int = n in if y < n then n - y else 0]
let rec (dates_ok @ total) (b : bytes @ ghost) (j : job) (y : {y : int | 0 <= y}) (n : int) (l : {l : int list | are_dates b j y n l}) : {t : bool | t = dates_right b j y n} =
  ghost_ (are_dates_def b j y n l; dates_right_def b j y n);
  match l with [] -> true | d :: later -> if d <= 116 then dates_ok b j (y + 1) n later else false

(* {1 The lags and their median} *)

let[@inline] (in_year @ total) (k : spot) (y : int) : {q : spot | q === { k with year = y }} = { k with year = y }

let (marks_same @ total) (k : spot) (y : int) : {u : unit | counted { k with year = y } 0 = counted k 0} =
  let g = { k with year = y } in counted_def g 0; counted_def k 0; box_of_def g 0; box_of_def k 0; let x = box_of g 0 in let z = box_of k 0 in
  low_side_def k.r; larger_def 0 (k.r - 10); low_side_def k.c; larger_def 0 (k.c - 10);
  same (row_count x) (row_count z) (low_side k.r) (high_side k.r k.q.down) (fun r ->
    row_count_def x r; row_count_def z r;
    let a = strip k.f k.q x.image r in let b = strip k.f k.q z.image r in strip_def k.f k.q x.image r; strip_def k.f k.q z.image r;
    same (is_heard a) (is_heard b) x.from x.upto (fun c -> is_heard_def a c; is_heard_def b c))

let rec (lags_of @ total) (z : whole @ ghost) (n : int @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = n && Fill.every (is_picture z) v 0 n})
    (k : {k : spot | is_place z k} @ ghost) (h : {h : here | is_frame k h && h.m = counted k 0}) (w : {w : int | 0 <= w && w <= 1_600}) (y : {y : int | 0 <= y})
    (m : {m : int | y <= m && m <= 119 && 117 * m <= n}) (l : {l : int list | are_dates k.f k.q y (m + 1) l}) : {r : int list | r === lags k w y m} =
  ghost_ (lags_def k w y m; are_dates_def k.f k.q y (m + 1) l);
  match l with
  | [] -> []
  | kd :: later ->
    if y < m then begin
      let g = ghost_ { k with year = y } in
      let there = { h with hy = y } in
      ghost_ (is_frame_def k h; is_frame_def g there; is_here_def g there; marks_same k y; is_place_def z k; is_place_def z g; is_spot_def z n g);
      let f = search_of z n days g there (kd + w) in
      (f.day - kd) :: lags_of z n days k h w (y + 1) m later
    end else []

let rec (at_most_of @ total) (l : int list) (v : int) (n : int) (all : {a : int | a = n + at_most l v} @ ghost) : {r : int | r = all} =
  ghost_ (at_most_def l v); match l with [] -> n | x :: later -> at_most_of later v (if x <= v then n + 1 else n) (ghost_ all)
let rec (ranked_of @ total) (l : int list) (k : int) (v : {v : int | 0 <= v && v <= 116}) : {r : int | r = ranked l k v && 0 <= r && r <= 116} =
  ghost_ (ranked_def l k v); if v = 116 then 116 else if k <= at_most_of l v 0 (ghost_ (at_most l v)) then v else ranked_of l k (v + 1)
[@@decreases let v : int = v in 116 - v]
let (twice_usual_of @ total) (l : int list) (n : int) : {r : int | r = twice_usual l n && 0 <= r && r <= 232} =
  ghost_ (twice_usual_def l n); if n <= 0 then 0 else ranked_of l (Int.Refined.div (n + 1) 2) 0 + ranked_of l (Int.Refined.div (n + 2) 2) 0

(* {1 One cell} *)

let (up_small @ total) (n : {n : int | n <= 1_600}) (d : {d : int | 1 <= d && d <= 400}) : {u : unit | 0 <= up n d && up n d <= 1_600} =
  up_def n d; if n <= 0 then () else begin let q = Rounding.divide Rounding.Down (n + d - 1) d in Rounding.rounds_def Rounding.Down (n + d - 1) d q; Rounding.Exact.down_def (n + d - 1) d q;
    if q < 0 then () else if 1_600 < q then () else () end

(* How many cells of the box count. *)
let (counted_of @ total) (s : string) (k : {k : spot | k.f === View.contents s && 0 <= k.r && 0 <= k.c} @ ghost) (h : {h : here | is_frame k h && h.rows.lo <= h.rows.hi && h.cols.lo <= h.cols.hi}) (m : {m : int | m = marks_at k.q})
    (w : {w : int | w = k.q.across}) : {v : int | v = counted k 0} =
  let x = ghost_ (box_of k 0) in
  let f = ghost_ (row_count x) in
  ghost_ (box_of_def k 0; counted_def k 0; is_frame_def k h; low_side_def k.r; larger_def 0 (k.r - 10); low_side_def k.c; larger_def 0 (k.c - 10));
  ghost_ (sum_def f h.rows.hi h.rows.hi);
  Sums.total f h.rows.lo h.rows.hi (fun r ->
      let y = ghost_ (strip k.f k.q x.image r) in
      let g = ghost_ (is_heard y) in
      let from = m + r * w in
      ghost_ (row_count_def x r; strip_def k.f k.q x.image r; sum_def g h.cols.hi h.cols.hi);
      Sums.total g h.cols.lo h.cols.hi (fun c -> ghost_ (is_heard_def y c); if num_of s (from + c) = 1 then 1 else 0) h.cols.hi 0) h.rows.hi 0

(* [dates] are the Kerala days up to that of the season, which is year [n]. *)
type grid = {j : job | 0 <= j.row && j.row <= 4_000 && 1 <= j.down && j.down <= 1_000 && 1 <= j.across && j.across <= 1_000}
type season = {n : int | 0 <= n && n <= 119}
let (onset_of @ total) (n : season) (z : whole @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = 117 * n + 117 && Fill.every (is_picture z) v 0 (117 * n + 117)})
    (s : string) (j : {j : grid | z.w_b === View.contents s && z.w_j === j}) (g : {g : setting | setting_right g})
    (dates : {l : int list | are_dates (View.contents s) j 0 (n + 1) l}) (kd : {d : int | d = kerala (View.contents s) j n && 15 <= d && d <= 116})
    (r : {r : int | 0 <= r && r < j.down}) (c : {c : int | 0 <= c && c < j.across}) : {o : onset | o === onset (View.contents s) j g n r c && 15 <= o.found.day && o.found.day <= 116} =
  let k = ghost_ { f = View.contents s; q = j; year = n; r; c; least = g.limit } in
  let rows = { lo = (if 0 < r - 10 then r - 10 else 0); hi = (if j.down < r + 11 then j.down else r + 11) } in
  let cols = { lo = (if 0 < c - 10 then c - 10 else 0); hi = (if j.across < c + 11 then j.across else c + 11) } in
  let h0 = { hy = n; hr = r; hc = c; limit = g.limit; m = 0; rows; cols } in
  ghost_ (is_frame_def k h0; low_side_def r; low_side_def c; larger_def 0 (r - 10); larger_def 0 (c - 10); high_side_def r j.down; high_side_def c j.across; smaller_def j.down (r + 11); smaller_def j.across (c + 11));
  let from = regions_at j + j.regions in
  ghost_ (marks_at_def j);
  let m = counted_of s k h0 from j.across in
  let h = { h0 with m } in
  ghost_ (is_frame_def k h; is_here_def k h; is_place_def z k; is_spot_def z (117 * n + 117) k; setting_right_def g; way_def (j.row + r) g.speed);
  let w = up_of (1_599 - 2 * (j.row + r)) (10 * g.speed) in
  ghost_ (up_small (1_599 - 2 * (j.row + r)) (10 * g.speed));
  let lags = lags_of z (117 * n + 117) days k h w 0 n dates in
  let u = twice_usual_of lags n in
  let more = up_of (u - 2 * g.margin) 2 in
  ghost_ (up_small (u - 2 * g.margin) 2; larger_def w more; onset_def (View.contents s) j g n r c);
  let e = kd + (if w < more then more else w) in
  { e; found = search_of z (117 * n + 117) days k h e }

(* {1 What is refused} *)

let (job_from @ total) (s : string) : {j : job | j === job_of (View.contents s)} =
  ghost_ (job_of_def (View.contents s));
  { years = num_of s 1; season = num_of s 2; row = num_of s 3; col = num_of s 4; down = num_of s 5; across = num_of s 6; regions = num_of s 7; marks = num_of s 8; lines = num_of s 9;
    rain_years = num_of s 10; rain_days = num_of s 11; rain_cells = num_of s 12; station_years = num_of s 13; station_days = num_of s 14; stations = num_of s 15 }

let (fits_of @ total) (s : string) (j : job) : {t : bool | t = fits (View.contents s) j} =
  ghost_ (fits_def (View.contents s) j);
  let n = count_of s in
  16 <= n && Int.Refined.rem (View.length s) 8 = 0
  && 0 <= j.lines && 0 <= j.regions && 0 <= j.marks && 0 <= j.rain_years && 0 <= j.rain_days && 0 <= j.rain_cells && 0 <= j.station_years && 0 <= j.station_days && 0 <= j.stations
  && Bigint.equal (Bigint.of_int n) (Size.wanted j)

let rec (marks_fit_of @ total) (s : string) (j : job) (regions : {i : int | i = regions_at j}) (marks : {i : int | i = marks_at j}) (p : int) (n : int) : {t : bool | t = marks_fit (View.contents s) j p n} =
  ghost_ (marks_fit_def (View.contents s) j p n);
  if 0 <= p && p < n then begin
    let g = num_of s (regions + p) in let m = num_of s (marks + p) in
    ghost_ (flag_def m);
    if 0 <= g && g <= 7 && (m = 0 || (m = 1 && g <> 0)) then marks_fit_of s j regions marks (p + 1) n else false end
  else true
[@@decreases let p : int = p in let n : int = n in if 0 <= p && p < n then n - p else 0]

let (setting_of @ total) (s : string) (g : int) : {q : setting | q === setting (View.contents s) g} =
  ghost_ (setting_def (View.contents s) g); { limit = num_of s (13 + 3 * g); speed = num_of s (14 + 3 * g); margin = num_of s (15 + 3 * g) }

let rec (table_ok @ total) (s : string) (g : int) : {t : bool | t = table_right (View.contents s) g} =
  ghost_ (table_right_def (View.contents s) g);
  if 1 <= g && g <= 7 then setting_right (setting_of s g) && table_ok s (g + 1) else true
[@@decreases let g : int = g in if 1 <= g && g <= 7 then 8 - g else 0]
let rec (setting_in @ total) (b : bytes) (g : {g : int | 1 <= g && table_right b g}) (k : {k : int | g <= k && k <= 7}) : {u : unit | setting_right (setting b k)} =
  table_right_def b g; if k = g then () else setting_in b (g + 1) k
[@@decreases let g : int = g in let k : int = k in k - g]
let rec (region_in @ total) (b : bytes) (j : job) (p : {p : int | 0 <= p}) (n : {n : int | marks_fit b j p n}) (k : {k : int | p <= k && k < n}) :
    {u : unit | 0 <= num b (regions_at j + k) && num b (regions_at j + k) <= 7} =
  marks_fit_def b j p n; if k = p then () else region_in b j (p + 1) n k
[@@decreases let p : int = p in let k : int = k in k - p]

(* The answer to a file that is accepted needs the Kerala days, and these are the last thing to be looked at. *)
type checked = Wrong of int | Right of int list
let[@def] is_checked (b : bytes) (j : job) (c : checked) : bool @ ghost = ghost_ (
  match c, refused b j with Wrong why, Some reason -> why = reason | Right l, None -> are_dates b j 0 j.years l | _ -> false)

let (check @ total) (s : string) (j : {j : job | j === job_of (View.contents s)}) : {c : checked | is_checked (View.contents s) j c} =
  let b = ghost_ (View.contents s) in
  ghost_ (refused_def b j);
  let wrong (why : {w : int | refused b j === Some w}) : {c : checked | is_checked b j c} = ghost_ (is_checked_def b j (Wrong why)); Wrong why in
  if not (fits_of s j) then wrong 0
  else if not (1 <= j.years && j.years <= 120 && 1_981 <= j.season && j.season <= 1_980 + j.years) then wrong 1
  else if not (on_grid j.row j.col j.down j.across) then wrong 2
  else begin
    let n = j.down * j.across in
    let regions = 16 + 3 * j.lines in let marks = regions + j.regions in
    ghost_ (cells_def j; cells_right_def b j; regions_at_def j; marks_at_def j; stations_at_def j);
    if not (j.regions = n && j.marks = n && marks_fit_of s j regions marks 0 n) then wrong 3
    else if not (j.lines = 7 && table_ok s 1) then wrong 4
    else if not (j.rain_years = j.years && j.rain_days = 117 && j.rain_cells = n && j.station_years = j.years && j.station_days = 117 && j.stations = 12) then wrong 5
    else if not (all_in_of s (-1) 2_000_000 (marks + j.marks) (count_of s)) then wrong 6
    else begin
      let l = dates_of s j 0 j.years in
      if not (dates_ok (ghost_ b) j 0 j.years l) then wrong 7 else begin ghost_ (is_checked_def b j (Right l)); Right l end
    end
  end

(* {1 The lines} *)

let rec (first_dates @ total) (b : bytes @ ghost) (j : job) (y : {y : int | 0 <= y}) (n : int @ ghost) (l : {l : int list | are_dates b j y n l}) (m : {m : int | y <= m && m <= n}) :
    {r : int list | are_dates b j y m r} =
  ghost_ (are_dates_def b j y n l);
  match l with
  | d :: later when y < m -> let r = d :: first_dates b j (y + 1) (ghost_ n) later m in ghost_ (are_dates_def b j y m r); r
  | _ -> let r : int list = [] in ghost_ (are_dates_def b j y m r); r

let rec (date_at @ total) (b : bytes @ ghost) (j : job) (y : {y : int | 0 <= y}) (n : int @ ghost) (l : {l : int list | are_dates b j y n l}) (m : {m : int | y <= m && m < n}) :
    {d : int | d = kerala b j m && 15 <= d && d <= 117} =
  ghost_ (are_dates_def b j y n l);
  match l with
  | [] -> 15
  | d :: later -> if y = m then d else date_at b j (y + 1) (ghost_ n) later m
let rec (date_in @ total) (b : bytes) (j : job) (y : {y : int | 0 <= y}) (n : {n : int | dates_right b j y n}) (m : {m : int | y <= m && m < n}) : {u : unit | kerala b j m <= 116} =
  dates_right_def b j y n; if y = m then () else date_in b j (y + 1) n m
[@@decreases let y : int = y in let m : int = m in m - y]

let (cell_line_of @ total) (n : season) (z : whole @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = 117 * n + 117 && Fill.every (is_picture z) v 0 (117 * n + 117)})
    (s : string) (j : {j : grid | z.w_b === View.contents s && z.w_j === j && table_right (View.contents s) 1 && marks_fit (View.contents s) j 0 (j.down * j.across)})
    (dates : {l : int list | are_dates (View.contents s) j 0 (n + 1) l}) (kd : {d : int | d = kerala (View.contents s) j n && 15 <= d && d <= 116}) (from : {p : int | p = regions_at j})
    (r : {r : int | 0 <= r && r < j.down}) (c : {c : int | 0 <= c && c < j.across}) : {l : line | l === cell_line (View.contents s) j n r c} =
  let b = ghost_ (View.contents s) in
  let p = r * j.across + c in
  ghost_ (cell_line_def b j n r c);
  ghost_ (Place.inside r c j.down j.across; region_in b j 0 (j.down * j.across) p);
  let g = num_of s (from + p) in
  if g = 0 then Nothing
  else begin
    ghost_ (setting_in b 1 g);
    let o = onset_of n z days s j (setting_of s g) dates kd r c in
    let d = o.found.day in
    ghost_ (week_def d; big_def [o.e; d; week d; o.found.mark]);
    Numbers [Bigint.of_int o.e; Bigint.of_int d; Bigint.of_int (19 + Int.Refined.div d 7); Bigint.of_int o.found.mark]
  end

(* From the last cell to the first. [row_all] and [all] are the lines of the whole row and part. *)
let rec (row_lines_of @ total) (n : season) (z : whole @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = 117 * n + 117 && Fill.every (is_picture z) v 0 (117 * n + 117)})
    (s : string) (j : {j : grid | z.w_b === View.contents s && z.w_j === j && table_right (View.contents s) 1 && marks_fit (View.contents s) j 0 (j.down * j.across)})
    (dates : {l : int list | are_dates (View.contents s) j 0 (n + 1) l}) (kd : {d : int | d = kerala (View.contents s) j n && 15 <= d && d <= 116}) (from : {p : int | p = regions_at j})
    (r : {r : int | 0 <= r && r < j.down}) (rest : line list @ ghost) (c : {c : int | 0 <= c && c <= j.across}) (l : {l : line list | l === row_lines (View.contents s) j n r c rest}) :
    {l : line list | l === row_lines (View.contents s) j n r 0 rest} =
  if c = 0 then l
  else begin
    let i = c - 1 in
    ghost_ (row_lines_def (View.contents s) j n r i rest);
    row_lines_of n z days s j dates kd from r rest i (cell_line_of n z days s j dates kd from r i :: l)
  end
[@@decreases let c : int = c in c]

let rec (all_lines_of @ total) (n : season) (z : whole @ ghost) (days : {v : int iarray iarray iarray | Iarray.length v = 117 * n + 117 && Fill.every (is_picture z) v 0 (117 * n + 117)})
    (s : string) (j : {j : grid | z.w_b === View.contents s && z.w_j === j && table_right (View.contents s) 1 && marks_fit (View.contents s) j 0 (j.down * j.across)})
    (dates : {l : int list | are_dates (View.contents s) j 0 (n + 1) l}) (kd : {d : int | d = kerala (View.contents s) j n && 15 <= d && d <= 116}) (from : {p : int | p = regions_at j})
    (r : {r : int | 0 <= r && r <= j.down}) (l : {l : line list | l === all_lines (View.contents s) j n r}) : {l : line list | l === all_lines (View.contents s) j n 0} =
  if r = 0 then l
  else begin
    let i = r - 1 in
    ghost_ (all_lines_def (View.contents s) j n i; row_lines_def (View.contents s) j n i j.across l);
    all_lines_of n z days s j dates kd from i (row_lines_of n z days s j dates kd from i l j.across l)
  end
[@@decreases let r : int = r in r]

(* How long the arrays have to be: a number for each column and one more, a row for each row, and a picture for each day up to the season. *)
type want = { columns : int; rows_ : int; pictures : int }
let[@def] has_room (w : want) (r : rooms) = Iarray.length r.one_row = w.columns && Iarray.length r.one_picture = w.rows_ && Iarray.length r.all_days = w.pictures
let[@def] want_of (j : job) : want = { columns = j.across + 1; rows_ = j.down; pictures = 117 * (j.season - 1_981) + 117 }

let (wanted @ total) (b : bytes) (j : {j : job | refused b j === None}) : {u : unit | let w = want_of j in 0 <= w.columns && 0 <= w.rows_ && 0 <= w.pictures} =
  refused_def b j; on_grid_def j.row j.col j.down j.across; want_of_def j

let (lines_of @ total) (s : string) (j : {j : job | j === job_of (View.contents s) && refused (View.contents s) j === None}) (l : {l : int list | are_dates (View.contents s) j 0 j.years l})
    (room : {r : rooms | has_room (want_of j) r}) : {l : line list | l === answer (View.contents s)} =
  let b = ghost_ (View.contents s) in
  ghost_ (refused_def b j; on_grid_def j.row j.col j.down j.across; want_of_def j; has_room_def (want_of j) room; cells_right_def b j; cells_def j; answer_def b);
  let n = j.season - 1_981 in
  let z = ghost_ { w_b = b; w_j = j } in
  let across = j.across in let down = j.down in
  let regions = 16 + 3 * j.lines in let marks = regions + j.regions in
  ghost_ (regions_at_def j; marks_at_def j; stations_at_def j; rain_at_def j);
  let rain = marks + j.marks + 1_404 * j.years in
  let cells = down * across in
  let days = Arrays.table is_picture z (117 * n + 117) (fun t -> picture_of s z across down marks rain cells t room.one_row room.one_picture) room.all_days in
  let dates = first_dates b j 0 j.years l (n + 1) in
  let kd = date_at b j 0 j.years l n in
  ghost_ (date_in b j 0 j.years n; all_lines_def b j n down; big_def [kd]);
  Numbers [Bigint.of_int kd] :: all_lines_of n z days s j dates kd regions down []
