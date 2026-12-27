(* What an accepted input is, place by place. The definition in [Water_valid] goes through each
   table from its end. Here each condition is said for any one place, and a witness is given
   where one has to exist. *)
open Values
open Water_spec
open Water_valid

type count = {k : int | 0 <= k}

(* {1 Tables} *)

let rec (at @ total) (a : int iarray) (low : int) (high : int) (k : {k : int | within a low high k})
    (j : {j : int | 0 <= j && j < k}) : {u : unit | low <= item a j && item a j <= high} =
  within_def a low high k;
  if j = k - 1 then () else at a low high (k - 1) j
[@@decreases let k : int = k in if 0 < k then k else 0]

(* The numbers of one year. *)
let (in_line @ total) (t : int iarray iarray) (y : int) (j : int)
    (l : {l : int iarray | line t y === Some l}) : {u : unit | cell t y j = item l j} =
  line_def t y; cell_def t y j

let rec (line_there @ total) (t : int iarray iarray) (n : int) (years : {k : int | lines t n k})
    (y : {y : int | 0 <= y && y < years}) :
    {l : int iarray | line t y === Some l && Iarray.length l = n} =
  ghost_ (lines_def t n years);
  if y = years - 1 then (match line t y with Some l -> l | None -> unreachable_ ())
  else line_there t n (years - 1) y
[@@decreases let k : int = years in if 0 < k then k else 0]

let rec (line_within @ total) (t : int iarray iarray) (low : int) (high : int) (years : {k : int | lines_within t low high k})
    (y : {y : int | 0 <= y && y < years}) (l : {l : int iarray | line t y === Some l}) :
    {u : unit | within l low high (Iarray.length l)} =
  lines_within_def t low high years;
  if y = years - 1 then () else line_within t low high (years - 1) y l
[@@decreases let k : int = years in if 0 < k then k else 0]

(* {1 Lists} *)

(* The entry that holds the watershed. *)
let rec (entry @ total) (l : int iarray) (w : int) (m : {m : int | listed l w m}) :
    {e : int | 0 <= e && e < m && item l e = w} =
  ghost_ (listed_def l w m);
  if get l (m - 1) = w then m - 1 else entry l w (m - 1)
[@@decreases let m : int = m in if 0 < m then m else 0]

let rec (entry_listed @ total) (l : int iarray) (m : int) (e : {e : int | 0 <= e && e < m}) :
    {u : unit | listed l (item l e) m} =
  listed_def l (item l e) m;
  if e = m - 1 then () else entry_listed l (m - 1) e
[@@decreases let m : int = m in if 0 < m then m else 0]

(* Two entries of a list are equal only when both are 0. *)
let rec (no_repeat @ total) (l : int iarray) (m : {m : int | once l m})
    (f : {f : int | 0 <= f && f < m}) (e : {e : int | 0 <= e && e < f && item l e = item l f}) :
    {u : unit | item l e = 0} =
  once_def l m;
  if f = m - 1 then entry_listed l f e else no_repeat l (m - 1) f e
[@@decreases let m : int = m in if 0 < m then m else 0]

let rec (good_at @ total) (i : input) (b : {b : int | 1 <= b}) (c : {c : int | b <= c && good_lists i c}) :
    {l : int iarray | list_of i b === Some l && good_list l i.watersheds} =
  ghost_ (good_lists_def i c);
  if b = c then (match list_of i b with Some l -> l | None -> unreachable_ ()) else good_at i b (c - 1)
[@@decreases let c : int = c in if 0 < c then c else 0]

(* The list of any body. *)
let (list_ok @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) :
    {l : int iarray | list_of i b === Some l && 1 <= Iarray.length l && Iarray.length l <= 100
      && within l 0 i.watersheds (Iarray.length l) && once l (Iarray.length l)} =
  ghost_ (accepted_def i; good_common_def i);
  let l = good_at i b (Iarray.length i.lists) in
  ghost_ (good_list_def l i.watersheds);
  l

(* {1 Arguments, years and cropped land} *)

let (arguments_ok @ total) (i : {i : input | accepted i}) :
    {u : unit | 1 <= i.years && i.years <= 100 && 1 <= i.watersheds
      && (i.gaps = 0 || i.gaps = 1) && (i.split = 0 || i.split = 1)
      && (i.base = 0 || i.base = 1) && (i.bare = 0 || i.bare = 1)} =
  accepted_def i; good_common_def i; zero_or_one_def i.gaps; zero_or_one_def i.split;
  zero_or_one_def i.base; zero_or_one_def i.bare

let rec (crop_at @ total) (l : int iarray) (k : {k : int | crop_line l k}) (j : {j : int | 0 <= j && j < k}) :
    {u : unit | crop_area (item l j)} =
  crop_line_def l k;
  if j = k - 1 then () else crop_at l (k - 1) j
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (crop_line_at @ total) (t : int iarray iarray) (years : {k : int | crop_lines t k})
    (y : {y : int | 0 <= y && y < years}) (l : {l : int iarray | line t y === Some l}) :
    {u : unit | crop_line l (Iarray.length l)} =
  crop_lines_def t years;
  if y = years - 1 then () else crop_line_at t (years - 1) y l
[@@decreases let k : int = years in if 0 < k then k else 0]

let (table_ok @ total) (i : input) (t : {t : int iarray iarray | crop_table i t}) (w : {w : int | 1 <= w && w <= i.watersheds})
    (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | cell t y (w - 1) = -1 || cell t y (w - 1) = 0
      || (10_000 <= cell t y (w - 1) && cell t y (w - 1) <= 100_000_000_000_000)} =
  crop_table_def i t; shape_def t i.years i.watersheds;
  let l = line_there t i.watersheds i.years y in
  crop_line_at t i.years y l; crop_at l (Iarray.length l) (w - 1); in_line t y (w - 1) l;
  crop_area_def (item l (w - 1))

let (crops_ok @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds})
    (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | -1 <= cell i.cropped.only_kharif y (w - 1) && -1 <= cell i.cropped.only_other y (w - 1)
      && -1 <= cell i.cropped.double y (w - 1) && -1 <= cell i.cropped.triple y (w - 1)} =
  accepted_def i; good_common_def i; good_crops_def i;
  table_ok i i.cropped.only_kharif w y; table_ok i i.cropped.only_other w y;
  table_ok i i.cropped.double w y; table_ok i i.cropped.triple w y

let (crops_small @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds})
    (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | cell i.cropped.only_kharif y (w - 1) <= 100_000_000_000_000 && cell i.cropped.only_other y (w - 1) <= 100_000_000_000_000
      && cell i.cropped.double y (w - 1) <= 100_000_000_000_000 && cell i.cropped.triple y (w - 1) <= 100_000_000_000_000} =
  accepted_def i; good_common_def i; good_crops_def i;
  table_ok i i.cropped.only_kharif w y; table_ok i i.cropped.only_other w y;
  table_ok i i.cropped.double w y; table_ok i i.cropped.triple w y

(* {1 Pixels} *)

let rec (holder_at @ total) (i : input) (x : pixels) (k : {k : int | holders_listed i x k})
    (p : {p : int | 0 <= p && p < k && item x.holder p <> 0}) :
    {u : unit | match list_of i (item x.body p) with
      | None -> false | Some l -> listed l (item x.holder p) (Iarray.length l)} =
  holders_listed_def i x k;
  if p = k - 1 then () else holder_at i x (k - 1) p
[@@decreases let k : int = k in if 0 < k then k else 0]

(* Any pixel of an accepted input. *)
let (pixel_ok @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (p : {p : int | 0 <= p && p < size x}) :
    {u : unit | 10_000 <= item x.ground p && item x.ground p <= 2_000_000_000
      && 1 <= item x.body p && item x.body p <= Iarray.length i.lists
      && 0 <= item x.holder p && item x.holder p <= i.watersheds
      && (item x.holder p = 0 || (match list_of i (item x.body p) with
          | None -> false | Some l -> listed l (item x.holder p) (Iarray.length l)))} =
  accepted_def i; good_pixels_def i x;
  full_def x.ground (size x) 10_000 2_000_000_000; full_def x.body (size x) 1 (Iarray.length i.lists);
  full_def x.holder (size x) 0 i.watersheds;
  at x.ground 10_000 2_000_000_000 (size x) p; at x.body 1 (Iarray.length i.lists) (size x) p;
  at x.holder 0 i.watersheds (size x) p;
  if item x.holder p = 0 then () else holder_at i x (size x) p

(* The tables of an accepted input have a line for each year and a number for each pixel. *)
let (tables_ok @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (y : {y : int | 0 <= y && y < i.years}) :
    {l : int iarray | line x.classes y === Some l && Iarray.length l = size x && Iarray.length x.classes = i.years
      && Iarray.length x.ground = size x && Iarray.length x.holder = size x} =
  ghost_ (accepted_def i; good_pixels_def i x; shape_def x.classes i.years (size x);
          full_def x.ground (size x) 10_000 2_000_000_000; full_def x.holder (size x) 0 i.watersheds);
  line_there x.classes (size x) i.years y

let rec (all_have @ total) (i : input) (x : pixels) (c : {c : int | 1 <= c && all_have_pixels i x c})
    (b : {b : int | c <= b && b <= Iarray.length i.lists}) : {u : unit | some i.years x b Exists (size x)} =
  all_have_pixels_def i x c;
  if b = c then () else all_have i x (c + 1) b
[@@decreases let c : int = c in let b : int = b in if c <= b then Bigint.sub (Bigint.of_int b) (Bigint.of_int c) else 0Z]

(* The pixel that gives the answer yes. *)
let rec (which @ total) (n : int) (x : pixels) (b : int) (q : question) (k : {k : int | some n x b q k}) :
    {p : int | 0 <= p && p < k && item x.body p = b && holds n x q p} =
  ghost_ (some_def n x b q k);
  if get x.body (k - 1) = b && holds n x q (k - 1) then k - 1 else which n x b q (k - 1)
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (one_is_some @ total) (n : int) (x : pixels) (b : int) (q : question) (k : int)
    (p : {p : int | 0 <= p && p < k && item x.body p = b && holds n x q p}) : {u : unit | some n x b q k} =
  some_def n x b q k;
  if p = k - 1 then () else one_is_some n x b q (k - 1) p
[@@decreases let k : int = k in if 0 < k then k else 0]

let (a_pixel @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) : {p : int | 0 <= p && p < size x && item x.body p = b} =
  ghost_ (accepted_def i; all_have i x 1 b);
  which i.years x b Exists (size x)

(* {1 A layer} *)

let (cell_ok @ total) (i : input) (t : int iarray iarray) (high : {h : int | layer_table i t h})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | -1 <= cell t y (b - 1) && cell t y (b - 1) <= high} =
  layer_table_def i t high; shape_def t i.years (Iarray.length i.lists);
  let l = line_there t (Iarray.length i.lists) i.years y in
  line_within t (-1) high i.years y l; at l (-1) high (Iarray.length l) (b - 1); in_line t y (b - 1) l

let rec (year_at @ total) (i : input) (l : layer) (b : int) (n : {n : int | good_years i l b n})
    (y : {y : int | 0 <= y && y < n}) : {u : unit | good_year i l b y} =
  good_years_def i l b n;
  if y = n - 1 then () else year_at i l b (n - 1) y
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (body_at @ total) (i : input) (l : layer) (c : {c : int | good_bodies i l c})
    (b : {b : int | 1 <= b && b <= c}) : {u : unit | good_years i l b i.years} =
  good_bodies_def i l c;
  if b = c then () else body_at i l (c - 1) b
[@@decreases let c : int = c in if 0 < c then c else 0]

(* Any body and year of an accepted layer. *)
let (layer_ok @ total) (i : {i : input | accepted i}) (l : {l : layer | i.source === Layer l})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | i.split = 0
      && -1 <= item l.given (b - 1) && item l.given (b - 1) <= 100_000_000_000_000
      && -1 <= item l.whole (b - 1) && item l.whole (b - 1) <= 100_000_000_000_000
      && -1 <= cell l.area y (b - 1) && cell l.area y (b - 1) <= 100_000_000_000_000
      && -1 <= cell l.k y (b - 1) && cell l.k y (b - 1) <= 1_000_000
      && -1 <= cell l.kr y (b - 1) && cell l.kr y (b - 1) <= 1_000_000
      && -1 <= cell l.krz y (b - 1) && cell l.krz y (b - 1) <= 1_000_000
      && (cell l.k y (b - 1) = -1 || cell l.kr y (b - 1) = -1 || cell l.krz y (b - 1) = -1
          || (cell l.krz y (b - 1) <= cell l.kr y (b - 1) && cell l.kr y (b - 1) <= cell l.k y (b - 1)))} =
  accepted_def i; good_layer_def i l;
  full_def l.given (Iarray.length i.lists) (-1) 100_000_000_000_000;
  full_def l.whole (Iarray.length i.lists) (-1) 100_000_000_000_000;
  at l.given (-1) 100_000_000_000_000 (Iarray.length i.lists) (b - 1);
  at l.whole (-1) 100_000_000_000_000 (Iarray.length i.lists) (b - 1);
  cell_ok i l.area 100_000_000_000_000 b y; cell_ok i l.k 1_000_000 b y; cell_ok i l.kr 1_000_000 b y;
  cell_ok i l.krz 1_000_000 b y;
  body_at i l (Iarray.length i.lists) b; year_at i l b i.years y; good_year_def i l b y; three_shares_def l b y

(* {1 The other direction}  When a condition holds at every place, the check of the whole table
   says yes. Without these laws a definition that refuses too much would pass all laws above. *)

let rec (within_from @ total) (a : int iarray) (low : int) (high : int) (n : int)
    (each : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | low <= item a j && item a j <= high}) @ total)
    (k : {k : int | 0 <= k && k <= n}) : {u : unit | within a low high k} =
  within_def a low high k;
  if k = 0 then () else begin each (k - 1); within_from a low high n each (k - 1) end
[@@decreases let k : int = k in k]

let (line_is @ total) (t : int iarray iarray) (y : {y : int | 0 <= y && y < Iarray.length t}) :
    {l : int iarray | line t y === Some l} =
  ghost_ (line_def t y);
  match line t y with Some l -> l | None -> unreachable_ ()

let rec (lines_from @ total) (t : int iarray iarray) (n : int)
    (each : ((y : {y : int | 0 <= y && y < Iarray.length t}) ->
      {u : unit | match line t y with None -> false | Some l -> Iarray.length l = n}) @ total)
    (k : {k : int | 0 <= k && k <= Iarray.length t}) : {u : unit | lines t n k} =
  lines_def t n k;
  if k = 0 then () else begin each (k - 1); lines_from t n each (k - 1) end
[@@decreases let k : int = k in k]

let rec (lines_within_from @ total) (t : int iarray iarray) (low : int) (high : int)
    (each : ((y : {y : int | 0 <= y && y < Iarray.length t}) ->
      {u : unit | match line t y with None -> false | Some l -> within l low high (Iarray.length l)}) @ total)
    (k : {k : int | 0 <= k && k <= Iarray.length t}) : {u : unit | lines_within t low high k} =
  lines_within_def t low high k;
  if k = 0 then () else begin each (k - 1); lines_within_from t low high each (k - 1) end
[@@decreases let k : int = k in k]

let rec (crop_line_from @ total) (l : int iarray) (n : int)
    (each : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | crop_area (item l j)}) @ total)
    (k : {k : int | 0 <= k && k <= n}) : {u : unit | crop_line l k} =
  crop_line_def l k;
  if k = 0 then () else begin each (k - 1); crop_line_from l n each (k - 1) end
[@@decreases let k : int = k in k]

let rec (crop_lines_from @ total) (t : int iarray iarray)
    (each : ((y : {y : int | 0 <= y && y < Iarray.length t}) ->
      {u : unit | match line t y with None -> false | Some l -> crop_line l (Iarray.length l)}) @ total)
    (k : {k : int | 0 <= k && k <= Iarray.length t}) : {u : unit | crop_lines t k} =
  crop_lines_def t k;
  if k = 0 then () else begin each (k - 1); crop_lines_from t each (k - 1) end
[@@decreases let k : int = k in k]

(* A list without a repeated watershed is taken, however often it has 0. *)
let rec (once_from @ total) (l : int iarray) (n : int)
    (each : ((f : {f : int | 0 <= f && f < n}) -> (e : {e : int | 0 <= e && e < f}) ->
      {u : unit | item l e <> item l f || item l e = 0}) @ total)
    (k : {k : int | 0 <= k && k <= n}) : {u : unit | once l k} =
  once_def l k;
  if k = 0 then () else begin
    once_from l n each (k - 1);
    if listed l (item l (k - 1)) (k - 1) then begin
      let e = entry l (item l (k - 1)) (k - 1) in each (k - 1) e
    end else ()
  end
[@@decreases let k : int = k in k]

let rec (good_lists_from @ total) (i : input)
    (each : ((b : {b : int | 1 <= b && b <= Iarray.length i.lists}) ->
      {u : unit | match list_of i b with None -> false | Some l -> good_list l i.watersheds}) @ total)
    (k : {k : int | 0 <= k && k <= Iarray.length i.lists}) : {u : unit | good_lists i k} =
  good_lists_def i k;
  if k = 0 then () else begin each k; good_lists_from i each (k - 1) end
[@@decreases let k : int = k in k]

let rec (holders_from @ total) (i : input) (x : pixels) (n : int)
    (each : ((p : {p : int | 0 <= p && p < n}) -> {u : unit | item x.holder p = 0
      || (match list_of i (item x.body p) with None -> false | Some l -> listed l (item x.holder p) (Iarray.length l))}) @ total)
    (k : {k : int | 0 <= k && k <= n}) : {u : unit | holders_listed i x k} =
  holders_listed_def i x k;
  if k = 0 then () else begin each (k - 1); holders_from i x n each (k - 1) end
[@@decreases let k : int = k in k]

(* [first] gives a pixel of each body. *)
let rec (all_have_from @ total) (i : input) (x : pixels)
    (first : ((b : {b : int | 1 <= b && b <= Iarray.length i.lists}) -> {p : int | 0 <= p && p < size x && item x.body p = b}) @ total)
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists + 1}) : {u : unit | all_have_pixels i x b} =
  all_have_pixels_def i x b;
  if b <= Iarray.length i.lists then begin
    let p = first b in
    holds_def i.years x Exists p; one_is_some i.years x b Exists (size x) p; all_have_from i x first (b + 1)
  end else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

let rec (good_years_from @ total) (i : input) (l : layer) (b : int)
    (each : ((y : {y : int | 0 <= y && y < i.years}) -> {u : unit | good_year i l b y}) @ total)
    (k : {k : int | 0 <= k && k <= i.years}) : {u : unit | good_years i l b k} =
  good_years_def i l b k;
  if k = 0 then () else begin each (k - 1); good_years_from i l b each (k - 1) end
[@@decreases let k : int = k in k]

let rec (good_bodies_from @ total) (i : input) (l : layer) (n : int)
    (each : ((b : {b : int | 1 <= b && b <= n}) -> {u : unit | good_years i l b i.years}) @ total)
    (k : {k : int | 0 <= k && k <= n}) : {u : unit | good_bodies i l k} =
  good_bodies_def i l k;
  if k = 0 then () else begin each k; good_bodies_from i l n each (k - 1) end
[@@decreases let k : int = k in k]
