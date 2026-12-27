(* From an outline, images and daily rain to the weather of the seasons. *)
open Indices_spec
open Cells_spec
open Weather_spec
open Weather_laws

(* {1 Arrays, season by season} *)

let rec (year_when @ total) (i : input) (l : lists) (kind : kind) (a : int iarray) (from : {k : int | 0 <= k && k <= 10_000})
  (j : int)
    (n : {n : int | 0 <= n && n <= 52})
    (one : ((m : {m : int | 0 <= m && m < n}) -> {u : unit | number i l kind j m (Join_spec.cell a (from + m))
      && lowest kind <= Join_spec.cell a (from + m) && Join_spec.cell a (from + m) <= highest_ kind}) @ total) : {u : unit
        | year_has i l kind a from j n} =
  year_has_def i l kind a from j n;
  if n = 0 then () else begin
    let k : {k : int | 0 <= k && k <= 52 && k = n - 1} = n - 1 in
    let (fewer @ total) (m : {m : int | 0 <= m && m < k}) : {u : unit | number i l kind j m (Join_spec.cell a (from + m))
        && lowest kind <= Join_spec.cell a (from + m) && Join_spec.cell a (from + m) <= highest_ kind} = one m in
    year_when i l kind a from j k fewer; one k
  end
[@@decreases let n : int = n in n]

(* The seasons of [a] are also those of an array that begins with [a]. *)
let rec (years_kept @ total) (i : input) (l : lists) (kind : kind) (a : int iarray) (b : {b : int iarray | Iarray.length a <=
  Iarray.length b})
    (same : ((p : {p : int | 0 <= p && p < Iarray.length a}) -> {u : unit | Join_spec.cell b p = Join_spec.cell a p}) @ total)
    (n : {n : int | 0 <= n && n <= 80 && start kind n <= Iarray.length a && years_have i l kind a n}) : {u : unit
      | years_have i l kind b n} =
  years_have_def i l kind a n; years_have_def i l kind b n; start_def kind n;
  if n = 0 then () else begin
    let j = n - 1 in
    start_def kind j; wide_def kind; years_kept i l kind a b same j;
    let from : {k : int | 0 <= k && k <= 10_000 && k = start kind j} = start kind j in let w : {w : int | 0 <= w && w <= 52 && w =
      wide kind} = wide kind in
    let (one @ total) (m : {m : int | 0 <= m && m < w}) : {u : unit | number i l kind j m (Join_spec.cell b (from + m))
        && lowest kind <= Join_spec.cell b (from + m) && Join_spec.cell b (from + m) <= highest_ kind} =
      in_year i l kind a from j w m; same (from + m) in
    year_when i l kind b from j w one
  end
[@@decreases let n : int = n in n]

(* The array with the numbers of one season behind it. [f] works one of them out. *)
let with_season (i : input) (l : lists) (kind : kind) (j : {j : int | 0 <= j && j < 80}) (a : {a : int iarray
  | filled i l kind a j})
    (f : ((m : {m : int | 0 <= m && m < wide kind}) -> {q : int | number i l kind j m q && lowest kind <= q && q <=
      highest_ kind}) @ total) :
    {b : int iarray | filled i l kind b (j + 1)} =
  ghost_ (wide_def kind);
  let c : {c : int iarray | Iarray.length c = wide kind} = match kind with
    | Set_in -> [: f 0 :]
    | Index | Index_known | Greenness | Moist ->
      [: f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; f 8; f 9; f 10; f 11; f 12; f 13; f 14; f 15; f 16; f 17; f 18; f 19; f 20;
        f 21 :]
    | Week_rain | Week_normal ->
      [: f 0; f 1; f 2; f 3; f 4; f 5; f 6; f 7; f 8; f 9; f 10; f 11; f 12; f 13; f 14; f 15; f 16; f 17; f 18; f 19; f 20; f 21;
        f 22; f 23; f 24; f 25;
         f 26; f 27; f 28; f 29; f 30; f 31; f 32; f 33; f 34; f 35; f 36; f 37; f 38; f 39; f 40; f 41; f 42; f 43; f 44; f 45;
           f 46; f 47; f 48; f 49; f 50; f 51 :] in
  let b : int iarray = Iarray.append a c in
  ghost_ (
    filled_def i l kind a j; filled_def i l kind b (j + 1); years_have_def i l kind b (j + 1); start_def kind j; start_def kind
      (j + 1);
    let (same @ total) (p : {p : int | 0 <= p && p < Iarray.length a}) : {u : unit | Join_spec.cell b p = Join_spec.cell a p} =
      Join_spec.cell_def b p; Join_spec.cell_def a p in
    years_kept i l kind a b same j;
    let from : {k : int | 0 <= k && k <= 10_000 && k = start kind j} = start kind j in let w : {w : int | 0 <= w && w <= 52 && w =
      wide kind} = wide kind in
    let (one @ total) (m : {m : int | 0 <= m && m < w}) : {u : unit | number i l kind j m (Join_spec.cell b (from + m))
        && lowest kind <= Join_spec.cell b (from + m) && Join_spec.cell b (from + m) <= highest_ kind} =
      Join_spec.cell_def b (from + m); (let _q = f m in ()) in
    year_when i l kind b from j w one);
  b

(* {1 One number} *)

let (value @ total) (i : fit) (l : {l : lists | are_lists i l}) (kind : {k : kind | not (k === Index_known)}) (j : {j : int | 0
  <= j && j < count i.seasons})
    (m : {m : int | 0 <= m && m < wide kind}) : {q : int | number i l kind j m q && lowest kind <= q && q <= highest_ kind} =
  let t0 = read_for i l j in
  ghost_ (season_reads i l j; wide_def kind; lowest_def kind; highest__def kind; readable_def t0);
  let t : readable = t0 in
  let n = t.year - t.first_rain in
  let side (k : {k : int | 0 <= k && k < 22}) : {v : verdict | v === Indices_season.verdict_in t k} =
    ghost_ (Indices_season.verdict_in_def t k); Handover.side_of t.rain t.first_rain t.cells (19 + k) n in
  let q = match kind with
    | Week_rain ->
      if 18 <= m && m < 43 then begin
        let q = Indices_water.rain_of t.rain t.first_rain t.cells (19 + (m - 18)) n in
        ghost_ (Indices_season.right_def t Rain (m - 18) q; rain_small t (m - 18) q); q
      end else -1
    | Week_normal ->
      if 18 <= m && m < 43 then begin
        let q = Indices_water.normal_of t.rain t.first_rain t.cells (19 + (m - 18)) n in
        ghost_ (Indices_season.right_def t Normal (m - 18) q; rain_small t (m - 18) q); q
      end else -1
    | Index -> (match side m with Low -> -15_010 | Not_low -> -15_000 | Missing -> 0 | Open -> -1_000_000)
    | Index_known -> unreachable_ ()
    | Greenness ->
      ghost_ (Indices_season.view_of_def t m);
      let r : view = { first = t.first_green; season = t.year - t.first_green; window = 19 + m; cloudy_years = t.cloudy_years;
        least = t.least; clear = t.clear } in
      let q = Indices_green.vci_of r t.ndvi t.ndwi t.crop in ghost_ (Indices_season.right_def t Vci m q); q
    | Moist ->
      let q = Indices_water.mai_of t.et t.pet t.year (t.year - t.first_water) (19 + m) t.crop in ghost_
        (Indices_season.right_def t Mai m q); q
    | Set_in -> ghost_ (good_season_def (season_at i.seasons j)); (season_at i.seasons j).onset in
  ghost_ (number_def i l kind j m q); q

(* The numbers of the first [n] seasons. *)
let rec seasons (i : fit) (l : {l : lists | are_lists i l}) (kind : {k : kind | not (k === Index_known)}) (n : {n : int | 0 <= n
  && n <= count i.seasons && n <=
  80}) :
    {a : int iarray | filled i l kind a n} =
  if n = 0 then begin
    let a : int iarray = [: :] in ghost_ (filled_def i l kind a 0; years_have_def i l kind a 0; start_def kind 0); a
  end else begin
    let j = n - 1 in
    let (f @ total) (m : {m : int | 0 <= m && m < wide kind}) : {q : int | number i l kind j m q && lowest kind <= q && q <=
      highest_ kind} = value i l kind j m in
    with_season i l kind j (seasons i l kind j) f
  end
[@@decreases let n : int = n in n]

let (known_of @ total) (i : fit) (l : lists) (spi : {a : int iarray | filled i l Index a (count i.seasons)})
    (j : {j : int | 0 <= j && j < 80 && j < count i.seasons}) (m : {m : int | 0 <= m && m < 22}) :
    {q : int | number i l Index_known j m q && lowest Index_known <= q && q <= highest_ Index_known} =
  let p = 22 * j + m in
  ghost_ (let years = count i.seasons in good_def i; satisfies_def i Years;
    wide_def Index; start_def Index j; start_def Index years; filled_def i l Index spi years; in_years i l Index spi years j m;
    Join_spec.cell_def spi p; Values.item_def spi p);
  let v = Values.get spi p in
  let q = if v = -15_010 || v = -15_000 then 1 else 0 in
  ghost_ (number_def i l Index j m v; number_def i l Index_known j m q; lowest_def Index_known; highest__def Index_known); q

(* Whether the SPI of each window is known, from the array of the SPI. *)
let rec known (i : fit) (l : lists) (spi : {a : int iarray | filled i l Index a (count i.seasons)})
    (n : {n : int | 0 <= n && n <= count i.seasons && n <= 80}) : {a : int iarray | filled i l Index_known a n} =
  if n = 0 then begin
    let a : int iarray = [: :] in
    ghost_ (filled_def i l Index_known a 0; years_have_def i l Index_known a 0; start_def Index_known 0); a
  end else begin
    let j = n - 1 in
    let kind : {k : kind | k === Index_known} = Index_known in
    let (f @ total) (m : {m : int | 0 <= m && m < wide kind}) : {q : int | number i l kind j m q && lowest kind <= q
      && q <= highest_ kind} =
      ghost_ (wide_def kind); known_of i l spi j m in
    with_season i l kind j (known i l spi j) f
  end
[@@decreases let n : int = n in n]

(* {1 The whole way} *)

(* The first condition that does not hold, of those that do not need the lists. *)
let[@def] sound (i : input) =
  satisfies i Years && satisfies i Place && satisfies i Reach && satisfies i Records && satisfies i Land && satisfies i Settings

let (fault @ total) (i : input) : {o : condition option | match o with None -> sound i | Some c -> satisfies i c = false} =
  ghost_ (sound_def i);
  if not (satisfies i Years) then Some Years else if not (satisfies i Place) then Some Place
  else if not (satisfies i Reach) then Some Reach else if not (satisfies i Records) then Some Records
  else if not (satisfies i Land) then Some Land else if not (satisfies i Settings) then Some Settings else None

(* Not total: memory can run out, and it stops when library code filled an array wrongly. *)
let run (i : input) : {a : answer | right i a} =
  let refused (c : {c : condition | satisfies i c = false}) : {a : answer | right i a} =
    let a = Refused c in ghost_ (right_def i a); a in
  match fault i with
  | Some c -> refused c
  | None ->
    ghost_ (sound_def i; good_def i; satisfies_def i Years; satisfies_def i Place; satisfies_def i Reach; satisfies_def i Pixels;
      satisfies_def i Cells);
    let s : Cells_kernel.good_site = i.site in
    let region = flat_region s.degree s.region in
    let w = Cells_kernel.window_of s in
    let list (which : which) : {l : int list | l === listed s which} = ghost_ (listed_def s which);
      Cells_kernel.rows_of s region w which 0 in
    let every = list Every in let n = length every in
    if not (Bigint.( <= ) 1Z n && Bigint.( <= ) n 100_000Z) then refused Pixels
    else if not (none_missing every) then refused Cells
    else begin
      let g : fit = i in
      let l = { crop = Cells_kernel.array_of (list Crop); cells = Cells_kernel.array_of every } in
      ghost_ (are_lists_def i l; count_def i.seasons);
      let years = Iarray.length i.seasons in
      let numbers (kind : {k : kind | not (k === Index_known)}) : {a : int iarray | filled i l kind a years} =
        seasons g l kind years in
      let spi = numbers Index in
      let x : Season_spec.weather = { rain = numbers Week_rain; normal = numbers Week_normal; spi;
        spi_known = known g l spi years;
        vci = numbers Greenness; mai = numbers Moist; onset = numbers Set_in } in
      let a = Weather (l, x) in
      ghost_ (is_weather_def i l x; weather_is_good g l x; right_def i a); a
    end
