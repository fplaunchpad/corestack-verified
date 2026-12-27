(* A map of [native/landforms] that has the numbers of the places of a window: its rings and sums are those of the plane. *)
open Shared_terrain
open Relief_spec
module L = Landforms_spec

(* {1 Rings} *)

type step = {n : int | -101 <= n && n <= 100}
type spot = {n : int | 0 <= n && n <= 40_000}

let rec (row_same @ total) (q : L.count) (g : L.grid) (at : (place -> int) @ total) (k : L.ring) (i : spot) (j : spot)
    (p : {p : place | -2_000_000_000_000 <= p.r && p.r <= 2_000_000_000_000 && -2_000_000_000_000 <= p.c
      && p.c <= 2_000_000_000_000})
    (dy : step) (n : {n : step | n <= k.outer})
    (each : ((dx : {d : int | -k.outer <= d && d <= k.outer}) ->
      {u : unit | L.at g (i + dy) (j + dx) = at { r = p.r + dy; c = p.c + dx }}) @ total) :
    {u : unit | L.ring_row q g k i j dy n = row_at q at k p dy n} =
  L.ring_row_def q g k i j dy n; row_at_def q at k p dy n;
  if n < -k.outer then () else begin
    row_same q g at k i j p dy (n - 1) each; each n; L.term_def q g (i + dy) (j + n);
    term_at_def q at { r = p.r + dy; c = p.c + n }
  end
[@@decreases let n : int = n in n + 101]

let rec (rows_same @ total) (q : L.count) (g : L.grid) (at : (place -> int) @ total) (k : L.ring) (i : spot) (j : spot)
    (p : {p : place | -2_000_000_000_000 <= p.r && p.r <= 2_000_000_000_000 && -2_000_000_000_000 <= p.c
      && p.c <= 2_000_000_000_000})
    (m : {n : step | n <= k.outer})
    (each : ((dy : {d : int | -k.outer <= d && d <= k.outer}) -> (dx : {d : int | -k.outer <= d && d <= k.outer}) ->
      {u : unit | L.at g (i + dy) (j + dx) = at { r = p.r + dy; c = p.c + dx }}) @ total) :
    {u : unit | L.ring_rows q g k i j m = rows_at q at k p m} =
  L.ring_rows_def q g k i j m; rows_at_def q at k p m;
  if m < -k.outer then () else begin
    let (row @ total) (dx : {d : int | -k.outer <= d && d <= k.outer}) :
        {u : unit | L.at g (i + m) (j + dx) = at { r = p.r + m; c = p.c + dx }} = each m dx in
    rows_same q g at k i j p (m - 1) each; row_same q g at k i j p m k.outer row
  end
[@@decreases let m : int = m in m + 101]

module Round = struct
  open Bigint
  (* [nearest] is above the mean by the rule of [Landforms_spec], when a number of that size is. *)
  let (between @ total) (x : Bigint.t) (d : {d : Bigint.t | 0Z < d}) (t : {t : Bigint.t | t * d <= x && x < t * d + d}) :
      {u : unit | x / d === t} =
    let q = x / d in
    let (apart @ total) (a : Bigint.t) (b : {b : Bigint.t | a + 1Z <= b}) : {u : unit | a * d + d <= b * d} =
      Grid_laws.Exact.positive (b - a - 1Z) d in
    if t < q then apart t q else if q < t then apart q t else ()

  let (is_nearest @ total) (h : int) (cells : {n : int | Stdlib.( < ) 0 n}) (sum : int)
    (t : {t : int | L.Exact.is_above_mean h cells sum t}) :
      {u : unit | Stdlib.( = ) (Nearest.nearest h cells sum) t} =
    Nearest.nearest_def h cells sum; L.Exact.is_above_mean_def h cells sum t;
    between (20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells) (2Z * of_int cells) (of_int t)
end

(* The position in the map is that of the place. *)
let (position_same @ total) (g : L.grid) (at : (place -> int) @ total) (k : L.ring) (i : spot) (j : spot)
    (p : {p : place | -2_000_000_000_000 <= p.r && p.r <= 2_000_000_000_000 && -2_000_000_000_000 <= p.c
      && p.c <= 2_000_000_000_000})
    (t : {t : int | L.is_position g k i j t}) (here : {u : unit | L.at g i j = at p})
    (each : ((dy : {d : int | -k.outer <= d && d <= k.outer}) -> (dx : {d : int | -k.outer <= d && d <= k.outer}) ->
      {u : unit | L.at g (i + dy) (j + dx) = at { r = p.r + dy; c = p.c + dx }}) @ total) : {u : unit | t = position_at at k p} =
  rows_same L.Cells g at k i j p k.outer each; rows_same L.Heights g at k i j p k.outer each;
  L.ring_sum_def L.Cells g k i j; L.ring_sum_def L.Heights g k i j; ring_at_def L.Cells at k p; ring_at_def L.Heights at k p;
  L.is_position_def g k i j t; position_at_def at k p;
  let h : {h : int | h = at p} = at p in let n : {n : int | n = ring_at L.Cells at k p} = ring_at L.Cells at k p in
  if L.is_height h && 0 < n then Round.is_nearest h n (ring_at L.Heights at k p) t else ()

(* {1 Sums} *)

let rec (row_powers_are @ total) (e : int) (g : L.grid) (at : (place -> int) @ total) (i : int) (r : int) (col : int)
    (n : {n : int | 0 <= n}) (each : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | L.at g i j = at { r;
      c = col + j }}) @ total) :
    {u : unit | L.row_powers e g i n === power_row e at r col n} =
  L.row_powers_def e g i n; power_row_def e at r col n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (j : {j : int | 0 <= j && j < m}) : {u : unit | L.at g i j = at { r; c = col + j }} = each j in
    row_powers_are e g at i r col m fewer; each m; power_at_def e at { r; c = col + m }
  end
[@@decreases let n : int = n in n]

let rec (powers_are @ total) (e : int) (g : L.grid) (at : (place -> int) @ total) (row : int) (col : int)
    (wide : {n : int | 0 <= n})
    (n : {n : int | 0 <= n}) (width : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | L.width g i = wide}) @ total)
    (each : ((i : {i : int | 0 <= i && i < n}) -> (j : {j : int | 0 <= j && j < wide}) ->
      {u : unit | L.at g i j = at { r = row + i; c = col + j }}) @ total) :
        {u : unit | L.powers e g n === power_rows e at row n col wide} =
  L.powers_def e g n; power_rows_def e at row n col wide;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < m}) (j : {j : int | 0 <= j && j < wide}) :
        {u : unit | L.at g i j = at { r = row + i; c = col + j }} = each i j in
    let (widths @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | L.width g i = wide} = width i in
    let r : {r : int | r = row + m} = row + m in
    let (last @ total) (j : {j : int | 0 <= j && j < wide}) : {u : unit | L.at g m j = at { r; c = col + j }} = each m j in
    powers_are e g at row col wide m widths fewer; width m; row_powers_are e g at m r col wide last
  end
[@@decreases let n : int = n in n]

type edge = {n : int | -2_000_000_000_000 <= n && n <= 2_000_000_000_000}

(* A sum from far west of a window: what has no number adds nothing. *)
let rec (along_window @ total) (e : int) (at : (place -> int) @ total) (r : int) (col : edge)
    (wide : {n : int | 0 <= n && n <= 4_000_000_000_000 && col + n <= 2_000_000_000_000}) (n : {n : int | 0 <= n
      && n <= 4_000_000_000_000})
    (none : ((c : {c : int | c < col || col + wide <= c}) -> {u : unit | at { r; c } = L.none ()}) @ total) :
    {u : unit | power_row e at r (-2_000_000_000_000) n === (if n - 2_000_000_000_000 <= col then 0Z
      else if n - 2_000_000_000_000 <= col + wide then power_row e at r col (n - 2_000_000_000_000 - col) else power_row e at
        r col wide)} =
  power_row_def e at r (-2_000_000_000_000) n; power_row_def e at r col (n - 2_000_000_000_000 - col);
  if n = 0 then () else begin
    let c = -2_000_000_000_000 + (n - 1) in
    along_window e at r col wide (n - 1) none; power_at_def e at { r; c }; power_row_def e at r col 0;
    if c < col || col + wide <= c then none c else ()
  end
[@@decreases let n : int = n in n]

let rec (over_window @ total) (e : int) (at : (place -> int) @ total) (row : edge) (high : {n : int | 0 <= n
    && n <= 4_000_000_000_000 && row + n <= 2_000_000_000_000})
    (col : edge) (wide : {n : int | 0 <= n && n <= 4_000_000_000_000 && col + n <= 2_000_000_000_000}) (n : {n : int | 0 <= n
      && n <= 4_000_000_000_000})
    (none : ((r : int) -> (c : {c : int | out row high col wide r c}) -> {u : unit | at { r; c } = L.none ()}) @ total) :
    {u : unit | power_rows e at (-2_000_000_000_000) n (-2_000_000_000_000) 4_000_000_000_000 === (if n - 2_000_000_000_000 <=
      row then 0Z
      else if n - 2_000_000_000_000 <= row + high then power_rows e at row (n - 2_000_000_000_000 - row) col wide else
        power_rows e at row high col wide)} =
  power_rows_def e at (-2_000_000_000_000) n (-2_000_000_000_000) 4_000_000_000_000;
    power_rows_def e at row (n - 2_000_000_000_000 - row) col wide;
  if n = 0 then () else begin
    let r = -2_000_000_000_000 + (n - 1) in
    over_window e at row high col wide (n - 1) none; power_rows_def e at row 0 col wide;
    if r < row || row + high <= r then begin
      let (all @ total) (c : {c : int | c < 0 || 0 + 0 <= c}) : {u : unit | at { r;
        c } = L.none ()} = out_def row high col wide r c; none r c in
      along_window e at r 0 0 4_000_000_000_000 all; power_row_def e at r 0 0
    end else begin
      let (beside @ total) (c : {c : int | c < col || col + wide <= c}) : {u : unit | at { r;
        c } = L.none ()} = out_def row high col wide r c; none r c in
      along_window e at r col wide 4_000_000_000_000 beside; power_row_def e at r col 0
    end
  end
[@@decreases let n : int = n in n]

(* The sums of a map are those of the plane, when all numbers of the plane are in the window. *)
let (sums_are @ total) (g : L.grid) (at : (place -> int) @ total) (row : edge) (col : edge)
    (high : {n : int | n = Iarray.length g && 0 <= n && n <= 4_000_000_000_000 && row + n <= 2_000_000_000_000})
      (wide : {n : int | 0 <= n && n <= 4_000_000_000_000 && col + n <= 2_000_000_000_000})
    (s : {s : L.sums | L.sums_of g s}) (width : ((i : {i : int | 0 <= i && i < high}) -> {u : unit | L.width g i = wide}) @ total)
    (each : ((i : {i : int | 0 <= i && i < high}) -> (j : {j : int | 0 <= j && j < wide}) ->
      {u : unit | L.at g i j = at { r = row + i; c = col + j }}) @ total)
    (none : ((r : int) -> (c : {c : int | out row high col wide r c}) -> {u : unit | at { r; c } = L.none ()}) @ total) :
    {u : unit | sums_at at s} =
  let (one @ total) (e : int) : {u : unit | L.powers e g high === all_powers e at} =
    powers_are e g at row col wide high width each; over_window e at row high col wide 4_000_000_000_000 none;
    all_powers_def e at; power_rows_def e at row 0 col wide in
  L.sums_of_def g s; sums_at_def at s; one 0; one 1; one 2

(* {1 Areas}  Two codes that agree on being [g] have the same area. *)

let rec (along_same @ total) (a : (place -> int) @ total) (b : (place -> int) @ total) (ground : (int -> int) @ total) (g : int)
    (r : int) (from : int) (n : {n : int | 0 <= n}) (same : ((p : place) -> {u : unit | meant g (a p) = meant g (b p)}) @ total) :
    {u : unit | Shared_terrain.along a ground g r from n = Shared_terrain.along b ground g r from n} =
  Shared_terrain.along_def a ground g r from n; Shared_terrain.along_def b ground g r from n;
  if n = 0 then () else begin
    let p = { r; c = from + (n - 1) } in
    along_same a b ground g r from (n - 1) same; same p; weight_def a ground g p; weight_def b ground g p
  end
[@@decreases let n : int = n in n]

let rec (over_same @ total) (a : (place -> int) @ total) (b : (place -> int) @ total) (ground : (int -> int) @ total) (g : int)
    (row : int) (n : {n : int | 0 <= n}) (col : int) (width : {n : int | 0 <= n})
    (same : ((p : place) -> {u : unit | meant g (a p) = meant g (b p)}) @ total) :
    {u : unit | Shared_terrain.over a ground g row n col width = Shared_terrain.over b ground g row n col width} =
  Shared_terrain.over_def a ground g row n col width; Shared_terrain.over_def b ground g row n col width;
  if n = 0 then () else begin over_same a b ground g row (n - 1) col width same;
    along_same a b ground g (row + (n - 1)) col width same end
[@@decreases let n : int = n in n]

let (area_same @ total) (a : (place -> int) @ total) (b : (place -> int) @ total) (ground : (int -> int) @ total) (g : int)
    (same : ((p : place) -> {u : unit | meant g (a p) = meant g (b p)}) @ total) :
    {u : unit | Shared_terrain.everywhere a ground g = Shared_terrain.everywhere b ground g} =
  Shared_terrain.everywhere_def a ground g; Shared_terrain.everywhere_def b ground g;
  over_same a b ground g (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000 same

(* {1 Lines of a grid that belong to lines of another one} *)

let rec (lowest_is @ total) (at : (int -> int) @ total) (from : int) (n : {n : int | 0 <= n && n <= 40_000})
    (low : {n : int | 0 <= n})
    (i : {i : int | i < n}) : {u : unit | let k = lowest at from n low in
      0 <= k && k <= low && (i < 0 || not (1 <= at (from + i)) || k <= at (from + i) - 1)} =
  lowest_def at from n low;
  if n = 0 then () else if i = n - 1 then lowest_is at from (n - 1) low (-1) else lowest_is at from (n - 1) low i
[@@decreases let n : int = n in n]

let rec (highest_is @ total) (at : (int -> int) @ total) (from : int) (n : {n : int | 0 <= n && n <= 40_000})
    (high : {n : int | -1 <= n && n < 1_000_000_000_000})
    (line : ((i : int) -> {u : unit | 0 <= at i && at i <= 1_000_000_000}) @ total) (i : {i : int | i < n}) :
    {u : unit | let k = highest at from n high in
      high <= k && k < 1_000_000_000_000 && (i < 0 || not (1 <= at (from + i)) || at (from + i) - 1 <= k)} =
  highest_def at from n high;
  if n = 0 then () else begin
    line (from + (n - 1));
    if i = n - 1 then highest_is at from (n - 1) high line (-1) else highest_is at from (n - 1) high line i
  end
[@@decreases let n : int = n in n]
