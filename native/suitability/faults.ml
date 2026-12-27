(* What is refused, place by place.

   [acceptable] runs through maps and tables. Here each reason to refuse is a fault at one
   place, in plain numbers. An input is accepted exactly when it has no fault: [none] shows
   that an accepted input has none, and [find] gives one for every other input. So the
   program cannot refuse without a reason. *)
open Values
open Spec

let numbers : {u : unit | absent = -1 && unlisted = -1 && no_value = -2_000_000_000 && no_code = -1 && road = 16
    && topsoil_texture = 0 && subsoil_texture = 1 && land_cover = 4} =
  let _a = absent in let _b = unlisted in let _c = no_value in let _d = no_code in let _e = road in
  let _f = topsoil_texture in let _g = subsoil_texture in let _h = land_cover in ()

type map = Inside | Roads | Streams | Measured of int | Codes of int | Years of int | Pixels of int

type fault =
  | Too_large                      (* more than 333,333 columns or rows of 30 m *)
  | Maps                           (* not 16 measured maps, 4 of codes and 3 of land cover *)
  | Rows of map                    (* another number of rows than the map of the area *)
  | Row of map * int               (* row [y] has another length *)
  | Cell of map * int * int        (* the number at column [x] of row [y] is out of range *)
  | Areas                          (* not one area for each row *)
  | Area of int
  | Small_area of int
  | Tables                         (* not 19 tables for quantities and 5 for codes *)
  | Test of int * int              (* table [k], test [j]: the limit or the label *)
  | Order of int * int             (* the limit of test [j] is not below the next *)
  | Otherwise of int
  | No_label_at_all of int
  | No_line of int
  | Line of int * int
  | Twice of int * int * int       (* lines [j] and [l] have the same code *)
  | No_range of int
  | Range of int * int
  | No_code of int
  | Code of int * int
  | Code_twice of int * int * int
  | Weights                        (* a group has another number of weights *)
  | Weight of int * int            (* group [g], weight [j] *)
  | Sum of int                     (* the weights of group [g] do not add up to 100 *)
  | Scale
  | Mean of int                    (* of site [k] *)

(* {1 The faults} *)

let[@def] map_of (i : input) (m : map) =
  match m with
  | Inside -> Some i.inside
  | Roads -> Some i.roads
  | Streams -> Some i.streams
  | Measured k -> Vox_iarray.at i.measured k
  | Codes k -> Vox_iarray.at i.codes k
  | Years k -> Vox_iarray.at i.years k
  | Pixels k -> (match Vox_iarray.at i.sites k with Some s -> Some s.pixels | None -> None)

(* Land cover is at 10 m. *)
let[@def] times (m : map) (n : int) = match m with Years _ -> n + n + n
  | Inside -> n | Roads -> n | Streams -> n | Measured _ -> n | Codes _ -> n | Pixels _ -> n

let[@def] allowed (m : map) (v : int) =
  match m with
  | Measured _ -> v = -2_000_000_000 || not (v < -1_000_000_000 || 1_000_000_000 < v)
  | Codes _ -> -1 <= v && v < 256
  | Years _ -> -1 <= v && v < 256
  | Inside -> v = 0 || v = 1 | Roads -> v = 0 || v = 1 | Streams -> v = 0 || v = 1 | Pixels _ -> v = 0 || v = 1

let[@def] bad_area (a : int iarray) (y : int) =
  match Vox_iarray.at a y with Some v -> v < 1 || 100_000_000 < v | None -> false

(* A limit is a measured value. For a distance, tables 16 to 18, it is a number of metres from
   0 to 10,000. *)
let[@def] bad_limit (k : int) (v : int) =
  v < -1_000_000_000 || 1_000_000_000 < v
  || (16 <= k && (v < 0 || 100_000_000 < v || (let d : {d : int | d <> 0} = 10_000 in Int.Refined.rem v d <> 0)))

(* No test before [n] has a label. *)
let[@def] rec unlabelled (t : test iarray) (n : int) =
  if 0 < n then unlabelled t (n - 1) && (match Vox_iarray.at t (n - 1) with Some s -> s.label = -1 | None -> true) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] nth_table (p : profile) (k : int) = match p with Default d -> Vox_iarray.at d.tables k | Own _ -> None
let[@def] nth_lines (p : profile) (k : int) = match p with Default d -> Vox_iarray.at d.lines k | Own _ -> None
let[@def] nth_ranges (p : profile) (k : int) = match p with Default _ -> None | Own o -> Vox_iarray.at o.ranges k
let[@def] nth_wanted (p : profile) (k : int) = match p with Default _ -> None | Own o -> Vox_iarray.at o.wanted k

let[@def] bad_range (k : int) (r : range) =
  match r with
  | From_to (a, b) -> bad_limit k a || bad_limit k b || b <= a
  | Below b -> bad_limit k b
  | Above a -> bad_limit k a

(* The codes that a project can want: texture 1 to 3 and 1 to 13, drainage and available water
   1 to 7, land cover 5 to 12. *)
let[@def] first_code (k : int) = if k = 4 then 5 else 1
let[@def] last_code (k : int) = if k = 0 then 3 else if k = 1 then 13 else if k = 4 then 12 else 7

let[@def] group (w : weights) (g : int) =
  if g = 0 then Some w.climate else if g = 1 then Some w.topsoil else if g = 2 then Some w.subsoil
  else if g = 3 then Some w.rooting else if g = 4 then Some w.soil else if g = 5 then Some w.topography
  else if g = 6 then Some w.ecology else if g = 7 then Some w.distances else if g = 8 then Some w.final else None

let[@def] members (g : int) = if g = 4 || g = 8 then 5 else if g = 5 || g = 7 then 3 else if g = 6 then 2 else 4

let[@def] is_fault (i : input) (f : fault) =
  let w : int = width i in
  let h : int = Iarray.length i.inside in
  match f with
  | Too_large -> 333_333 < w || 333_333 < h
  | Maps -> Iarray.length i.measured <> 16 || Iarray.length i.codes <> 4 || Iarray.length i.years <> 3
  | Rows m -> (match map_of i m with Some g -> Iarray.length g <> times m h | None -> false)
  | Row (m, y) -> (match map_of i m with
      | Some g -> (match Vox_iarray.at g y with Some r -> Iarray.length r <> times m w | None -> false)
      | None -> false)
  | Cell (m, x, y) -> (match map_of i m with
      | Some g -> (match Vox_iarray.at g y with
          | Some r -> (match Vox_iarray.at r x with Some v -> not (allowed m v) | None -> false)
          | None -> false)
      | None -> false)
  | Areas -> Iarray.length i.areas <> h || Iarray.length i.small_areas <> h + h + h
  | Area y -> bad_area i.areas y
  | Small_area y -> bad_area i.small_areas y
  | Tables -> (match i.profile with
      | Default d -> Iarray.length d.tables <> 19 || Iarray.length d.lines <> 5
      | Own o -> Iarray.length o.ranges <> 19 || Iarray.length o.wanted <> 5)
  | Test (k, j) -> (match nth_table i.profile k with
      | Some t -> (match Vox_iarray.at t.tests j with
          | Some s -> bad_limit k s.limit || (s.label <> -1 && (s.label < 1 || 5 < s.label))
          | None -> false)
      | None -> false)
  | Order (k, j) -> (match nth_table i.profile k with
      | Some t -> (match Vox_iarray.at t.tests j, Vox_iarray.at t.tests (j + 1) with
          | Some s, Some n -> n.limit <= s.limit
          | Some _, None -> false | None, Some _ -> false | None, None -> false)
      | None -> false)
  | Otherwise k -> (match nth_table i.profile k with
      | Some t -> t.otherwise <> -1 && (t.otherwise < 1 || 5 < t.otherwise) | None -> false)
  | No_label_at_all k -> (match nth_table i.profile k with
      | Some t -> t.otherwise = -1 && unlabelled t.tests (Iarray.length t.tests) | None -> false)
  | No_line k -> (match nth_lines i.profile k with Some t -> Iarray.length t = 0 | None -> false)
  | Line (k, j) -> (match nth_lines i.profile k with
      | Some t -> (match Vox_iarray.at t j with
          | Some l -> l.code < 0 || 255 < l.code || l.gives < 1 || 5 < l.gives | None -> false)
      | None -> false)
  | Twice (k, j, l) -> j < l && (match nth_lines i.profile k with
      | Some t -> (match Vox_iarray.at t j, Vox_iarray.at t l with
          | Some a, Some b -> a.code = b.code
          | Some _, None -> false | None, Some _ -> false | None, None -> false)
      | None -> false)
  | No_range k -> (match nth_ranges i.profile k with Some r -> Iarray.length r = 0 | None -> false)
  | Range (k, j) -> (match nth_ranges i.profile k with
      | Some r -> (match Vox_iarray.at r j with Some one -> bad_range k one | None -> false)
      | None -> false)
  | No_code k -> (match nth_wanted i.profile k with Some c -> Iarray.length c = 0 | None -> false)
  | Code (k, j) -> (match nth_wanted i.profile k with
      | Some c -> (match Vox_iarray.at c j with Some v -> v < first_code k || last_code k < v | None -> false)
      | None -> false)
  | Code_twice (k, j, l) -> j < l && (match nth_wanted i.profile k with
      | Some c -> (match Vox_iarray.at c j, Vox_iarray.at c l with
          | Some a, Some b -> a = b
          | Some _, None -> false | None, Some _ -> false | None, None -> false)
      | None -> false)
  | Weights -> Iarray.length i.weights.climate <> 4 || Iarray.length i.weights.topsoil <> 4
      || Iarray.length i.weights.subsoil <> 4 || Iarray.length i.weights.rooting <> 4
      || Iarray.length i.weights.soil <> 5 || Iarray.length i.weights.topography <> 3
      || Iarray.length i.weights.ecology <> 2 || Iarray.length i.weights.distances <> 3
      || Iarray.length i.weights.final <> 5
  | Weight (g, j) -> (match group i.weights g with
      | Some w -> (match Vox_iarray.at w j with Some v -> v < 0 || 100 < v | None -> false)
      | None -> false)
  | Sum g -> (match i.choices.total with Accept -> false | Refuse -> (match group i.weights g with
      | Some w -> let n : int = members g in
        item w 0 + item w 1 + (if 2 < n then item w 2 else 0) + (if 3 < n then item w 3 else 0)
          + (if 4 < n then item w 4 else 0) <> 100
      | None -> false))
  | Scale -> (match i.choices.scale, i.profile with
      | Wanted, Default _ -> true | Five, Own _ -> true | Two, Own _ -> true
      | Five, Default _ -> false | Two, Default _ -> false | Wanted, Own _ -> false)
  | Mean k -> (match Vox_iarray.at i.sites k with
      | Some s -> not (allowed (Measured 0) s.mean_aridity && allowed (Measured 0) s.mean_aspect)
      | None -> false)

(* {1 One place of each check}

   For each check, [.._at] is what holds at one place when the check says yes, and [.._bad]
   finds a place where it does not hold when the check says no. *)

let rec (numbers_at @ total) (r : int iarray) (low : int) (high : int) (extra : int)
    (k : {k : int | 0 <= k && k < Iarray.length r}) (n : {n : int | 0 <= n && n <= k && numbers_ok r low high extra n}) :
    {u : unit | match Vox_iarray.at r k with Some v -> (low <= v && v <= high) || v = extra | None -> false} =
  numbers_ok_def r low high extra n; item_def r n; Vox_iarray.at_get r k;
  if n = k then () else numbers_at r low high extra k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (numbers_bad @ total) (r : int iarray) (low : int) (high : int) (extra : int)
    (n : {n : int | 0 <= n && n <= Iarray.length r && not (numbers_ok r low high extra n)}) :
    {k : int | 0 <= k && k < Iarray.length r
      && (match Vox_iarray.at r k with Some v -> not ((low <= v && v <= high) || v = extra) | None -> false)} =
  numbers_ok_def r low high extra n; item_def r n;
  let v = Iarray.Refined.get r n in
  Vox_iarray.at_get r n;
  if (low <= v && v <= high) || v = extra then numbers_bad r low high extra (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length r then Iarray.length r - n else 0]

let rec (rows_at @ total) (g : grid) (w : int) (low : int) (high : int) (extra : int)
    (k : {k : int | 0 <= k && k < Iarray.length g}) (n : {n : int | 0 <= n && n <= k && rows_ok g w low high extra n}) :
    {u : unit | match Vox_iarray.at g k with Some v -> Iarray.length v = w && numbers_ok v low high extra 0 | None -> false} =
  rows_ok_def g w low high extra n; Vox_iarray.at_get g k;
  if n = k then () else rows_at g w low high extra k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (rows_bad @ total) (g : grid) (w : int) (low : int) (high : int) (extra : int)
    (n : {n : int | 0 <= n && n <= Iarray.length g && not (rows_ok g w low high extra n)}) :
    {k : int | 0 <= k && k < Iarray.length g
      && (match Vox_iarray.at g k with Some v -> not (Iarray.length v = w && numbers_ok v low high extra 0) | None -> false)} =
  rows_ok_def g w low high extra n;
  let v = Iarray.Refined.get g n in
  Vox_iarray.at_get g n;
  if Iarray.length v = w && numbers_ok v low high extra 0 then rows_bad g w low high extra (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length g then Iarray.length g - n else 0]

let rec (maps_at @ total) (g : grid iarray) (w : int) (h : int) (low : int) (high : int) (extra : int)
    (k : {k : int | 0 <= k && k < Iarray.length g}) (n : {n : int | 0 <= n && n <= k && maps_ok g w h low high extra n}) :
    {u : unit | match Vox_iarray.at g k with Some v -> map_ok v w h low high extra | None -> false} =
  maps_ok_def g w h low high extra n; Vox_iarray.at_get g k;
  if n = k then () else maps_at g w h low high extra k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (maps_bad @ total) (g : grid iarray) (w : int) (h : int) (low : int) (high : int) (extra : int)
    (n : {n : int | 0 <= n && n <= Iarray.length g && not (maps_ok g w h low high extra n)}) :
    {k : int | 0 <= k && k < Iarray.length g
      && (match Vox_iarray.at g k with Some v -> not (map_ok v w h low high extra) | None -> false)} =
  maps_ok_def g w h low high extra n;
  let v = Iarray.Refined.get g n in
  Vox_iarray.at_get g n;
  if map_ok v w h low high extra then maps_bad g w h low high extra (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length g then Iarray.length g - n else 0]

let rec (tables_at @ total) (t : table iarray)
    (k : {k : int | 0 <= k && k < Iarray.length t}) (n : {n : int | 0 <= n && n <= k && tables_ok t n}) :
    {u : unit | match Vox_iarray.at t k with Some v -> table_ok v (road <= k) | None -> false} =
  tables_ok_def t n; Vox_iarray.at_get t k;
  if n = k then () else tables_at t k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (tables_bad @ total) (t : table iarray)
    (n : {n : int | 0 <= n && n <= Iarray.length t && not (tables_ok t n)}) :
    {k : int | 0 <= k && k < Iarray.length t
      && (match Vox_iarray.at t k with Some v -> not (table_ok v (road <= k)) | None -> false)} =
  tables_ok_def t n;
  let v = Iarray.Refined.get t n in
  Vox_iarray.at_get t n;
  if table_ok v (road <= n) then tables_bad t (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length t then Iarray.length t - n else 0]

let rec (lines_at @ total) (t : line iarray)
    (k : {k : int | 0 <= k && k < Iarray.length t}) (n : {n : int | 0 <= n && n <= k && lines_ok t n}) :
    {u : unit | match Vox_iarray.at t k with Some v -> 0 <= v.code && v.code <= 255 && label_ok v.gives && code_label t v.code (k + 1) = unlisted | None -> false} =
  lines_ok_def t n; Vox_iarray.at_get t k;
  if n = k then () else lines_at t k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (lines_bad @ total) (t : line iarray)
    (n : {n : int | 0 <= n && n <= Iarray.length t && not (lines_ok t n)}) :
    {k : int | 0 <= k && k < Iarray.length t
      && (match Vox_iarray.at t k with Some v -> not (0 <= v.code && v.code <= 255 && label_ok v.gives && code_label t v.code (k + 1) = unlisted) | None -> false)} =
  lines_ok_def t n;
  let v = Iarray.Refined.get t n in
  Vox_iarray.at_get t n;
  if 0 <= v.code && v.code <= 255 && label_ok v.gives && code_label t v.code (n + 1) = unlisted then lines_bad t (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length t then Iarray.length t - n else 0]

let rec (code_tables_at @ total) (t : line iarray iarray)
    (k : {k : int | 0 <= k && k < Iarray.length t}) (n : {n : int | 0 <= n && n <= k && code_tables_ok t n}) :
    {u : unit | match Vox_iarray.at t k with Some v -> 0 < Iarray.length v && lines_ok v 0 | None -> false} =
  code_tables_ok_def t n; Vox_iarray.at_get t k;
  if n = k then () else code_tables_at t k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (code_tables_bad @ total) (t : line iarray iarray)
    (n : {n : int | 0 <= n && n <= Iarray.length t && not (code_tables_ok t n)}) :
    {k : int | 0 <= k && k < Iarray.length t
      && (match Vox_iarray.at t k with Some v -> not (0 < Iarray.length v && lines_ok v 0) | None -> false)} =
  code_tables_ok_def t n;
  let v = Iarray.Refined.get t n in
  Vox_iarray.at_get t n;
  if 0 < Iarray.length v && lines_ok v 0 then code_tables_bad t (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length t then Iarray.length t - n else 0]

let rec (ranges_at @ total) (r : range iarray) (far : bool)
    (k : {k : int | 0 <= k && k < Iarray.length r}) (n : {n : int | 0 <= n && n <= k && ranges_ok r far n}) :
    {u : unit | match Vox_iarray.at r k with Some v -> range_ok v far | None -> false} =
  ranges_ok_def r far n; Vox_iarray.at_get r k;
  if n = k then () else ranges_at r far k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (ranges_bad @ total) (r : range iarray) (far : bool)
    (n : {n : int | 0 <= n && n <= Iarray.length r && not (ranges_ok r far n)}) :
    {k : int | 0 <= k && k < Iarray.length r
      && (match Vox_iarray.at r k with Some v -> not (range_ok v far) | None -> false)} =
  ranges_ok_def r far n;
  let v = Iarray.Refined.get r n in
  Vox_iarray.at_get r n;
  if range_ok v far then ranges_bad r far (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length r then Iarray.length r - n else 0]

let rec (wishes_at @ total) (r : range iarray iarray)
    (k : {k : int | 0 <= k && k < Iarray.length r}) (n : {n : int | 0 <= n && n <= k && wishes_ok r n}) :
    {u : unit | match Vox_iarray.at r k with Some v -> 0 < Iarray.length v && ranges_ok v (road <= k) 0 | None -> false} =
  wishes_ok_def r n; Vox_iarray.at_get r k;
  if n = k then () else wishes_at r k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (wishes_bad @ total) (r : range iarray iarray)
    (n : {n : int | 0 <= n && n <= Iarray.length r && not (wishes_ok r n)}) :
    {k : int | 0 <= k && k < Iarray.length r
      && (match Vox_iarray.at r k with Some v -> not (0 < Iarray.length v && ranges_ok v (road <= k) 0) | None -> false)} =
  wishes_ok_def r n;
  let v = Iarray.Refined.get r n in
  Vox_iarray.at_get r n;
  if 0 < Iarray.length v && ranges_ok v (road <= n) 0 then wishes_bad r (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length r then Iarray.length r - n else 0]

let rec (wanted_at @ total) (w : int iarray) (v : int)
    (k : {k : int | 0 <= k && k < Iarray.length w}) (n : {n : int | 0 <= n && n <= k && wanted_ok w v n}) :
    {u : unit | match Vox_iarray.at w k with Some _ -> on_list v (item w k) && not (among w (item w k) (k + 1)) | None -> false} =
  wanted_ok_def w v n; Vox_iarray.at_get w k;
  if n = k then () else wanted_at w v k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (wanted_bad @ total) (w : int iarray) (v : int)
    (n : {n : int | 0 <= n && n <= Iarray.length w && not (wanted_ok w v n)}) :
    {k : int | 0 <= k && k < Iarray.length w
      && (match Vox_iarray.at w k with Some _ -> not (on_list v (item w k) && not (among w (item w k) (k + 1))) | None -> false)} =
  wanted_ok_def w v n;
  Vox_iarray.at_get w n;
  if on_list v (item w n) && not (among w (item w n) (n + 1)) then wanted_bad w v (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length w then Iarray.length w - n else 0]

let rec (wanted_codes_at @ total) (w : int iarray iarray)
    (k : {k : int | 0 <= k && k < Iarray.length w}) (n : {n : int | 0 <= n && n <= k && wanted_codes_ok w n}) :
    {u : unit | match Vox_iarray.at w k with Some v -> 0 < Iarray.length v && wanted_ok v k 0 | None -> false} =
  wanted_codes_ok_def w n; Vox_iarray.at_get w k;
  if n = k then () else wanted_codes_at w k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (wanted_codes_bad @ total) (w : int iarray iarray)
    (n : {n : int | 0 <= n && n <= Iarray.length w && not (wanted_codes_ok w n)}) :
    {k : int | 0 <= k && k < Iarray.length w
      && (match Vox_iarray.at w k with Some v -> not (0 < Iarray.length v && wanted_ok v k 0) | None -> false)} =
  wanted_codes_ok_def w n;
  let v = Iarray.Refined.get w n in
  Vox_iarray.at_get w n;
  if 0 < Iarray.length v && wanted_ok v n 0 then wanted_codes_bad w (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length w then Iarray.length w - n else 0]

let rec (sites_at @ total) (s : site iarray) (w : int) (h : int)
    (k : {k : int | 0 <= k && k < Iarray.length s}) (n : {n : int | 0 <= n && n <= k && sites_ok s w h n}) :
    {u : unit | match Vox_iarray.at s k with Some v -> yes_no_ok v.pixels w h && mean_ok v.mean_aridity && mean_ok v.mean_aspect | None -> false} =
  sites_ok_def s w h n; Vox_iarray.at_get s k;
  if n = k then () else sites_at s w h k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (sites_bad @ total) (s : site iarray) (w : int) (h : int)
    (n : {n : int | 0 <= n && n <= Iarray.length s && not (sites_ok s w h n)}) :
    {k : int | 0 <= k && k < Iarray.length s
      && (match Vox_iarray.at s k with Some v -> not (yes_no_ok v.pixels w h && mean_ok v.mean_aridity && mean_ok v.mean_aspect) | None -> false)} =
  sites_ok_def s w h n;
  let v = Iarray.Refined.get s n in
  Vox_iarray.at_get s n;
  if yes_no_ok v.pixels w h && mean_ok v.mean_aridity && mean_ok v.mean_aspect then sites_bad s w h (n + 1) else n
[@@decreases let n : int = n in if n < Iarray.length s then Iarray.length s - n else 0]

let rec (tests_at @ total) (t : test iarray) (far : bool) (k : {k : int | 0 <= k && k < Iarray.length t})
    (n : {n : int | 0 <= n && n <= k && tests_ok t far n}) :
    {u : unit | match Vox_iarray.at t k with
      | Some s -> limit_ok far s.limit && (label_ok s.label || s.label = -1)
        && (match Vox_iarray.at t (k + 1) with Some m -> s.limit < m.limit | None -> true)
      | None -> false} =
  tests_ok_def t far n; Vox_iarray.at_get t k;
  if n = k then (if k + 1 < Iarray.length t then Vox_iarray.at_get t (k + 1) else Vox_iarray.at_outside t (k + 1))
  else tests_at t far k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (tests_bad @ total) (t : test iarray) (far : bool)
    (n : {n : int | 0 <= n && n <= Iarray.length t && not (tests_ok t far n)}) :
    {k : int | 0 <= k && k < Iarray.length t && (match Vox_iarray.at t k with
      | Some s -> not (limit_ok far s.limit && (label_ok s.label || s.label = -1))
        || (match Vox_iarray.at t (k + 1) with Some m -> m.limit <= s.limit | None -> false)
      | None -> false)} =
  tests_ok_def t far n;
  let s = Iarray.Refined.get t n in
  Vox_iarray.at_get t n;
  if not (limit_ok far s.limit && (label_ok s.label || s.label = -1)) then n
  else if n + 1 < Iarray.length t then begin
    Vox_iarray.at_get t (n + 1);
    if s.limit < (Iarray.Refined.get t (n + 1)).limit then tests_bad t far (n + 1) else n
  end else begin tests_ok_def t far (n + 1); n end
[@@decreases let n : int = n in if n < Iarray.length t then Iarray.length t - n else 0]

(* {2 Codes given twice} *)

let rec (among_at @ total) (w : int iarray) (c : int) (k : {k : int | 0 <= k && k < Iarray.length w && item w k = c})
    (n : {n : int | 0 <= n && n <= k}) : {u : unit | among w c n} =
  among_def w c n; if n = k then () else among_at w c k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (among_place @ total) (w : int iarray) (c : int) (n : {n : int | 0 <= n && among w c n}) :
    {k : int | n <= k && k < Iarray.length w && item w k = c} =
  among_def w c n; if item w n = c then n else among_place w c (n + 1)
[@@decreases let n : int = n in if n < Iarray.length w then Iarray.length w - n else 0]

(* A line with the code gives it a label. *)
let rec (code_at @ total) (t : line iarray) (c : int)
    (k : {k : int | 0 <= k && k < Iarray.length t && (match Vox_iarray.at t k with Some l -> l.code = c | None -> false)})
    (n : {n : int | 0 <= n && n <= k && lines_ok t n}) : {u : unit | 1 <= code_label t c n && code_label t c n <= 5} =
  code_label_def t c n; lines_ok_def t n; Vox_iarray.at_get t k; label_ok_def (Iarray.Refined.get t n).gives;
  if n = k then () else if (Iarray.Refined.get t n).code = c then () else code_at t c k (n + 1)
[@@decreases let n : int = n in let k : int = k in k - n]

let rec (code_place @ total) (t : line iarray) (c : int) (n : {n : int | 0 <= n && code_label t c n <> -1}) :
    {k : int | n <= k && k < Iarray.length t
      && (match Vox_iarray.at t k with Some l -> l.code = c && l.gives = code_label t c n | None -> false)} =
  code_label_def t c n; Vox_iarray.at_get t n;
  if (Iarray.Refined.get t n).code = c then n else code_place t c (n + 1)
[@@decreases let n : int = n in if n < Iarray.length t then Iarray.length t - n else 0]

(* {2 A table without a label} *)

let rec (unlabelled_at @ total) (t : test iarray) (n : {n : int | 0 <= n && unlabelled t n})
    (k : {k : int | 0 <= k && k < n && k < Iarray.length t}) :
    {u : unit | match Vox_iarray.at t k with Some s -> s.label = -1 | None -> false} =
  unlabelled_def t n; Vox_iarray.at_get t k; if k = n - 1 then () else unlabelled_at t (n - 1) k
[@@decreases let n : int = n in n]

let rec (worst_none @ total) (t : {t : table | t.otherwise = -1 && unlabelled t.tests (Iarray.length t.tests)})
    (k : {k : int | 0 <= k && k <= Iarray.length t.tests}) : {u : unit | worst_test t k = -1} =
  worst_test_def t k;
  if k = Iarray.length t.tests then () else begin
    unlabelled_at t.tests (Iarray.length t.tests) k; Vox_iarray.at_get t.tests k; worst_none t (k + 1);
    larger_def (-1) (-1)
  end
[@@decreases let k : int = k in Iarray.length t.tests - k]

let rec (none_labelled @ total) (t : table) (far : bool)
    (k : {k : int | 0 <= k && k <= Iarray.length t.tests && tests_ok t.tests far k && unlabelled t.tests k
      && (label_ok t.otherwise || t.otherwise = -1) && worst_test t k = -1}) :
    {u : unit | t.otherwise = -1 && unlabelled t.tests (Iarray.length t.tests)} =
  worst_test_def t k; tests_ok_def t.tests far k; unlabelled_def t.tests (k + 1);
  if k = Iarray.length t.tests then () else begin
    let s = Iarray.Refined.get t.tests k in
    Vox_iarray.at_get t.tests k; Laws.test_labels t far Nowhere (k + 1);
    label_ok_def s.label; larger_def s.label (worst_test t (k + 1));
    none_labelled t far (k + 1)
  end
[@@decreases let k : int = k in Iarray.length t.tests - k]

(* {1 An accepted input has no fault} *)

let (limits_agree @ total) (k : int) (v : int) : {u : unit | bad_limit k v = not (limit_ok (16 <= k) v)} =
  bad_limit_def k v; limit_ok_def (16 <= k) v; value_ok_def v; metres_def v

let (map_right @ total) (g : grid) (w : int) (h : int) (low : int) (high : int) (extra : int)
    (ok : {u : unit | map_ok g w h low high extra}) (y : int) (x : int) :
    {u : unit | Iarray.length g = h && (match Vox_iarray.at g y with
      | Some r -> Iarray.length r = w && (match Vox_iarray.at r x with
          | Some v -> (low <= v && v <= high) || v = extra | None -> true)
      | None -> true)} =
  map_ok_def g w h low high extra; Vox_iarray.at_outside g y;
  if 0 <= y && y < Iarray.length g then begin
    rows_at g w low high extra y 0; Vox_iarray.at_get g y;
    let r = Iarray.Refined.get g y in
    Vox_iarray.at_outside r x;
    if 0 <= x && x < Iarray.length r then begin
      numbers_at r low high extra x 0; Vox_iarray.at_get r x; item_def r x
    end else ()
  end else ()

(* What a map has to be, by its kind. *)
let[@def] map_fits (i : input) (m : map) (g : grid) =
  let w : int = times m (width i) in let h : int = times m (Iarray.length i.inside) in
  match m with
  | Measured _ -> map_ok g w h (-1_000_000_000) 1_000_000_000 (-2_000_000_000)
  | Codes _ -> map_ok g w h 0 255 (-1) | Years _ -> map_ok g w h 0 255 (-1)
  | Inside -> map_ok g w h 0 1 0 | Roads -> map_ok g w h 0 1 0 | Streams -> map_ok g w h 0 1 0
  | Pixels _ -> map_ok g w h 0 1 0

let (fits @ total) (i : {i : input | acceptable i}) (m : map) :
    {u : unit | match map_of i m with Some g -> map_fits i m g | None -> true} =
  let w = width i in let h = height i in
  acceptable_def i; map_of_def i m; height_def i; times_def m w; times_def m h;
  yes_no_ok_def i.inside w h; yes_no_ok_def i.roads w h; yes_no_ok_def i.streams w h;
  match m with
  | Inside -> map_fits_def i m i.inside | Roads -> map_fits_def i m i.roads | Streams -> map_fits_def i m i.streams
  | Measured k -> Vox_iarray.at_outside i.measured k;
    if 0 <= k && k < Iarray.length i.measured then begin
      maps_at i.measured w h (-1_000_000_000) 1_000_000_000 no_value k 0; Vox_iarray.at_get i.measured k;
      map_fits_def i m (Iarray.Refined.get i.measured k) end else ()
  | Codes k -> Vox_iarray.at_outside i.codes k;
    if 0 <= k && k < Iarray.length i.codes then begin
      maps_at i.codes w h 0 255 no_code k 0; Vox_iarray.at_get i.codes k;
      map_fits_def i m (Iarray.Refined.get i.codes k) end else ()
  | Years k -> Vox_iarray.at_outside i.years k;
    if 0 <= k && k < Iarray.length i.years then begin
      maps_at i.years (3 * w) (3 * h) 0 255 no_code k 0; Vox_iarray.at_get i.years k;
      map_fits_def i m (Iarray.Refined.get i.years k) end else ()
  | Pixels k -> Vox_iarray.at_outside i.sites k;
    if 0 <= k && k < Iarray.length i.sites then begin
      sites_at i.sites w h k 0; Vox_iarray.at_get i.sites k;
      let s = Iarray.Refined.get i.sites k in
      yes_no_ok_def s.pixels w h; map_fits_def i m s.pixels end else ()


let (area_right @ total) (a : int iarray) (h : {h : int | areas_ok a h}) (y : int) :
    {u : unit | Iarray.length a = h && not (bad_area a y)} =
  areas_ok_def a h; bad_area_def a y; Vox_iarray.at_outside a y;
  if 0 <= y && y < Iarray.length a then begin numbers_at a 1 100_000_000 1 y 0; Vox_iarray.at_get a y; item_def a y end
  else ()

(* A map that fits has the right rows, and allowed numbers in them. *)
let (map_places @ total) (i : input) (m : map) (g : {g : grid | map_fits i m g}) (x : int) (y : int) :
    {u : unit | Iarray.length g = times m (Iarray.length i.inside) && (match Vox_iarray.at g y with
      | Some r -> Iarray.length r = times m (width i)
        && (match Vox_iarray.at r x with Some v -> allowed m v | None -> true)
      | None -> true)} =
  let w = times m (width i) in let h = times m (Iarray.length i.inside) in
  map_fits_def i m g;
  (match Vox_iarray.at g y with
    | None -> () | Some r -> (match Vox_iarray.at r x with None -> () | Some v -> allowed_def m v));
  match m with
  | Measured _ -> map_right g w h (-1_000_000_000) 1_000_000_000 (-2_000_000_000) () y x
  | Codes _ -> map_right g w h 0 255 (-1) () y x | Years _ -> map_right g w h 0 255 (-1) () y x
  | Inside -> map_right g w h 0 1 0 () y x | Roads -> map_right g w h 0 1 0 () y x
  | Streams -> map_right g w h 0 1 0 () y x | Pixels _ -> map_right g w h 0 1 0 () y x

let (map_none @ total) (i : {i : input | acceptable i}) (m : map) (x : int) (y : int) :
    {u : unit | not (is_fault i (Rows m)) && not (is_fault i (Row (m, y))) && not (is_fault i (Cell (m, x, y)))} =
  fits i m; is_fault_def i (Rows m); is_fault_def i (Row (m, y)); is_fault_def i (Cell (m, x, y));
  match map_of i m with None -> () | Some g -> map_places i m g x y

(* {2 The profile} *)

let (table_right @ total) (p : {p : profile | profile_ok p}) (k : int) :
    {u : unit | match nth_table p k with Some t -> table_ok t (16 <= k) | None -> true} =
  profile_ok_def p; nth_table_def p k;
  match p with
  | Own _ -> ()
  | Default d -> Vox_iarray.at_outside d.tables k;
    if 0 <= k && k < Iarray.length d.tables then tables_at d.tables k 0 else ()

let (lines_right @ total) (p : {p : profile | profile_ok p}) (k : int) :
    {u : unit | match nth_lines p k with Some t -> 0 < Iarray.length t && lines_ok t 0 | None -> true} =
  profile_ok_def p; nth_lines_def p k;
  match p with
  | Own _ -> ()
  | Default d -> Vox_iarray.at_outside d.lines k;
    if 0 <= k && k < Iarray.length d.lines then code_tables_at d.lines k 0 else ()

let (ranges_right @ total) (p : {p : profile | profile_ok p}) (k : int) :
    {u : unit | match nth_ranges p k with Some r -> 0 < Iarray.length r && ranges_ok r (16 <= k) 0 | None -> true} =
  profile_ok_def p; nth_ranges_def p k;
  match p with
  | Default _ -> ()
  | Own o -> Vox_iarray.at_outside o.ranges k;
    if 0 <= k && k < Iarray.length o.ranges then wishes_at o.ranges k 0 else ()

let (wanted_right @ total) (p : {p : profile | profile_ok p}) (k : int) :
    {u : unit | match nth_wanted p k with Some c -> 0 < Iarray.length c && wanted_ok c k 0 | None -> true} =
  profile_ok_def p; nth_wanted_def p k;
  match p with
  | Default _ -> ()
  | Own o -> Vox_iarray.at_outside o.wanted k;
    if 0 <= k && k < Iarray.length o.wanted then wanted_codes_at o.wanted k 0 else ()

let rec (lines_from @ total) (t : line iarray) (n : {n : int | 0 <= n && lines_ok t n})
    (k : {k : int | n <= k && k <= Iarray.length t}) : {u : unit | lines_ok t k} =
  lines_ok_def t n; if n = k then () else lines_from t (n + 1) k
[@@decreases let n : int = n in let k : int = k in k - n]

let (range_agrees @ total) (k : int) (r : range) : {u : unit | bad_range k r = not (range_ok r (16 <= k))} =
  bad_range_def k r; range_ok_def r (16 <= k);
  match r with
  | From_to (a, b) -> limits_agree k a; limits_agree k b | Below b -> limits_agree k b | Above a -> limits_agree k a

(* There are lists for the five codes only. *)
let (code_agrees @ total) (k : {k : int | 0 <= k && k < 5}) (v : int) :
    {u : unit | on_list k v = not (v < first_code k || last_code k < v)} =
  on_list_def k v; first_code_def k; last_code_def k

let (table_none @ total) (i : {i : input | acceptable i}) (k : int) (j : int) :
    {u : unit | not (is_fault i (Test (k, j))) && not (is_fault i (Order (k, j)))
      && not (is_fault i (Otherwise k)) && not (is_fault i (No_label_at_all k))} =
  acceptable_def i; table_right i.profile k;
  is_fault_def i (Test (k, j)); is_fault_def i (Order (k, j)); is_fault_def i (Otherwise k);
  is_fault_def i (No_label_at_all k);
  match nth_table i.profile k with
  | None -> ()
  | Some t ->
    table_ok_def t (16 <= k); label_ok_def t.otherwise; Vox_iarray.at_outside t.tests j;
    (if t.otherwise = -1 && unlabelled t.tests (Iarray.length t.tests) then worst_none t 0 else ());
    if 0 <= j && j < Iarray.length t.tests then begin
      let s = Iarray.Refined.get t.tests j in
      tests_at t.tests (16 <= k) j 0; Vox_iarray.at_get t.tests j; limits_agree k s.limit; label_ok_def s.label
    end else ()

let (lines_none @ total) (i : {i : input | acceptable i}) (k : int) (j : int) (l : int) :
    {u : unit | not (is_fault i (No_line k)) && not (is_fault i (Line (k, j))) && not (is_fault i (Twice (k, j, l)))} =
  acceptable_def i; lines_right i.profile k;
  is_fault_def i (No_line k); is_fault_def i (Line (k, j)); is_fault_def i (Twice (k, j, l));
  match nth_lines i.profile k with
  | None -> ()
  | Some t ->
    Vox_iarray.at_outside t j; Vox_iarray.at_outside t l;
    if 0 <= j && j < Iarray.length t then begin
      let a = Iarray.Refined.get t j in
      lines_at t j 0; Vox_iarray.at_get t j; label_ok_def a.gives;
      if j < l && l < Iarray.length t then begin
        Vox_iarray.at_get t l;
        if (Iarray.Refined.get t l).code = a.code then begin lines_from t 0 (j + 1); code_at t a.code l (j + 1) end else ()
      end else ()
    end else ()

let (own_none @ total) (i : {i : input | acceptable i}) (k : int) (j : int) (l : int) :
    {u : unit | not (is_fault i (No_range k)) && not (is_fault i (Range (k, j))) && not (is_fault i (No_code k))
      && not (is_fault i (Code (k, j))) && not (is_fault i (Code_twice (k, j, l)))} =
  acceptable_def i; ranges_right i.profile k; wanted_right i.profile k;
  is_fault_def i (No_range k); is_fault_def i (Range (k, j)); is_fault_def i (No_code k);
  is_fault_def i (Code (k, j)); is_fault_def i (Code_twice (k, j, l));
  (match nth_ranges i.profile k with
    | None -> ()
    | Some r -> Vox_iarray.at_outside r j;
      if 0 <= j && j < Iarray.length r then begin
        ranges_at r (16 <= k) j 0; Vox_iarray.at_get r j; range_agrees k (Iarray.Refined.get r j)
      end else ());
  match nth_wanted i.profile k with
  | None -> ()
  | Some c -> Vox_iarray.at_outside c j; Vox_iarray.at_outside c l;
    if 0 <= j && j < Iarray.length c then begin
      wanted_at c k j 0; Vox_iarray.at_get c j; item_def c j;
      profile_ok_def i.profile; nth_wanted_def i.profile k;
      (match i.profile with Default _ -> () | Own o -> Vox_iarray.at_outside o.wanted k);
      code_agrees k (item c j);
      if j < l && l < Iarray.length c then begin
        Vox_iarray.at_get c l; item_def c l;
        if item c l = item c j then among_at c (item c j) l (j + 1) else ()
      end else ()
    end else ()

(* {2 Weights} *)

let (five_of @ total) (w : int iarray) (n : {n : int | 2 <= n && n <= 5}) :
    {u : unit | added w n = item w 0 + item w 1 + (if 2 < n then item w 2 else 0) + (if 3 < n then item w 3 else 0)
      + (if 4 < n then item w 4 else 0)} =
  added_def w 5; added_def w 4; added_def w 3; added_def w 2; added_def w 1; added_def w 0

let[@def] group_fault (total : total) (w : int iarray) (n : int) (j : int) =
  Iarray.length w <> n || (match Vox_iarray.at w j with Some v -> v < 0 || 100 < v | None -> false)
  || (match total with Accept -> false | Refuse -> item w 0 + item w 1 + (if 2 < n then item w 2 else 0)
      + (if 3 < n then item w 3 else 0) + (if 4 < n then item w 4 else 0) <> 100)

let (group_right @ total) (total : total) (n : {n : int | 2 <= n && n <= 5}) (w : {w : int iarray | group_ok total w n}) (j : int) :
    {u : unit | not (group_fault total w n j)} =
  group_ok_def total w n; group_fault_def total w n j; five_of w n; Vox_iarray.at_outside w j;
  if 0 <= j && j < Iarray.length w then begin numbers_at w 0 100 0 j 0; Vox_iarray.at_get w j; item_def w j end else ()

(* A weight that is wrong, or 0. *)
let (group_bad @ total) (total : total) (n : {n : int | 2 <= n && n <= 5}) (w : {w : int iarray | not (group_ok total w n)}) :
    {j : int | group_fault total w n j} =
  group_ok_def total w n; five_of w n;
  if numbers_ok w 0 100 0 0 then begin group_fault_def total w n 0; 0 end
  else begin
    let j = numbers_bad w 0 100 0 0 in
    group_fault_def total w n j; Vox_iarray.at_get w j; item_def w j; j
  end

let (weights_none @ total) (i : {i : input | acceptable i}) (g : int) (j : int) :
    {u : unit | not (is_fault i Weights) && not (is_fault i (Weight (g, j))) && not (is_fault i (Sum g))} =
  acceptable_def i; let t = i.choices.total in let w = i.weights in
  weights_ok_def t w; is_fault_def i Weights; is_fault_def i (Weight (g, j)); is_fault_def i (Sum g);
  group_def w g; members_def g;
  group_right t 4 w.climate j; group_right t 4 w.topsoil j; group_right t 4 w.subsoil j; group_right t 4 w.rooting j;
  group_right t 5 w.soil j; group_right t 3 w.topography j; group_right t 2 w.ecology j; group_right t 3 w.distances j;
  group_right t 5 w.final j;
  group_fault_def t w.climate 4 j; group_fault_def t w.topsoil 4 j; group_fault_def t w.subsoil 4 j;
  group_fault_def t w.rooting 4 j; group_fault_def t w.soil 5 j; group_fault_def t w.topography 3 j;
  group_fault_def t w.ecology 2 j; group_fault_def t w.distances 3 j; group_fault_def t w.final 5 j

let (mean_agrees @ total) (v : int) : {u : unit | mean_ok v = allowed (Measured 0) v} =
  mean_ok_def v; value_ok_def v; allowed_def (Measured 0) v

(* {2 All faults} *)

let (none @ total) (i : {i : input | acceptable i}) (f : fault) : {u : unit | not (is_fault i f)} =
  is_fault_def i f; acceptable_def i; height_def i; width_def i;
  match f with
  | Rows m -> map_none i m 0 0
  | Row (m, y) -> map_none i m 0 y
  | Cell (m, x, y) -> map_none i m x y
  | Area y -> area_right i.areas (height i) y
  | Small_area y -> area_right i.small_areas (3 * height i) y
  | Areas -> areas_ok_def i.areas (height i); areas_ok_def i.small_areas (3 * height i)
  | Tables -> profile_ok_def i.profile
  | Test (k, j) -> table_none i k j
  | Order (k, j) -> table_none i k j
  | Otherwise k -> table_none i k 0
  | No_label_at_all k -> table_none i k 0
  | No_line k -> lines_none i k 0 0
  | Line (k, j) -> lines_none i k j 0
  | Twice (k, j, l) -> lines_none i k j l
  | No_range k -> own_none i k 0 0
  | Range (k, j) -> own_none i k j 0
  | No_code k -> own_none i k 0 0
  | Code (k, j) -> own_none i k j 0
  | Code_twice (k, j, l) -> own_none i k j l
  | Weights -> weights_none i 0 0
  | Weight (g, j) -> weights_none i g j
  | Sum g -> weights_none i g 0
  | Scale -> scale_ok_def i.profile i.choices.scale
  | Mean k ->
    Vox_iarray.at_outside i.sites k;
    if 0 <= k && k < Iarray.length i.sites then begin
      let s = Iarray.Refined.get i.sites k in
      sites_at i.sites (width i) (height i) k 0; Vox_iarray.at_get i.sites k; mean_agrees s.mean_aridity; mean_agrees s.mean_aspect
    end else ()
  | Too_large -> ()
  | Maps -> ()

(* {1 An input that is not accepted has a fault} *)

let (map_bad @ total) (i : input) (m : map) (g : {g : grid | not (map_fits i m g)
      && (match map_of i m with Some a -> a === g | None -> false)}) : {f : fault | is_fault i f} =
  let w = times m (width i) in let h = times m (Iarray.length i.inside) in
  map_fits_def i m g;
  let low = match m with Measured _ -> -1_000_000_000 | Codes _ -> 0 | Years _ -> 0 | Inside -> 0 | Roads -> 0 | Streams -> 0 | Pixels _ -> 0 in
  let high = match m with Measured _ -> 1_000_000_000 | Codes _ -> 255 | Years _ -> 255 | Inside -> 1 | Roads -> 1 | Streams -> 1 | Pixels _ -> 1 in
  let extra = match m with Measured _ -> -2_000_000_000 | Codes _ -> -1 | Years _ -> -1 | Inside -> 0 | Roads -> 0 | Streams -> 0 | Pixels _ -> 0 in
  map_ok_def g w h low high extra;
  if Iarray.length g <> h then begin is_fault_def i (Rows m); Rows m end
  else begin
    let y = rows_bad g w low high extra 0 in
    let r = Iarray.Refined.get g y in
    Vox_iarray.at_get g y;
    if Iarray.length r <> w then begin is_fault_def i (Row (m, y)); Row (m, y) end
    else begin
      let x = numbers_bad r low high extra 0 in
      let v = Iarray.Refined.get r x in
      Vox_iarray.at_get r x; item_def r x; allowed_def m v; is_fault_def i (Cell (m, x, y));
      Cell (m, x, y)
    end
  end

let (table_bad @ total) (i : input) (k : int) (t : {t : table | not (table_ok t (16 <= k))
      && (match nth_table i.profile k with Some a -> a === t | None -> false)}) : {f : fault | is_fault i f} =
  table_ok_def t (16 <= k); label_ok_def t.otherwise;
  if not (tests_ok t.tests (16 <= k) 0) then begin
    let j = tests_bad t.tests (16 <= k) 0 in
    let s = Iarray.Refined.get t.tests j in
    Vox_iarray.at_get t.tests j; limits_agree k s.limit; label_ok_def s.label;
    is_fault_def i (Test (k, j)); is_fault_def i (Order (k, j));
    if bad_limit k s.limit || (s.label <> -1 && (s.label < 1 || 5 < s.label)) then Test (k, j) else Order (k, j)
  end
  else if t.otherwise <> -1 && (t.otherwise < 1 || 5 < t.otherwise) then begin is_fault_def i (Otherwise k); Otherwise k end
  else begin
    unlabelled_def t.tests 0; none_labelled t (16 <= k) 0; is_fault_def i (No_label_at_all k); No_label_at_all k
  end

let (lines_wrong @ total) (i : input) (k : int) (t : {t : line iarray | not (0 < Iarray.length t && lines_ok t 0)
      && (match nth_lines i.profile k with Some a -> a === t | None -> false)}) : {f : fault | is_fault i f} =
  if Iarray.length t = 0 then begin is_fault_def i (No_line k); No_line k end
  else begin
    let j = lines_bad t 0 in
    let l = Iarray.Refined.get t j in
    Vox_iarray.at_get t j; label_ok_def l.gives;
    if l.code < 0 || 255 < l.code || l.gives < 1 || 5 < l.gives then begin is_fault_def i (Line (k, j)); Line (k, j) end
    else begin
      let n = code_place t l.code (j + 1) in
      is_fault_def i (Twice (k, j, n)); Twice (k, j, n)
    end
  end

let (ranges_wrong @ total) (i : input) (k : int) (r : {r : range iarray | not (0 < Iarray.length r && ranges_ok r (16 <= k) 0)
      && (match nth_ranges i.profile k with Some a -> a === r | None -> false)}) : {f : fault | is_fault i f} =
  if Iarray.length r = 0 then begin is_fault_def i (No_range k); No_range k end
  else begin
    let j = ranges_bad r (16 <= k) 0 in
    Vox_iarray.at_get r j; range_agrees k (Iarray.Refined.get r j); is_fault_def i (Range (k, j)); Range (k, j)
  end

let (codes_wrong @ total) (i : input) (k : {k : int | 0 <= k && k < 5}) (c : {c : int iarray | not (0 < Iarray.length c && wanted_ok c k 0)
      && (match nth_wanted i.profile k with Some a -> a === c | None -> false)}) : {f : fault | is_fault i f} =
  if Iarray.length c = 0 then begin is_fault_def i (No_code k); No_code k end
  else begin
    let j = wanted_bad c k 0 in
    Vox_iarray.at_get c j; item_def c j; code_agrees k (item c j);
    if not (on_list k (item c j)) then begin is_fault_def i (Code (k, j)); Code (k, j) end
    else begin
      let n = among_place c (item c j) (j + 1) in
      Vox_iarray.at_get c n; item_def c n; is_fault_def i (Code_twice (k, j, n)); Code_twice (k, j, n)
    end
  end

let (profile_bad @ total) (i : {i : input | not (profile_ok i.profile)}) : {f : fault | is_fault i f} =
  profile_ok_def i.profile;
  match i.profile with
  | Default d ->
    if Iarray.length d.tables <> 19 || Iarray.length d.lines <> 5 then begin is_fault_def i Tables; Tables end
    else if not (tables_ok d.tables 0) then begin
      let k = tables_bad d.tables 0 in
      nth_table_def i.profile k; Vox_iarray.at_get d.tables k; table_bad i k (Iarray.Refined.get d.tables k)
    end else begin
      let k = code_tables_bad d.lines 0 in
      nth_lines_def i.profile k; Vox_iarray.at_get d.lines k; lines_wrong i k (Iarray.Refined.get d.lines k)
    end
  | Own o ->
    if Iarray.length o.ranges <> 19 || Iarray.length o.wanted <> 5 then begin is_fault_def i Tables; Tables end
    else if not (wishes_ok o.ranges 0) then begin
      let k = wishes_bad o.ranges 0 in
      nth_ranges_def i.profile k; Vox_iarray.at_get o.ranges k; ranges_wrong i k (Iarray.Refined.get o.ranges k)
    end else begin
      let k = wanted_codes_bad o.wanted 0 in
      nth_wanted_def i.profile k; Vox_iarray.at_get o.wanted k; codes_wrong i k (Iarray.Refined.get o.wanted k)
    end

let (group_wrong @ total) (i : input) (g : {g : int | 0 <= g && g <= 8})
    (w : {w : int iarray | not (group_ok i.choices.total w (members g))
      && (match group i.weights g with Some a -> a === w | None -> false)}) : {f : fault | is_fault i f} =
  let t = i.choices.total in
  members_def g; group_def i.weights g;
  let j = group_bad t (members g) w in
  group_fault_def t w (members g) j;
  is_fault_def i Weights; is_fault_def i (Weight (g, j)); is_fault_def i (Sum g);
  if Iarray.length w <> members g then Weights
  else if (match Vox_iarray.at w j with Some v -> v < 0 || 100 < v | None -> false) then Weight (g, j)
  else Sum g

let (weights_bad @ total) (i : {i : input | not (weights_ok i.choices.total i.weights)}) : {f : fault | is_fault i f} =
  let t = i.choices.total in let w = i.weights in
  weights_ok_def t w;
  members_def 0; members_def 1; members_def 2; members_def 3; members_def 4; members_def 5; members_def 6; members_def 7; members_def 8;
  group_def w 0; group_def w 1; group_def w 2; group_def w 3; group_def w 4; group_def w 5; group_def w 6; group_def w 7; group_def w 8;
  if not (group_ok t w.climate 4) then group_wrong i 0 w.climate
  else if not (group_ok t w.topsoil 4) then group_wrong i 1 w.topsoil
  else if not (group_ok t w.subsoil 4) then group_wrong i 2 w.subsoil
  else if not (group_ok t w.rooting 4) then group_wrong i 3 w.rooting
  else if not (group_ok t w.soil 5) then group_wrong i 4 w.soil
  else if not (group_ok t w.topography 3) then group_wrong i 5 w.topography
  else if not (group_ok t w.ecology 2) then group_wrong i 6 w.ecology
  else if not (group_ok t w.distances 3) then group_wrong i 7 w.distances
  else group_wrong i 8 w.final

let (area_fault @ total) (a : int iarray) (h : {h : int | Iarray.length a = h && not (areas_ok a h)}) : {y : int | bad_area a y} =
  areas_ok_def a h;
  let y = numbers_bad a 1 100_000_000 1 0 in
  bad_area_def a y; Vox_iarray.at_get a y; item_def a y; y

let (find @ total) (i : {i : input | not (acceptable i)}) : {f : fault | is_fault i f} =
  let w = width i in let h = height i in
  acceptable_def i; height_def i; width_def i;
  is_fault_def i Too_large; is_fault_def i Maps; is_fault_def i Areas; is_fault_def i Scale;
  map_of_def i Inside; map_of_def i Roads; map_of_def i Streams;
  times_def Inside w; times_def Inside h; times_def Roads w; times_def Roads h; times_def Streams w; times_def Streams h;
  if 333_333 < w || 333_333 < h then Too_large
  else if not (yes_no_ok i.inside w h) then begin
    yes_no_ok_def i.inside w h; map_fits_def i Inside i.inside; map_bad i Inside i.inside end
  else if Iarray.length i.measured <> 16 || Iarray.length i.codes <> 4 || Iarray.length i.years <> 3 then Maps
  else if not (maps_ok i.measured w h (-1_000_000_000) 1_000_000_000 no_value 0) then begin
    let k = maps_bad i.measured w h (-1_000_000_000) 1_000_000_000 no_value 0 in
    let g = Iarray.Refined.get i.measured k in
    let m = Measured k in
    map_of_def i m; Vox_iarray.at_get i.measured k; times_def m w; times_def m h; map_fits_def i m g; map_bad i m g end
  else if not (maps_ok i.codes w h 0 255 no_code 0) then begin
    let k = maps_bad i.codes w h 0 255 no_code 0 in
    let g = Iarray.Refined.get i.codes k in
    let m = Codes k in
    map_of_def i m; Vox_iarray.at_get i.codes k; times_def m w; times_def m h; map_fits_def i m g; map_bad i m g end
  else if not (yes_no_ok i.roads w h) then begin
    yes_no_ok_def i.roads w h; map_fits_def i Roads i.roads; map_bad i Roads i.roads end
  else if not (yes_no_ok i.streams w h) then begin
    yes_no_ok_def i.streams w h; map_fits_def i Streams i.streams; map_bad i Streams i.streams end
  else if not (maps_ok i.years (3 * w) (3 * h) 0 255 no_code 0) then begin
    let k = maps_bad i.years (3 * w) (3 * h) 0 255 no_code 0 in
    let g = Iarray.Refined.get i.years k in
    let m = Years k in
    map_of_def i m; Vox_iarray.at_get i.years k; times_def m w; times_def m h; map_fits_def i m g; map_bad i m g end
  else if Iarray.length i.areas <> h || Iarray.length i.small_areas <> 3 * h then Areas
  else if not (areas_ok i.areas h) then begin
    let y = area_fault i.areas h in is_fault_def i (Area y); Area y end
  else if not (areas_ok i.small_areas (3 * h)) then begin
    let y = area_fault i.small_areas (3 * h) in is_fault_def i (Small_area y); Small_area y end
  else if not (profile_ok i.profile) then profile_bad i
  else if not (weights_ok i.choices.total i.weights) then weights_bad i
  else if not (scale_ok i.profile i.choices.scale) then begin scale_ok_def i.profile i.choices.scale; Scale end
  else begin
    let k = sites_bad i.sites w h 0 in
    let s = Iarray.Refined.get i.sites k in
    Vox_iarray.at_get i.sites k; is_fault_def i (Mean k); mean_agrees s.mean_aridity; mean_agrees s.mean_aspect;
    if mean_ok s.mean_aridity && mean_ok s.mean_aspect then begin
      let m = Pixels k in
      yes_no_ok_def s.pixels w h; map_of_def i m; times_def m w; times_def m h; map_fits_def i m s.pixels;
      map_bad i m s.pixels
    end else Mean k
  end
