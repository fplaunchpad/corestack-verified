(* The region of each cell and the mark for India a second time.

   In an accepted file number 1 and 2 are the first row and column of the part, 3 and 4 its rows H and columns W, 5 is H W, 6 the unit u, 7 how many areas
   there are and 8 how many outlines of the mainland. Number 9 + W r + c is 1 for land. Then come the areas and the mainland. They are not read here,
   but given, and it is said which numbers the file has when they are written down in it. *)
open Numbers
open Common_spec
open Outline_spec
open Region_spec
open Common_told

module Says = struct
  (* {2 The outlines as numbers of the file}  Each gives the place behind what it has gone over, and -1 when a number of the file is another one. *)
  let[@def] rec lens_ring (l : ring) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && lens_ring later (n - 1)
  let[@def] rec lens_part (l : part) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && lens_part later (n - 1)
  let[@def] rec lens_region (l : region) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && lens_region later (n - 1)
  let[@def] rec lens_areas (l : area list) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && lens_areas later (n - 1)
  let[@def] inside (b : bytes) (i : int) = 0 <= i && i < count b
  (* x and y of each corner. The numbers of [l] are 40 times those of the file, whose unit is 40 times as long. *)
  let[@def] rec after_corners (b : bytes) (i : int) (l : ring) : int =
    match l with
    | [] -> i
    | p :: later -> if inside b i && inside b (i + 1) && p.x = Bigint.mul 40Z (Bigint.of_int (num b i)) && p.y = Bigint.mul 40Z (Bigint.of_int (num b (i + 1))) then after_corners b (i + 2) later else -1
  let[@def] rec after_rings (b : bytes) (i : int) (l : part) : int =
    match l with [] -> i | r :: later -> if inside b i && lens_ring r (num b i) then after_rings b (after_corners b (i + 1) r) later else -1
  let[@def] rec after_parts (b : bytes) (i : int) (l : region) : int =
    match l with [] -> i | p :: later -> if inside b i && lens_part p (num b i) then after_parts b (after_rings b (i + 1) p) later else -1
  (* The code of an area, how many parts it has, and the parts. *)
  let[@def] rec after_areas (b : bytes) (i : int) (l : area list) : int =
    match l with [] -> i | a :: later -> if inside b i && inside b (i + 1) && num b i = a.code && lens_region a.outline (num b (i + 1)) then after_areas b (after_parts b (i + 2) a.outline) later else -1
  let[@def] rec after_mainland (b : bytes) (i : int) (l : area list) : int =
    match l with [] -> i | a :: later -> if inside b i && a.code = 1 && lens_region a.outline (num b i) then after_mainland b (after_parts b (i + 1) a.outline) later else -1
  (* Behind the marks for land the file has these areas, then these outlines, and nothing else. *)
  let[@def] written (b : bytes) (tehsils : area list) (country : area list) =
    lens_areas tehsils (num b 7) && lens_areas country (num b 8) && 9 + num b 5 <= count b && after_mainland b (after_areas b (9 + num b 5) tehsils) country = count b
  let[@def] head (b : bytes) = 9 <= count b && 8 * count b = Iarray.length b && 0 <= num b 5 && num b 5 <= count b && 1 <= num b 6 && num b 6 <= 10_000_000_000_000_000

  (* {2 Cells} *)

  (* The centre of row r and column c of the part. A degree is 40 u. *)
  let[@def] x_of (b : bytes) (c : int) : Bigint.t = Bigint.mul (Bigint.of_int (num b 6)) (Bigint.of_int (2 * (num b 2 + c) - 7_199))
  let[@def] y_of (b : bytes) (r : int) : Bigint.t = Bigint.mul (Bigint.of_int (num b 6)) (Bigint.of_int (1_999 - 2 * (num b 1 + r)))
  (* The outline has a part whose rings go around the centre an odd number of times. *)
  let[@def] holds (b : bytes) (o : region) (r : int) (c : int) = Bigint.( <= ) 1Z (Outline_laws.parts_with o (x_of b c) (y_of b r))
  (* The areas with a code. *)
  let[@def] rec some_area (b : bytes) (l : area list) (r : int) (c : int) = match l with [] -> false | a :: later -> some_area b later r c || (a.code <> 0 && holds b a.outline r c)
  let[@def] rec some_outline (b : bytes) (l : area list) (r : int) (c : int) = match l with [] -> false | a :: later -> some_outline b later r c || holds b a.outline r c
  (* [k] is the code of an area that has the cell, and no area behind it has the cell. It is 0 when no area has it. *)
  let[@def] rec has_code (b : bytes) (l : area list) (r : int) (c : int) (k : int) =
    match l with [] -> k = 0 | a :: later -> if some_area b later r c then has_code b later r c k else if a.code <> 0 && holds b a.outline r c then k = a.code else k = 0

  let[@def] on_part (b : bytes) (r : int) (c : int) = 0 <= r && r < num b 3 && 0 <= c && c < num b 4
  (* Of the cells (a, e) and (p, q) the first is nearer to (r, c). When both are equally near it is further north, or in the same row and not further east. *)
  let[@def] apart (r : int) (c : int) (a : int) (e : int) : Bigint.t =
    Bigint.add (Bigint.mul (Bigint.of_int (a - r)) (Bigint.of_int (a - r))) (Bigint.mul (Bigint.of_int (e - c)) (Bigint.of_int (e - c)))
  let[@def] comes_first (r : int) (c : int) (a : int) (e : int) (p : int) (q : int) =
    let one = apart r c a e in let other = apart r c p q in Bigint.( <= ) one other && (Bigint.( < ) one other || a < p || (a = p && e <= q))
end
open Says

(* {1 The numbers of the file and the outlines} *)

let rec (corners_told @ total) (b : bytes) (i : {i : int | 0 <= i && i <= count b}) (n : {n : int | 0 <= n && n <= count b && i + 2 * n <= count b}) :
    {u : unit | after_corners b i (corners b i n) = i + 2 * n && lens_ring (corners b i n) n} =
  count_def b; corners_def b i n; after_corners_def b i (corners b i n); lens_ring_def (corners b i n) n; corner_def b i; inside_def b i; inside_def b (i + 1); if 0 < n then corners_told b (i + 2) (n - 1) else ()
[@@decreases let n : int = n in n]
let rec (rings_told @ total) (b : bytes) (i : {i : int | 0 <= i && i <= count b}) (n : int) :
    {u : unit | match rings b i n with Broken_part -> true | Rings (l, j) -> after_rings b i l = j && lens_part l n && i <= j && j <= count b} =
  count_def b; rings_def b i n; inside_def b i;
  match rings b i n with
  | Broken_part -> ()
  | Rings (l, j) ->
    after_rings_def b i l; lens_part_def l n;
    if 0 < n then begin let m = num b i in corners_told b (i + 1) m; rings_told b (i + 1 + 2 * m) (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (parts_told @ total) (b : bytes) (i : {i : int | 0 <= i && i <= count b}) (n : int) :
    {u : unit | match parts b i n with Broken_outline -> true | Parts (l, j) -> after_parts b i l = j && lens_region l n && i <= j && j <= count b} =
  count_def b; parts_def b i n; inside_def b i;
  if 0 < n && count b <= i then begin num_def b i; far_def (); rings_def b (i + 1) (num b i) end
  else match parts b i n with
  | Broken_outline -> ()
  | Parts (l, j) ->
    after_parts_def b i l; lens_region_def l n;
    if 0 < n then begin rings_told b (i + 1) (num b i); (match rings b (i + 1) (num b i) with Broken_part -> () | Rings (_, next) -> parts_told b next (n - 1)) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (areas_told @ total) (b : bytes) (i : {i : int | 0 <= i && i <= count b}) (n : int) :
    {u : unit | match areas b i n with Broken -> true | Areas (l, j) -> after_areas b i l = j && lens_areas l n && i <= j && j <= count b} =
  count_def b; areas_def b i n; inside_def b i; inside_def b (i + 1);
  if 0 < n && count b <= i + 1 then begin num_def b (i + 1); far_def (); parts_def b (i + 2) (num b (i + 1)) end
  else match areas b i n with
  | Broken -> ()
  | Areas (l, j) ->
    after_areas_def b i l; lens_areas_def l n;
    if 0 < n then begin parts_told b (i + 2) (num b (i + 1)); (match parts b (i + 2) (num b (i + 1)) with Broken_outline -> () | Parts (_, next) -> areas_told b next (n - 1)) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (mainland_told @ total) (b : bytes) (i : {i : int | 0 <= i && i <= count b}) (n : int) :
    {u : unit | match outlines b i n with Broken -> true | Areas (l, j) -> after_mainland b i l = j && lens_areas l n && i <= j && j <= count b} =
  count_def b; outlines_def b i n; inside_def b i;
  if 0 < n && count b <= i then begin num_def b i; far_def (); parts_def b (i + 1) (num b i) end
  else match outlines b i n with
  | Broken -> ()
  | Areas (l, j) ->
    after_mainland_def b i l; lens_areas_def l n;
    if 0 < n then begin parts_told b (i + 1) (num b i); (match parts b (i + 1) (num b i) with Broken_outline -> () | Parts (_, next) -> mainland_told b next (n - 1)) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The other way: what is written down is read back. *)
let rec (corners_back @ total) (b : bytes) (i : {i : int | 0 <= i && i <= count b}) (l : ring) (n : {n : int | lens_ring l n && after_corners b i l <> -1}) :
    {u : unit | corners b i n === l && after_corners b i l = i + 2 * n && 0 <= n && n <= count b && i + 2 * n <= count b} =
  count_def b; corners_def b i n; after_corners_def b i l; lens_ring_def l n; corner_def b i; inside_def b i; inside_def b (i + 1); match l with [] -> () | _ :: later -> corners_back b (i + 2) later (n - 1)
let (lost_corners @ total) (b : bytes) (l : ring) : {u : unit | after_corners b (-1) l = -1} = after_corners_def b (-1) l; inside_def b (-1)
let rec (rings_back @ total) (b : bytes) (i : {i : int | -1 <= i && i <= count b}) (l : part) (n : {n : int | lens_part l n && after_rings b i l <> -1}) :
    {u : unit | rings b i n === Rings (l, after_rings b i l) && 0 <= i && i <= after_rings b i l && after_rings b i l <= count b} =
  count_def b; rings_def b i n; after_rings_def b i l; lens_part_def l n; inside_def b i;
  match l with
  | [] -> ()
  | r :: later ->
    let j = after_corners b (i + 1) r in
    if j = -1 then begin after_rings_def b (-1) later; inside_def b (-1); match later with [] -> () | _ -> () end else begin corners_back b (i + 1) r (num b i); rings_back b j later (n - 1) end
let rec (parts_back @ total) (b : bytes) (i : {i : int | -1 <= i && i <= count b}) (l : region) (n : {n : int | lens_region l n && after_parts b i l <> -1}) :
    {u : unit | parts b i n === Parts (l, after_parts b i l) && 0 <= i && i <= after_parts b i l && after_parts b i l <= count b} =
  count_def b; parts_def b i n; after_parts_def b i l; lens_region_def l n; inside_def b i;
  match l with
  | [] -> ()
  | p :: later ->
    let j = after_rings b (i + 1) p in
    if j = -1 then begin after_parts_def b (-1) later; inside_def b (-1) end else begin rings_back b (i + 1) p (num b i); parts_back b j later (n - 1) end
let rec (areas_back @ total) (b : bytes) (i : {i : int | -1 <= i && i <= count b}) (l : area list) (n : {n : int | lens_areas l n && after_areas b i l <> -1}) :
    {u : unit | areas b i n === Areas (l, after_areas b i l) && 0 <= i && i <= after_areas b i l && after_areas b i l <= count b} =
  count_def b; areas_def b i n; after_areas_def b i l; lens_areas_def l n; inside_def b i; inside_def b (i + 1);
  match l with
  | [] -> ()
  | a :: later ->
    let j = after_parts b (i + 2) a.outline in
    if j = -1 then begin after_areas_def b (-1) later; inside_def b (-1) end else begin parts_back b (i + 2) a.outline (num b (i + 1)); areas_back b j later (n - 1) end
let rec (mainland_back @ total) (b : bytes) (i : {i : int | -1 <= i && i <= count b}) (l : area list) (n : {n : int | lens_areas l n && after_mainland b i l <> -1}) :
    {u : unit | outlines b i n === Areas (l, after_mainland b i l) && 0 <= i && i <= after_mainland b i l && after_mainland b i l <= count b} =
  count_def b; outlines_def b i n; after_mainland_def b i l; lens_areas_def l n; inside_def b i;
  match l with
  | [] -> ()
  | a :: later ->
    let j = after_parts b (i + 1) a.outline in
    if j = -1 then begin after_mainland_def b (-1) later; inside_def b (-1) end else begin parts_back b (i + 1) a.outline (num b i); mainland_back b j later (n - 1) end

(* What is read is what is written in the file, and it is the only thing that is. *)
let (read_told @ total) (b : bytes) : {u : unit | match input b with Unread -> true | Map m -> head b && written b m.tehsils m.country && m.j === job_of b} =
  input_def b; let j = job_of b in job_of_def b; count_def b; head_def b;
  let i = 9 + j.lands in
  if 0 <= j.lands && j.lands <= count b && count b < i then begin
    areas_def b i j.areas; num_def b (i + 1); far_def (); parts_def b (i + 2) (num b (i + 1)); outlines_def b i j.mainland; num_def b i; parts_def b (i + 1) (num b i) end
  else match input b with
  | Unread -> ()
  | Map m -> written_def b m.tehsils m.country; areas_told b (9 + j.lands) j.areas; (match areas b (9 + j.lands) j.areas with Broken -> () | Areas (_, next) -> mainland_told b next j.mainland)
let (written_told @ total) (b : {b : bytes | head b}) (tehsils : area list) (country : {l : area list | written b tehsils l}) : {u : unit | input b === Map { j = job_of b; tehsils; country }} =
  input_def b; let j = job_of b in job_of_def b; count_def b; head_def b; written_def b tehsils country; let next = after_areas b (9 + j.lands) tehsils in
  if next = -1 then begin after_mainland_def b (-1) country; inside_def b (-1) end else begin areas_back b (9 + j.lands) tehsils j.areas; mainland_back b next country j.mainland end

(* {1 One cell} *)

type readable = {b : bytes | match input b with Unread -> false | Map _ -> true}
type accepted = {b : readable | match input b with Unread -> false | Map m -> refused b m === None}
let (map_of @ total) (b : readable) : {m : map | input b === Map m} = match input b with Map m -> m | Unread -> { j = job_of b; tehsils = []; country = [] }
(* A file that can be read and whose part lies on the grid, whatever else is wrong in it. *)
let[@def] located (b : bytes) = match input b with Unread -> false | Map m -> on_grid m.j.row m.j.col m.j.down m.j.across
let (where @ total) (b : {b : readable | located b}) : {u : unit | let m = map_of b in m.j.row = num b 1 && m.j.col = num b 2 && m.j.down = num b 3 && m.j.across = num b 4 && m.j.unit_ = num b 6 && head b
      && 0 <= num b 1 && num b 1 <= 4_000 && 0 <= num b 2 && num b 2 <= 7_200 && 1 <= num b 3 && num b 3 <= 1_000 && 1 <= num b 4 && num b 4 <= 1_000} =
  let m = map_of b in located_def b; job_of_def b; read_told b; on_grid_def m.j.row m.j.col m.j.down m.j.across
let (parts @ total) (b : accepted) : {u : unit | let m = map_of b in m.j === job_of b && m.j.row = num b 1 && m.j.col = num b 2 && m.j.down = num b 3 && m.j.across = num b 4 && m.j.unit_ = num b 6 && head b && written b m.tehsils m.country
      && 0 <= num b 1 && num b 1 <= 4_000 && 0 <= num b 2 && num b 2 <= 7_200 && 1 <= num b 3 && num b 3 <= 1_000 && 1 <= num b 4 && num b 4 <= 1_000 && some_code m 0 && codes_right m.tehsils && located b} =
  let m = map_of b in job_of_def b; located_def b; read_told b; refused_def b m; on_grid_def m.j.row m.j.col m.j.down m.j.across

let (holds_told @ total) (b : {b : readable | located b}) (o : region) (r : int) (c : {c : int | on_part b r c}) : {u : unit | let m = map_of b in belongs (grid m.j) o (m.j.row + r) (m.j.col + c) = holds b o r c} =
  let m = map_of b in where b; let g = grid m.j in grid_def m.j; head_def b; on_part_def b r c; let row = m.j.row + r in let col = m.j.col + c in
  Outline_laws.counted g o row col; holds_def b o r c; x_of_def b c; y_of_def b r; centre_x_def g col; centre_y_def g row;
  let u = Bigint.of_int (num b 6) in
  let spread (u : Bigint.t) (k : Bigint.t) : {z : unit | Bigint.add (Bigint.mul (-7_200Z) u) (Bigint.mul (Bigint.add (Bigint.mul 2Z k) 1Z) u) = Bigint.mul u (Bigint.sub (Bigint.mul 2Z k) 7_199Z)} = () in
  let fall (u : Bigint.t) (k : Bigint.t) : {z : unit | Bigint.sub (Bigint.mul 2_000Z u) (Bigint.mul (Bigint.add (Bigint.mul 2Z k) 1Z) u) = Bigint.mul u (Bigint.sub 1_999Z (Bigint.mul 2Z k))} = () in
  spread u (Bigint.of_int col); fall u (Bigint.of_int row)

let rec (code_told @ total) (b : {b : readable | located b}) (l : area list) (r : int) (c : {c : int | on_part b r c}) (so_far : int) :
    {u : unit | let m = map_of b in let k = last_code (grid m.j) l (m.j.row + r) (m.j.col + c) so_far in if some_area b l r c then has_code b l r c k && k <> 0 else k = so_far && has_code b l r c 0} =
  let m = map_of b in let g = grid m.j in last_code_def g l (m.j.row + r) (m.j.col + c) so_far; some_area_def b l r c; has_code_def b l r c 0; has_code_def b l r c (last_code g l (m.j.row + r) (m.j.col + c) so_far);
  match l with
  | [] -> ()
  | a :: later -> holds_told b a.outline r c; let k = if a.code <> 0 && belongs g a.outline (m.j.row + r) (m.j.col + c) then a.code else so_far in code_told b later r c k; code_told b later r c so_far
let (own_told @ total) (b : {b : readable | located b}) (r : int) (c : {c : int | on_part b r c}) : {u : unit | let m = map_of b in has_code b m.tehsils r c (own m r c) && (own m r c <> 0) = some_area b m.tehsils r c} =
  let m = map_of b in own_def m r c; code_told b m.tehsils r c 0
let rec (india_told @ total) (b : accepted) (l : area list) (r : int) (c : {c : int | on_part b r c}) : {u : unit | let m = map_of b in in_some (grid m.j) l (m.j.row + r) (m.j.col + c) = some_outline b l r c} =
  let m = map_of b in parts b; in_some_def (grid m.j) l (m.j.row + r) (m.j.col + c); some_outline_def b l r c; match l with [] -> () | a :: later -> holds_told b a.outline r c; india_told b later r c

let (apart_is @ total) (r : {v : int | 0 <= v && v <= 1_000}) (c : {v : int | 0 <= v && v <= 1_000}) (a : {v : int | 0 <= v && v <= 1_000}) (e : {v : int | 0 <= v && v <= 1_000}) : {u : unit | distance r c a e = apart r c a e} =
  distance_def r c a e; apart_def r c a e; square_def (r - a); square_def (c - e);
  let turn (x : Bigint.t) (y : {y : Bigint.t | y = Bigint.sub 0Z x}) : {u : unit | Bigint.mul x x = Bigint.mul y y} = () in turn (Bigint.of_int (r - a)) (Bigint.of_int (a - r)); turn (Bigint.of_int (c - e)) (Bigint.of_int (e - c))

(* {1 The nearest cell} *)

type place = { row_ : int; col_ : int }
let rec (some_column @ total) (b : accepted) (a : {a : int | 0 <= a && a < num b 3}) (e : {e : int | 0 <= e && some_along (map_of b) a e}) : {q : int | on_part b a q && own (map_of b) a q <> 0} =
  let m = map_of b in parts b; some_along_def m a e; on_part_def b a e; if e < m.j.across then (if own m a e <> 0 then e else some_column b a (e + 1)) else e
[@@decreases let e : int = e in let n : int = num b 4 in if e < n then n - e else 0]
let rec (some_place @ total) (b : accepted) (a : {a : int | 0 <= a && some_code (map_of b) a}) : {t : place | on_part b t.row_ t.col_ && own (map_of b) t.row_ t.col_ <> 0} =
  let m = map_of b in parts b; some_code_def m a; if a < m.j.down then (if some_along m a 0 then { row_ = a; col_ = some_column b a 0 } else some_place b (a + 1)) else { row_ = a; col_ = 0 }
[@@decreases let a : int = a in let n : int = num b 3 in if a < n then n - a else 0]

(* One place for each cell, whatever other cell it is compared with. *)
let[@def] chosen (b : bytes) (r : int) (c : int) : place =
  match input b with Unread -> { row_ = 0; col_ = 0 } | Map m -> match nearest m r c 0 Nowhere with Nowhere -> { row_ = 0; col_ = 0 } | At n -> { row_ = n.nr; col_ = n.nc }
(* A cell with a code, and no other such cell of the part comes before it. *)
let (near_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c}) (p : int) (q : int) :
    {t : place | let m = map_of b in (match nearest m r c 0 Nowhere with At n -> n.nr = t.row_ && n.nc = t.col_ | Nowhere -> false) && on_part b t.row_ t.col_ && some_area b m.tehsils t.row_ t.col_
      && t === chosen b r c && (not (on_part b p q) || not (some_area b m.tehsils p q) || comes_first r c t.row_ t.col_ p q)} =
  let m = map_of b in parts b; chosen_def b r c; on_part_def b r c; on_part_def b p q; let k = nearest m r c 0 Nowhere in
  let look (p : int) (q : {q : int | on_part b p q && own m p q <> 0}) : {u : unit | match k with Nowhere -> false | At n -> on_part b n.nr n.nc && own m n.nr n.nc <> 0 && comes_first r c n.nr n.nc p q} =
    on_part_def b p q; Region_near.found_def m r c 0 0 Nowhere; Region_near.least_def m r c 0 0 p q Nowhere; Region_near.nearest_right m r c 0 p q Nowhere;
    Region_near.found_def m r c m.j.down 0 k; Region_near.least_def m r c m.j.down 0 p q k;
    match k with Nowhere -> () | At n -> Region_near.in_part_def m n.nr n.nc; on_part_def b n.nr n.nc; Region_near.before_def r c n.nr n.nc p q; comes_first_def r c n.nr n.nc p q; apart_is r c n.nr n.nc; apart_is r c p q in
  let first = some_place b 0 in on_part_def b first.row_ first.col_; look first.row_ first.col_;
  if on_part b p q then begin own_told b p q; if own m p q <> 0 then look p q else () end else ();
  match k with Nowhere -> first | At n -> own_told b n.nr n.nc; { row_ = n.nr; col_ = n.nc }

(* {1 The lines} *)

(* The line of cell (r, c): 0 when it is no land. Else the code of its own areas, and without one that of the nearest cell that has one, which is [t]. Then 1
   for India: land in an outline of the mainland, whatever the region. *)
type told = { region_ : int; india : int; t : place }
let[@def] is_line (b : bytes) (tehsils : area list) (country : area list) (r : int) (c : int) (k : int) (i : int) (t : place) =
  let land_ = num b (9 + (num b 4 * r + c)) in
  (if land_ <> 1 then k = 0 else if some_area b tehsils r c then has_code b tehsils r c k else on_part b t.row_ t.col_ && some_area b tehsils t.row_ t.col_ && has_code b tehsils t.row_ t.col_ k)
  && ((i = 1 && land_ = 1 && some_outline b country r c) || (i = 0 && not (land_ = 1 && some_outline b country r c)))
let (line_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c}) (p : int) (q : int) :
    {t : told | let m = map_of b in cell_line b m r c === Numbers [Bigint.of_int t.region_; Bigint.of_int t.india] && is_line b m.tehsils m.country r c t.region_ t.india t.t
      && t.t === chosen b r c && (not (on_part b p q) || not (some_area b m.tehsils p q) || comes_first r c t.t.row_ t.t.col_ p q)} =
  let m = map_of b in parts b; cell_line_def b m r c; land_at_def b m r c; in_india_def b m r c; region_def m r c; india_told b m.country r c; own_told b r c; on_part_def b r c;
  let t = near_told b r c p q in own_told b t.row_ t.col_; Place.exact r (num b 4); Product.fits_def (num b 4) r;
  let turn (a : Bigint.t) (b : Bigint.t) : {u : unit | Bigint.mul a b = Bigint.mul b a} = () in turn (Bigint.of_int r) (Bigint.of_int (num b 4)); Place.exact (num b 4) r;
  let land_ = land_at b m r c in let k = if land_ = 1 then region m r c else 0 in let i = if in_india b m r c then 1 else 0 in is_line_def b m.tehsils m.country r c k i t; { region_ = k; india = i; t }

let rec (in_row @ total) (b : bytes) (m : {m : map | 1 <= m.j.across && m.j.across <= 1_000}) (r : int) (c : {c : int | 0 <= c && c <= m.j.across}) (rest : line list) (i : {i : int | 0 <= i && i <= 2_000_000}) :
    {u : unit | let l = row_lines b m r c rest in nth l i === (if i < m.j.across - c then cell_line b m r (c + i) else nth rest (i - (m.j.across - c))) && long l = Bigint.add (Bigint.of_int (m.j.across - c)) (long rest)} =
  row_lines_def b m r c rest; let l = row_lines b m r c rest in
  if c < m.j.across then begin nth_def l i; long_def l; in_row b m r (c + 1) rest (if i = 0 then 0 else i - 1) end else ()
[@@decreases let c : int = c in let w : int = m.j.across in if c < w then w - c else 0]
let rec (in_part @ total) (b : bytes) (m : {m : map | 1 <= m.j.across && m.j.across <= 1_000 && 1 <= m.j.down && m.j.down <= 1_000}) (a : {a : int | 0 <= a && a <= m.j.down}) (r : {r : int | a <= r && (r < m.j.down || a = m.j.down)}) (c : {c : int | 0 <= c && c < m.j.across}) :
    {u : unit | let j = m.j in let l = all_lines b m a in (a = j.down || nth l (r * j.across + c - a * j.across) === cell_line b m r c) && long l = Bigint.sub (Bigint.of_int (j.down * j.across)) (Bigint.of_int (a * j.across))} =
  let j = m.j in all_lines_def b m a; let l = all_lines b m a in long_def l; next_row j.down j.across;
  if a < j.down then begin
    next_row a j.across; next_row r j.across; let rest = all_lines b m (a + 1) in Place.exact r j.across; Place.exact (a + 1) j.across; Place.exact a j.across; Place.exact j.down j.across;
    if a < r then grow (Bigint.of_int (a + 1)) (Bigint.of_int r) (Bigint.of_int j.across) else ();
    grow (Bigint.of_int a) (Bigint.of_int r) (Bigint.of_int j.across);
    in_part b m (a + 1) (if a < r then r else if a + 1 < j.down then a + 1 else j.down) c; in_row b m a 0 rest (r * j.across + c - a * j.across) end else ()
[@@decreases let a : int = a in let h : int = m.j.down in if a < h then h - a else 0]

(* A line for each cell and no other, row by row. *)
let (long_told @ total) (b : accepted) : {u : unit | long (answer b) = Bigint.of_int (num b 3 * num b 4)} =
  let m = map_of b in parts b; answer_def b; in_part b m 0 0 0; Place.exact 0 m.j.across

(* The line of cell (r, c) stands at place W r + c, from 0 on. (p, q) is any other cell: [chosen], the one that gives the region, comes before it. *)
let (cell_told @ total) (b : accepted) (r : int) (c : {c : int | on_part b r c}) (p : int) (q : int) :
    {t : told | let m = map_of b in nth (answer b) (r * num b 4 + c) === Numbers [Bigint.of_int t.region_; Bigint.of_int t.india] && is_line b m.tehsils m.country r c t.region_ t.india t.t
      && t.t === chosen b r c && (not (on_part b p q) || not (some_area b m.tehsils p q) || comes_first r c t.t.row_ t.t.col_ p q)} =
  let m = map_of b in parts b; answer_def b; on_part_def b r c; Place.inside r c (num b 3) (num b 4); in_part b m 0 r c; Place.exact 0 m.j.across; line_told b r c p q
