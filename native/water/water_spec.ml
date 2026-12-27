(* Water areas by season, and their report figures. The rule of
   [experiments/pipelines/A/rule.md], step by step.

   Bodies, watersheds and entries are numbered as in the rule: bodies from 1, watersheds from
   1 with 0 for any other place. Years, pixels and the entries of a list start at 0. Areas,
   shares and sums are [Bigint], whole numbers without a bound, so nothing overflows. *)
open Values

type number = Bigint.t

(* {1 Input}  Section 2 *)

(* One array for each year, with one number for each pixel, body or watershed. *)
type table = int iarray iarray

type pixels = {
  ground : int iarray;  (* area in cm2 *)
  body : int iarray;
  holder : int iarray;  (* the watershed that holds the pixel, or 0 *)
  classes : table;
}

(* A published layer, section 4: areas in cm2, shares in ten-thousandths of a percent. *)
type layer = {
  given : int iarray;  (* the extent *)
  whole : int iarray;  (* the total area *)
  area : table;
  k : table;
  kr : table;
  krz : table;
}

type source = Pixels of pixels | Layer of layer

(* Cropped land of each year and watershed. *)
type cropped = { only_kharif : table; only_other : table; double : table; triple : table }

type input = {
  years : int;
  watersheds : int;
  lists : int iarray iarray;  (* the watersheds that each body touches *)
  source : source;
  cropped : cropped;
  gaps : int;
  split : int;
  base : int;
  bare : int;
}

let[@def] cell (t : int iarray iarray) (y : int) (i : int) =
  if 0 <= y && y < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = y in
    let line : int iarray = Iarray.Refined.get t j in
    item line i
  else 0

let[@def] big (t : int iarray iarray) (y : int) (i : int) = Bigint.of_int (cell t y i)

(* -1 stands for a missing value. *)
let[@def transparent] gone (v : number) = Bigint.equal v (-1Z)

let[@def transparent] more (a : number) (b : number) = Bigint.( > ) a b

(* {1 Rounding}  Section 1: the largest whole number that is at most a/b + 1/2 *)

let[@def] rounded (a : number) (b : number) : number =
  Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)

(* [part] in [whole], where [whole] is 1,000,000. Missing without a part or a whole. *)
let[@def] share (part : number) (whole : number) : number =
  if more part (-1Z) && more whole 0Z then rounded (Bigint.mul 1_000_000Z part) whole else (-1Z)

(* {1 Step 1} *)

type season = Kharif | Rabi | Zaid

let[@def] wet (s : season) (c : int) =
  match s with
  | Kharif -> c = 2 || c = 3 || c = 4
  | Rabi -> c = 3 || c = 4
  | Zaid -> c = 4

let[@def] has_data (c : int) = 1 <= c && c <= 13

(* {1 Steps 2 and 3} *)

(* A total of a body or of a watershed: the area of one season in one year, or the extent. *)
type total = Area of season * int | Extent

let[@def] rec ever_wet (x : pixels) (p : int) (y : int) =
  if 0 < y then wet Kharif (cell x.classes (y - 1) p) || ever_wet x p (y - 1) else false
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] rec ever_seen (x : pixels) (p : int) (y : int) =
  if 0 < y then has_data (cell x.classes (y - 1) p) || ever_seen x p (y - 1) else false
[@@decreases let y : int = y in if 0 < y then y else 0]

(* The pixel is part of the total. *)
let[@def] counts (n : int) (x : pixels) (t : total) (p : int) =
  match t with
  | Area (s, y) -> wet s (cell x.classes y p)
  | Extent -> ever_wet x p n

(* All pixels of a body, or those that one watershed holds. *)
type place = Everywhere | Held of int

let[@def] lies (x : pixels) (h : place) (p : int) =
  match h with
  | Everywhere -> true
  | Held w -> item x.holder p = w

(* The area of the pixels of body [b] in place [h] that are part of the total, among the
   first [k] pixels. *)
let[@def] rec sum (n : int) (x : pixels) (b : int) (h : place) (t : total) (k : int) : number =
  if 0 < k then
    Bigint.add (sum n x b h t (k - 1))
      (if item x.body (k - 1) = b && lies x h (k - 1) && counts n x t (k - 1)
       then Bigint.of_int (item x.ground (k - 1)) else 0Z)
  else 0Z
[@@decreases let k : int = k in if 0 < k then k else 0]

(* What can be asked of a pixel. *)
type question = Exists | Seen of int | Unseen of int | Ever_seen | Lies of int

let[@def] holds (n : int) (x : pixels) (q : question) (p : int) =
  match q with
  | Exists -> true
  | Seen y -> has_data (cell x.classes y p)
  | Unseen y -> not (has_data (cell x.classes y p))
  | Ever_seen -> ever_seen x p n
  | Lies w -> item x.holder p = w

(* The answer is yes for one of the first [k] pixels, and that pixel is in body [b]. *)
let[@def] rec some (n : int) (x : pixels) (b : int) (q : question) (k : int) =
  if 0 < k then (item x.body (k - 1) = b && holds n x q (k - 1)) || some n x b q (k - 1) else false
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] size (x : pixels) = Iarray.length x.body

let[@def] missing (i : input) (x : pixels) (b : int) (t : total) =
  match t with
  | Area (_, y) -> if i.gaps = 0 then not (some i.years x b (Seen y) (size x)) else some i.years x b (Unseen y) (size x)
  | Extent -> not (some i.years x b Ever_seen (size x))

let[@def] pixel_total (i : input) (x : pixels) (b : int) (t : total) : number =
  if missing i x b t then (-1Z) else sum i.years x b Everywhere t (size x)

(* {1 Section 4} *)

(* The extent from the newest of the first [y] years that has an area and a share. *)
let[@def] rec recovered (l : layer) (b : int) (y : int) : number =
  if 0 < y then
    if 0 < cell l.area (y - 1) (b - 1) && 0 < cell l.k (y - 1) (b - 1)
    then share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1))
    else recovered l b (y - 1)
  else if 0 < item l.whole (b - 1) then Bigint.of_int (item l.whole (b - 1)) else (-1Z)
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] layer_extent (n : int) (l : layer) (b : int) : number =
  if 0 < item l.given (b - 1) then Bigint.of_int (item l.given (b - 1)) else recovered l b n

let[@def] three_shares (l : layer) (b : int) (y : int) =
  cell l.k y (b - 1) <> -1 && cell l.kr y (b - 1) <> -1 && cell l.krz y (b - 1) <> -1

let[@def] layer_total (n : int) (l : layer) (b : int) (t : total) : number =
  match t with
  | Extent -> layer_extent n l b
  | Area (s, y) ->
    if three_shares l b y && not (gone (layer_extent n l b)) then
      rounded (Bigint.mul (layer_extent n l b)
        (match s with Kharif -> big l.k y (b - 1) | Rabi -> big l.kr y (b - 1) | Zaid -> big l.krz y (b - 1)))
        1_000_000Z
    else (-1Z)

(* {1 The totals of a body or of a watershed in one table} *)

type seasons = { kharif : number; rabi : number; zaid : number }

(* The oldest year first. *)
type areas = { each : seasons list; extent : number }

let[@def] of_season (a : seasons) (s : season) : number =
  match s with Kharif -> a.kharif | Rabi -> a.rabi | Zaid -> a.zaid

let[@def] rec in_year (l : seasons list) (s : season) (y : int) : number =
  match l with
  | [] -> (-1Z)
  | a :: later -> if y = 0 then of_season a s else in_year later s (y - 1)

let[@def] look (a : areas) (t : total) : number =
  match t with Area (s, y) -> in_year a.each s y | Extent -> a.extent

let[@def] body_total (i : input) (b : int) (t : total) : number =
  match i.source with
  | Pixels x -> pixel_total i x b t
  | Layer l -> layer_total i.years l b t

let[@def] rec body_years (i : input) (b : int) (y : int) : seasons list =
  if y < i.years then
    { kharif = body_total i b (Area (Kharif, y)); rabi = body_total i b (Area (Rabi, y));
      zaid = body_total i b (Area (Zaid, y)) } :: body_years i b (y + 1)
  else []
[@@decreases let y : int = y in let n : int = i.years in if y < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int y) else 0Z]

let[@def] body_areas (i : input) (b : int) : areas =
  { each = body_years i b 0; extent = body_total i b Extent }

(* Bodies [b] and later. *)
let[@def] rec all_bodies (i : input) (b : int) : areas list =
  if b <= Iarray.length i.lists then body_areas i b :: all_bodies i (b + 1) else []
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then Bigint.sub (Bigint.of_int (n + 1)) (Bigint.of_int b) else 0Z]

(* {1 Steps 4 and 5} *)

let[@def] rec extent_shares (extent : number) (l : seasons list) : seasons list =
  match l with
  | [] -> []
  | a :: later ->
    { kharif = share a.kharif extent; rabi = share a.rabi extent; zaid = share a.zaid extent }
    :: extent_shares extent later

let[@def] size_class (extent : number) =
  if more 0Z extent then -1
  else if more 5_000_000Z extent then 0
  else if more 10_000_000Z extent then 1
  else if more 50_000_000Z extent then 2
  else 3

(* {1 Step 6} *)

let[@def] list_of (i : input) (b : int) : int iarray option =
  if 1 <= b && b <= Iarray.length i.lists then
    let j : {k : int | 0 <= k && k < Iarray.length i.lists} = b - 1 in
    let l : int iarray = Iarray.Refined.get i.lists j in
    Some l
  else None

(* Watershed [w] is one of the first [m] entries. *)
let[@def] rec listed (l : int iarray) (w : int) (m : int) =
  if 0 < m then item l (m - 1) = w || listed l w (m - 1) else false
[@@decreases let m : int = m in if 0 < m then m else 0]

(* Entry [e] of [m] gets the largest whole number that is at most (t + m - 1 - e) / m. *)
let[@def] equal_part (t : number) (m : int) (e : int) : number =
  Bigint.div (Bigint.sub (Bigint.add t (Bigint.of_int m)) (Bigint.of_int (1 + e))) (Bigint.of_int m)

(* What the first [e] entries give to watershed [w]. *)
let[@def] rec equal_parts (l : int iarray) (t : number) (w : int) (e : int) : number =
  if 0 < e then
    Bigint.add (equal_parts l t w (e - 1)) (if item l (e - 1) = w then equal_part t (Iarray.length l) (e - 1) else 0Z)
  else 0Z
[@@decreases let e : int = e in if 0 < e then e else 0]

(* Body [b] has a part in [w]: [w] is in its list, or holds one of its pixels when each
   watershed gets the pixels that it holds. A pixel outside the list lies in 0. *)
let[@def] has_part (i : input) (b : int) (w : int) =
  (match list_of i b with None -> false | Some l -> listed l w (Iarray.length l))
  || (match i.source with Pixels x -> i.split = 1 && some i.years x b (Lies w) (size x) | Layer _ -> false)

(* The part of [w] in the total [t] of body [b], which is [v] and not missing. *)
let[@def] part (i : input) (b : int) (w : int) (t : total) (v : number) : number =
  match i.source with
  | Pixels x when i.split = 1 -> sum i.years x b (Held w) t (size x)
  | _ -> (match list_of i b with None -> 0Z | Some l -> equal_parts l v w (Iarray.length l))

(* {1 Step 7}  [l] holds the areas of the bodies [b] and later. *)

let[@def] rec any_part (i : input) (w : int) (l : areas list) (b : int) =
  match l with
  | [] -> false
  | _ :: later -> has_part i b w || any_part i w later (b + 1)

let[@def] rec any_missing (i : input) (w : int) (t : total) (l : areas list) (b : int) =
  match l with
  | [] -> false
  | a :: later -> (gone (look a t) && has_part i b w) || any_missing i w t later (b + 1)

let[@def] rec add_parts (i : input) (w : int) (t : total) (l : areas list) (b : int) : number =
  match l with
  | [] -> 0Z
  | a :: later -> Bigint.add (if has_part i b w then part i b w t (look a t) else 0Z) (add_parts i w t later (b + 1))

(* The left-over is that of [w] = 0. *)
let[@def] shed_total (i : input) (bodies : areas list) (w : int) (t : total) : number =
  if any_missing i w t bodies 1 then (-1Z)
  else if w = 0 || i.bare = 1 || any_part i w bodies 1 then add_parts i w t bodies 1
  else (-1Z)

let[@def] rec shed_years (i : input) (bodies : areas list) (w : int) (y : int) : seasons list =
  if y < i.years then
    { kharif = shed_total i bodies w (Area (Kharif, y)); rabi = shed_total i bodies w (Area (Rabi, y));
      zaid = shed_total i bodies w (Area (Zaid, y)) } :: shed_years i bodies w (y + 1)
  else []
[@@decreases let y : int = y in let n : int = i.years in if y < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int y) else 0Z]

let[@def] shed_areas (i : input) (bodies : areas list) (w : int) : areas =
  { each = shed_years i bodies w 0; extent = shed_total i bodies w Extent }

(* {1 Step 8}  [a] holds the areas of watershed [w]. *)

(* 8b: the cropped land of a season, missing if one of its areas is. *)
let[@def] crops (c : cropped) (w : int) (s : season) (y : int) : number =
  let two = cell c.double y (w - 1) in
  let three = cell c.triple y (w - 1) in
  let one = match s with
    | Kharif -> cell c.only_kharif y (w - 1)
    | Rabi -> cell c.only_other y (w - 1)
    | Zaid -> 0 in
  let two = match s with Zaid -> 0 | _ -> two in
  if one = -1 || two = -1 || three = -1 then (-1Z)
  else Bigint.add (Bigint.of_int one) (Bigint.add (Bigint.of_int two) (Bigint.of_int three))

(* The figures that are means over the years: 8a, 8b and 8c. *)
type figure = Water of season | Per_crops of season | Mean_area of season

(* The value of one year, or -1 when the year does not count. *)
let[@def] value (i : input) (w : int) (a : areas) (f : figure) (y : int) : number =
  match f with
  | Water s -> share (look a (Area (s, y))) (if i.base = 0 then look a (Area (Kharif, y)) else a.extent)
  | Per_crops s -> share (look a (Area (s, y))) (crops i.cropped w s y)
  | Mean_area s -> look a (Area (s, y))

(* The number and the sum of the values among the first [y] years. *)
let[@def] rec number_of (i : input) (w : int) (a : areas) (f : figure) (y : int) : number =
  if 0 < y then
    Bigint.add (number_of i w a f (y - 1)) (if gone (value i w a f (y - 1)) then 0Z else 1Z)
  else 0Z
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] rec sum_of (i : input) (w : int) (a : areas) (f : figure) (y : int) : number =
  if 0 < y then
    Bigint.add (sum_of i w a f (y - 1)) (if gone (value i w a f (y - 1)) then 0Z else value i w a f (y - 1))
  else 0Z
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] mean (i : input) (w : int) (a : areas) (f : figure) : number =
  if more (number_of i w a f i.years) 0Z then rounded (sum_of i w a f i.years) (number_of i w a f i.years)
  else (-1Z)

(* 8d *)
let[@def] ratio (i : input) (w : int) (a : areas) : number =
  if more (sum_of i w a (Mean_area Kharif) i.years) 0Z then
    rounded (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)
  else (-1Z)

(* {1 Section 6} *)

type body_result = { areas : areas; shares : seasons list; class_ : int }

type shed_result = {
  water : areas;
  of_water : seasons;  (* 8a *)
  of_crops : seasons;  (* 8b *)
  mean_kharif : number;  (* 8c *)
  mean_rabi : number;
  rabi_ratio : number;  (* 8d *)
}

type results = { bodies : body_result list; sheds : shed_result list; left_over : areas }

let[@def] rec body_results (l : areas list) : body_result list =
  match l with
  | [] -> []
  | a :: later ->
    { areas = a; shares = extent_shares a.extent a.each; class_ = size_class a.extent } :: body_results later

let[@def] shed_result (i : input) (w : int) (a : areas) : shed_result =
  { water = a;
    of_water = { kharif = mean i w a (Water Kharif); rabi = mean i w a (Water Rabi); zaid = mean i w a (Water Zaid) };
    of_crops = { kharif = mean i w a (Per_crops Kharif); rabi = mean i w a (Per_crops Rabi);
                 zaid = mean i w a (Per_crops Zaid) };
    mean_kharif = mean i w a (Mean_area Kharif); mean_rabi = mean i w a (Mean_area Rabi);
    rabi_ratio = ratio i w a }

(* The watersheds after [w]. *)
let[@def] rec shed_results (i : input) (bodies : areas list) (w : int) : shed_result list =
  if w < i.watersheds then
    shed_result i (w + 1) (shed_areas i bodies (w + 1)) :: shed_results i bodies (w + 1)
  else []
[@@decreases let w : int = w in let n : int = i.watersheds in if w < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int w) else 0Z]

let[@def] results (i : input) : results =
  { bodies = body_results (all_bodies i 1); sheds = shed_results i (all_bodies i 1) 0;
    left_over = shed_areas i (all_bodies i 1) 0 }
