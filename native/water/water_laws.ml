(* Laws of the definitions: rounding, the order of the seasons, and how a body is shared out. *)
open Values
open Water_spec
open Water_valid

type count = {k : int | 0 <= k}

(* {1 Rounding} *)

(* A quotient is the only number that fits. *)
let (quotient @ total) (n : number) (d : {d : number | more d 0Z})
    (q : {q : number | not (more (Bigint.mul q d) n) && more (Bigint.add (Bigint.mul q d) d) n}) :
    {u : unit | Bigint.div n d === q} =
  let p = Bigint.div n d in
  if more p q then () else if more q p then () else ()

(* [rounded] is the nearest whole number, a half up: a/b - 1/2 < q <= a/b + 1/2. *)
let (nearest @ total) (a : number) (b : {b : number | more b 0Z}) :
    {u : unit | not (more (Bigint.mul 2Z (Bigint.mul (rounded a b) b)) (Bigint.add (Bigint.mul 2Z a) b))
      && more (Bigint.add (Bigint.mul 2Z (Bigint.mul (rounded a b) b)) (Bigint.mul 2Z b)) (Bigint.add (Bigint.mul 2Z a) b)} =
  rounded_def a b

(* It is the rounding of the library, where that one applies. *)
let (as_library @ total) (n : int) (d : Rounding.positive) (q : {q : int | Rounding.rounds Rounding.Nearest n d q}) :
    {u : unit | rounded (Bigint.of_int n) (Bigint.of_int d) === Bigint.of_int q} =
  Rounding.rounds_def Rounding.Nearest n d q; Rounding.Exact.nearest_def n d q;
  rounded_def (Bigint.of_int n) (Bigint.of_int d);
  quotient (Bigint.add (Bigint.mul 2Z (Bigint.of_int n)) (Bigint.of_int d)) (Bigint.mul 2Z (Bigint.of_int d)) (Bigint.of_int q)

(* The share of a part within the whole is from 0 to 100%. *)
let (share_range @ total) (a : {a : number | more a (-1Z)}) (b : {b : number | more b 0Z && not (more a b)}) :
    {u : unit | more (share a b) (-1Z) && not (more (share a b) 1_000_000Z)} =
  share_def a b; rounded_def (Bigint.mul 1_000_000Z a) b;
  nearest (Bigint.mul 1_000_000Z a) b;
  if more (share a b) 1_000_000Z then () else if more 0Z (share a b) then () else ()

(* And the whole has all of it. *)
let (share_all @ total) (b : {b : number | more b 0Z}) : {u : unit | share b b === 1_000_000Z} =
  share_def b b; rounded_def (Bigint.mul 1_000_000Z b) b;
  quotient (Bigint.add (Bigint.mul 2Z (Bigint.mul 1_000_000Z b)) b) (Bigint.mul 2Z b) 1_000_000Z

(* {1 Seasons}  Water in zaid is water in rabi, that is water in kharif, and that is in the extent. *)

let rec (in_extent @ total) (x : pixels) (p : int) (y : int) (n : {n : int | 0 <= y && y < n}) :
    {u : unit | not (wet Kharif (cell x.classes y p)) || ever_wet x p n} =
  ever_wet_def x p n;
  if y = n - 1 then () else in_extent x p y (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (seasons_nest @ total) (n : int) (x : pixels) (b : int) (h : place) (y : {y : int | 0 <= y && y < n})
    (k : {k : count | within x.ground 10_000 2_000_000_000 k}) :
    {u : unit | not (more 0Z (sum n x b h (Area (Zaid, y)) k))
      && not (more (sum n x b h (Area (Zaid, y)) k) (sum n x b h (Area (Rabi, y)) k))
      && not (more (sum n x b h (Area (Rabi, y)) k) (sum n x b h (Area (Kharif, y)) k))
      && not (more (sum n x b h (Area (Kharif, y)) k) (sum n x b h Extent k))} =
  within_def x.ground 10_000 2_000_000_000 k;
  sum_def n x b h (Area (Zaid, y)) k; sum_def n x b h (Area (Rabi, y)) k;
  sum_def n x b h (Area (Kharif, y)) k; sum_def n x b h Extent k;
  if k = 0 then () else begin
    seasons_nest n x b h y (k - 1); in_extent x (k - 1) y n;
    let c = cell x.classes y (k - 1) in
    wet_def Zaid c; wet_def Rabi c; wet_def Kharif c;
    counts_def n x (Area (Zaid, y)) (k - 1); counts_def n x (Area (Rabi, y)) (k - 1);
    counts_def n x (Area (Kharif, y)) (k - 1); counts_def n x Extent (k - 1)
  end
[@@decreases let k : int = k in k]

(* {1 Parts}  What the watersheds 0 to [w] get of body [b] in the total [t], which is [v]. *)

let[@def] portion (i : input) (b : int) (t : total) (v : number) (w : int) : number =
  if has_part i b w then part i b w t v else 0Z

let[@def] rec portions (i : input) (b : int) (t : total) (v : number) (w : int) : number =
  if 0 <= w then Bigint.add (portions i b t v (w - 1)) (portion i b t v w) else 0Z
[@@decreases let w : int = w in if 0 <= w then Bigint.add (Bigint.of_int w) 1Z else 0Z]

(* {2 By pixels} *)

let[@def] rec held (n : int) (x : pixels) (b : int) (t : total) (k : int) (w : int) : number =
  if 0 <= w then Bigint.add (held n x b t k (w - 1)) (sum n x b (Held w) t k) else 0Z
[@@decreases let w : int = w in if 0 <= w then Bigint.add (Bigint.of_int w) 1Z else 0Z]

(* One more pixel adds its area once, for the watershed that holds it. *)
let rec (held_step @ total) (n : int) (x : pixels) (b : int) (t : total) (k : {k : int | 0 < k})
    (w : {w : int | -1 <= w}) :
    {u : unit | held n x b t k w === Bigint.add (held n x b t (k - 1) w)
      (if item x.body (k - 1) = b && counts n x t (k - 1) && 0 <= item x.holder (k - 1) && item x.holder (k - 1) <= w
       then Bigint.of_int (item x.ground (k - 1)) else 0Z)} =
  held_def n x b t k w; held_def n x b t (k - 1) w;
  if w = -1 then () else begin
    held_step n x b t k (w - 1); sum_def n x b (Held w) t k; lies_def x (Held w) (k - 1)
  end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

let rec (held_none @ total) (n : int) (x : pixels) (b : int) (t : total) (w : {w : int | -1 <= w}) :
    {u : unit | held n x b t 0 w === 0Z} =
  held_def n x b t 0 w;
  if w = -1 then () else begin held_none n x b t (w - 1); sum_def n x b (Held w) t 0 end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

(* The watersheds 0 to [w] hold all of the body. *)
let rec (held_all @ total) (n : int) (x : pixels) (b : int) (t : total) (w : {w : int | -1 <= w})
    (k : {k : count | within x.holder 0 w k}) :
    {u : unit | held n x b t k w === sum n x b Everywhere t k} =
  within_def x.holder 0 w k; sum_def n x b Everywhere t k;
  if k = 0 then held_none n x b t w else begin
    held_all n x b t w (k - 1); held_step n x b t k w; lies_def x Everywhere (k - 1)
  end
[@@decreases let k : int = k in k]

(* A watershed that holds no pixel of the body gets nothing. *)
let rec (none_held @ total) (n : int) (x : pixels) (b : int) (w : int) (t : total)
    (k : {k : count | not (some n x b (Lies w) k)}) : {u : unit | sum n x b (Held w) t k === 0Z} =
  sum_def n x b (Held w) t k; some_def n x b (Lies w) k;
  if k = 0 then () else begin
    holds_def n x (Lies w) (k - 1); lies_def x (Held w) (k - 1); none_held n x b w t (k - 1)
  end
[@@decreases let k : int = k in k]

let rec (portions_held @ total) (i : {i : input | i.split = 1}) (x : {x : pixels | i.source === Pixels x})
    (b : int) (t : total) (v : number) (w : {w : int | -1 <= w}) :
    {u : unit | portions i b t v w === held i.years x b t (size x) w} =
  portions_def i b t v w; held_def i.years x b t (size x) w;
  if w = -1 then () else begin
    portions_held i x b t v (w - 1); portion_def i b t v w; has_part_def i b w; part_def i b w t v;
    size_def x;
    if some i.years x b (Lies w) (size x) then () else none_held i.years x b w t (size x)
  end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

(* {2 In equal parts} *)

(* The first [e] of [m] parts together. *)
let[@def] rec given (t : number) (m : int) (e : int) : number =
  if 0 < e then Bigint.add (given t m (e - 1)) (equal_part t m (e - 1)) else 0Z
[@@decreases let e : int = e in if 0 < e then e else 0]

(* Each entry gets the quotient, and the first entries one more. *)
let (one_part @ total) (t : number) (m : {m : int | 1 <= m && m <= 100}) (e : {e : int | 0 <= e && e < m}) :
    {u : unit | equal_part t m e === Bigint.add (Bigint.div t (Bigint.of_int m))
      (if more (Bigint.modulo t (Bigint.of_int m)) (Bigint.of_int e) then 1Z else 0Z)} =
  equal_part_def t m e;
  let d = Bigint.of_int m in
  let q = Bigint.div t d in
  let r = Bigint.modulo t d in
  let q = if more r (Bigint.of_int e) then Bigint.add q 1Z else q in
  quotient (Bigint.sub (Bigint.add t d) (Bigint.of_int (1 + e))) d q

let rec (given_so_far @ total) (t : number) (m : {m : int | 1 <= m && m <= 100}) (e : {e : int | 0 <= e && e <= m}) :
    {u : unit | given t m e === Bigint.add (Bigint.mul (Bigint.div t (Bigint.of_int m)) (Bigint.of_int e))
      (if more (Bigint.modulo t (Bigint.of_int m)) (Bigint.of_int e) then Bigint.of_int e
       else Bigint.modulo t (Bigint.of_int m))} =
  given_def t m e;
  if e = 0 then () else begin given_so_far t m (e - 1); one_part t m (e - 1) end
[@@decreases let e : int = e in e]

(* The parts of a total add up to it. *)
let (given_all @ total) (t : number) (m : {m : int | 1 <= m && m <= 100}) : {u : unit | given t m m === t} =
  given_so_far t m m

let[@def] rec by_shed (l : int iarray) (v : number) (e : int) (w : int) : number =
  if 0 <= w then Bigint.add (by_shed l v e (w - 1)) (equal_parts l v w e) else 0Z
[@@decreases let w : int = w in if 0 <= w then Bigint.add (Bigint.of_int w) 1Z else 0Z]

let rec (by_shed_step @ total) (l : int iarray) (v : number) (e : {e : int | 0 < e}) (w : {w : int | -1 <= w}) :
    {u : unit | by_shed l v e w === Bigint.add (by_shed l v (e - 1) w)
      (if 0 <= item l (e - 1) && item l (e - 1) <= w then equal_part v (Iarray.length l) (e - 1) else 0Z)} =
  by_shed_def l v e w; by_shed_def l v (e - 1) w;
  if w = -1 then () else begin by_shed_step l v e (w - 1); equal_parts_def l v w e end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

let rec (by_shed_none @ total) (l : int iarray) (v : number) (w : {w : int | -1 <= w}) :
    {u : unit | by_shed l v 0 w === 0Z} =
  by_shed_def l v 0 w;
  if w = -1 then () else begin by_shed_none l v (w - 1); equal_parts_def l v w 0 end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

let rec (by_shed_all @ total) (l : int iarray) (v : number) (w : {w : int | -1 <= w})
    (e : {e : count | within l 0 w e}) : {u : unit | by_shed l v e w === given v (Iarray.length l) e} =
  within_def l 0 w e; given_def v (Iarray.length l) e;
  if e = 0 then by_shed_none l v w else begin by_shed_all l v w (e - 1); by_shed_step l v e w end
[@@decreases let e : int = e in e]

let rec (not_listed @ total) (l : int iarray) (v : number) (w : int) (e : {e : count | not (listed l w e)}) :
    {u : unit | equal_parts l v w e === 0Z} =
  listed_def l w e; equal_parts_def l v w e;
  if e = 0 then () else not_listed l v w (e - 1)
[@@decreases let e : int = e in e]

let rec (portions_equal @ total) (i : {i : input | i.split = 0}) (b : int) (l : {l : int iarray | list_of i b === Some l})
    (t : total) (v : number) (w : {w : int | -1 <= w}) :
    {u : unit | portions i b t v w === by_shed l v (Iarray.length l) w} =
  portions_def i b t v w; by_shed_def l v (Iarray.length l) w;
  if w = -1 then () else begin
    portions_equal i b l t v (w - 1); portion_def i b t v w; has_part_def i b w; part_def i b w t v;
    if listed l w (Iarray.length l) then () else not_listed l v w (Iarray.length l)
  end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

(* {2 Both} *)

let rec (list_is_good @ total) (i : input) (b : {b : int | 1 <= b}) (c : {c : int | b <= c && good_lists i c}) :
    {u : unit | match list_of i b with None -> false | Some l -> good_list l i.watersheds} =
  good_lists_def i c;
  if b = c then () else list_is_good i b (c - 1)
[@@decreases let c : int = c in if 0 < c then c else 0]

(* In an accepted input the watersheds and the left-over together get a total that a body has,
   whichever way it is divided. *)
let (body_shared_out @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (t : total) (v : {v : number | v === body_total i b t && not (gone v)}) :
    {u : unit | portions i b t v i.watersheds === v} =
  accepted_def i; good_common_def i; list_is_good i b (Iarray.length i.lists); zero_or_one_def i.split;
  let w : {w : int | -1 <= w && w = i.watersheds} = i.watersheds in
  if i.split = 0 then
    match list_of i b with
    | None -> ()
    | Some l ->
      good_list_def l i.watersheds;
      portions_equal i b l t v w; by_shed_all l v w (Iarray.length l); given_all v (Iarray.length l)
  else
    match i.source with
    | Layer l -> good_layer_def i l
    | Pixels x ->
      good_pixels_def i x; full_def x.holder (size x) 0 i.watersheds; size_def x;
      portions_held i x b t v w; held_all i.years x b t w (size x);
      body_total_def i b t; pixel_total_def i x b t

(* {1 Nothing is lost}  The parts of all watersheds and the left-over add up to a total of all
   bodies, when each body has it. *)

let[@def] rec all_sheds (i : input) (t : total) (l : areas list) (b : int) (w : int) : number =
  if 0 <= w then Bigint.add (all_sheds i t l b (w - 1)) (add_parts i w t l b) else 0Z
[@@decreases let w : int = w in if 0 <= w then Bigint.add (Bigint.of_int w) 1Z else 0Z]

let[@def] rec add_bodies (l : areas list) (t : total) : number =
  match l with [] -> 0Z | a :: later -> Bigint.add (look a t) (add_bodies later t)

let[@def] rec all_there (l : areas list) (t : total) =
  match l with [] -> true | a :: later -> not (gone (look a t)) && all_there later t

let rec (sheds_none @ total) (i : input) (t : total) (b : int) (w : {w : int | -1 <= w}) :
    {u : unit | all_sheds i t [] b w === 0Z} =
  all_sheds_def i t [] b w;
  if w = -1 then () else begin sheds_none i t b (w - 1); add_parts_def i w t [] b end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

let rec (sheds_step @ total) (i : input) (t : total) (a : areas) (later : areas list) (b : int) (w : {w : int | -1 <= w}) :
    {u : unit | all_sheds i t (a :: later) b w === Bigint.add (portions i b t (look a t) w) (all_sheds i t later (b + 1) w)} =
  all_sheds_def i t (a :: later) b w; all_sheds_def i t later (b + 1) w; portions_def i b t (look a t) w;
  if w = -1 then () else begin
    sheds_step i t a later b (w - 1); add_parts_def i w t (a :: later) b; portion_def i b t (look a t) w
  end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

let rec (year_of_body @ total) (i : input) (b : int) (s : season) (z : {z : int | 0 <= z && z < i.years}) (y : {y : int | 0 <= y && y < i.years - z}) :
    {u : unit | in_year (body_years i b z) s y === body_total i b (Area (s, z + y))} =
  let l : {l : seasons list | l === body_years i b z} = body_years i b z in
  body_years_def i b z; in_year_def l s y;
  if y = 0 then
    match l with [] -> () | a :: _ -> of_season_def a s
  else year_of_body i b s (z + 1) (y - 1)
[@@decreases let y : int = y in y]

(* The table of a body holds its totals. *)
let (look_body @ total) (i : input) (b : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | look (body_areas i b) t === body_total i b t} =
  body_areas_def i b; look_def (body_areas i b) t;
  match t with Extent -> () | Area (s, y) -> year_of_body i b s 0 y

let rec (year_of_shed @ total) (i : input) (l : areas list) (w : int) (s : season)
    (z : {z : int | 0 <= z && z < i.years}) (y : {y : int | 0 <= y && y < i.years - z}) :
    {u : unit | in_year (shed_years i l w z) s y === shed_total i l w (Area (s, z + y))} =
  let t : {t : seasons list | t === shed_years i l w z} = shed_years i l w z in
  shed_years_def i l w z; in_year_def t s y;
  if y = 0 then match t with [] -> () | a :: _ -> of_season_def a s
  else year_of_shed i l w s (z + 1) (y - 1)
[@@decreases let y : int = y in y]

(* The table of a watershed holds its totals. *)
let (look_shed @ total) (i : input) (l : areas list) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | look (shed_areas i l w) t === shed_total i l w t} =
  shed_areas_def i l w; look_def (shed_areas i l w) t;
  match t with Extent -> () | Area (s, y) -> year_of_shed i l w s 0 y

let rec (nothing_lost @ total) (i : {i : input | accepted i})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists + 1 && all_there (all_bodies i b) t}) :
    {u : unit | all_sheds i t (all_bodies i b) b i.watersheds === add_bodies (all_bodies i b) t} =
  accepted_def i; good_common_def i; all_bodies_def i b;
  all_there_def (all_bodies i b) t; add_bodies_def (all_bodies i b) t;
  let w : {w : int | -1 <= w && w = i.watersheds} = i.watersheds in
  if b <= Iarray.length i.lists then begin
    look_body i b t; body_shared_out i b t (look (body_areas i b) t);
    sheds_step i t (body_areas i b) (all_bodies i (b + 1)) b w;
    nothing_lost i t (b + 1)
  end else sheds_none i t b w
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

(* {1 The share of kharif}  With [base] = 0 it is 100% in every year that counts, so its mean
   is 100% or missing. *)

let rec (kharif_so_far @ total) (i : {i : input | i.base = 0}) (w : int) (a : areas) (y : count) :
    {u : unit | sum_of i w a (Water Kharif) y === Bigint.mul 1_000_000Z (number_of i w a (Water Kharif) y)} =
  sum_of_def i w a (Water Kharif) y; number_of_def i w a (Water Kharif) y;
  if y = 0 then () else begin
    kharif_so_far i w a (y - 1); value_def i w a (Water Kharif) (y - 1);
    let v = look a (Area (Kharif, y - 1)) in
    share_def v v;
    if more v 0Z then share_all v else ()
  end
[@@decreases let y : int = y in y]

let (kharif_is_all @ total) (i : {i : input | i.base = 0 && 0 <= i.years}) (w : int) (a : areas) :
    {u : unit | mean i w a (Water Kharif) === (if more (number_of i w a (Water Kharif) i.years) 0Z then 1_000_000Z else (-1Z))} =
  mean_def i w a (Water Kharif); kharif_so_far i w a i.years;
  let n = number_of i w a (Water Kharif) i.years in
  rounded_def (Bigint.mul 1_000_000Z n) n;
  if more n 0Z then
    quotient (Bigint.add (Bigint.mul 2Z (Bigint.mul 1_000_000Z n)) n) (Bigint.mul 2Z n) 1_000_000Z
  else ()
