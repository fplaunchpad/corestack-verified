(* Laws of the whole answer: which inputs have to be accepted, when a number has to be missing
   and when it must not be, and which result stands at which place. *)
open Values
open Water_spec
open Water_valid
open Water_laws
open Water_accept
open Water_figures

type count = {k : int | 0 <= k}

(* {1 Accepted input}  The conditions of section 5, with the limits in numbers. The checks of
   whole tables are those that the laws ending in [_from] in [Water_accept] build. *)

let (takes_list @ total) (l : {l : int iarray | 1 <= Iarray.length l && Iarray.length l <= 100}) (watersheds : int) :
    {u : unit | not (within l 0 watersheds (Iarray.length l)) || not (once l (Iarray.length l)) || good_list l watersheds} =
  good_list_def l watersheds

let (takes_crops @ total) (i : input)
    (t : {t : int iarray iarray | Iarray.length t = i.years && lines t i.watersheds (Iarray.length t) && crop_lines t (Iarray.length t)}) :
    {u : unit | crop_table i t} =
  crop_table_def i t; shape_def t i.years i.watersheds

let (takes_common @ total)
    (i : {i : input | 1 <= i.years && i.years <= 100 && 1 <= i.watersheds
      && 0 <= i.gaps && i.gaps <= 1 && 0 <= i.split && i.split <= 1 && 0 <= i.base && i.base <= 1
      && 0 <= i.bare && i.bare <= 1 && good_lists i (Iarray.length i.lists)
      && crop_table i i.cropped.only_kharif && crop_table i i.cropped.only_other
      && crop_table i i.cropped.double && crop_table i i.cropped.triple}) : {u : unit | good_common i} =
  good_common_def i; good_crops_def i;
  zero_or_one_def i.gaps; zero_or_one_def i.split; zero_or_one_def i.base; zero_or_one_def i.bare

let (takes_pixels @ total) (i : {i : input | good_common i})
    (x : {x : pixels | i.source === Pixels x && (let n = Iarray.length x.body in
      Iarray.length x.ground = n && Iarray.length x.holder = n
      && within x.ground 10_000 2_000_000_000 n && within x.body 1 (Iarray.length i.lists) n
      && within x.holder 0 i.watersheds n
      && Iarray.length x.classes = i.years && lines x.classes n (Iarray.length x.classes)
      && holders_listed i x n && all_have_pixels i x 1
      && not (more (whole_area x.ground n) 100_000_000_000_000Z))}) : {u : unit | accepted i} =
  accepted_def i; good_pixels_def i x; size_def x; shape_def x.classes i.years (size x);
  full_def x.ground (size x) 10_000 2_000_000_000; full_def x.body (size x) 1 (Iarray.length i.lists);
  full_def x.holder (size x) 0 i.watersheds

let (takes_table @ total) (i : input) (high : int)
    (t : {t : int iarray iarray | Iarray.length t = i.years && lines t (Iarray.length i.lists) (Iarray.length t)
      && lines_within t (-1) high (Iarray.length t)}) : {u : unit | layer_table i t high} =
  layer_table_def i t high; shape_def t i.years (Iarray.length i.lists)

let (takes_layer @ total) (i : {i : input | good_common i && i.split = 0})
    (l : {l : layer | i.source === Layer l && (let n = Iarray.length i.lists in
      Iarray.length l.given = n && Iarray.length l.whole = n
      && within l.given (-1) 100_000_000_000_000 n && within l.whole (-1) 100_000_000_000_000 n
      && layer_table i l.area 100_000_000_000_000
      && layer_table i l.k 1_000_000 && layer_table i l.kr 1_000_000 && layer_table i l.krz 1_000_000
      && good_bodies i l n && not (more (extents i.years l n) 100_000_000_000_000Z))}) : {u : unit | accepted i} =
  accepted_def i; good_layer_def i l;
  full_def l.given (Iarray.length i.lists) (-1) 100_000_000_000_000;
  full_def l.whole (Iarray.length i.lists) (-1) 100_000_000_000_000

(* A year of a layer is good when one share is missing, or when they fall from kharif to zaid
   and the area is missing or fits an extent that is given. *)
let (takes_year @ total) (i : input) (l : layer) (b : int)
    (y : {y : int | cell l.k y (b - 1) = -1 || cell l.kr y (b - 1) = -1 || cell l.krz y (b - 1) = -1
      || (cell l.krz y (b - 1) <= cell l.kr y (b - 1) && cell l.kr y (b - 1) <= cell l.k y (b - 1)
          && (item l.given (b - 1) <= 0 || cell l.area y (b - 1) = -1
              || close (layer_extent i.years l b) (layer_total i.years l b (Area (Kharif, y))) (big l.area y (b - 1))))}) :
    {u : unit | good_year i l b y} =
  good_year_def i l b y; three_shares_def l b y

(* Any two areas that differ by at most 1 + extent / 1,000,000 are near enough. *)
let (takes_difference @ total) (extent : number) (kharif : number)
    (published : {p : number | (let d = Bigint.mul 1_000_000Z (Bigint.sub kharif p) in
      let most = Bigint.add 1_000_000Z extent in not (more d most) && not (more (Bigint.sub 0Z most) d))}) :
    {u : unit | close extent kharif published} =
  close_def extent kharif published; distance_def kharif published

(* {1 What acceptance gives the results} *)

let rec (sum_in_whole @ total) (n : int) (x : pixels) (b : int) (h : place) (t : total)
    (k : {k : count | within x.ground 10_000 2_000_000_000 k}) :
    {u : unit | not (more 0Z (whole_area x.ground k)) && not (more (sum n x b h t k) (whole_area x.ground k))} =
  within_def x.ground 10_000 2_000_000_000 k; sum_def n x b h t k; whole_area_def x.ground k;
  if k = 0 then () else sum_in_whole n x b h t (k - 1)
[@@decreases let k : int = k in k]

let rec (extent_in_whole @ total) (i : {i : input | accepted i}) (l : {l : layer | i.source === Layer l})
    (c : {c : int | 0 <= c && c <= Iarray.length i.lists}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) :
    {u : unit | not (more 0Z (extents i.years l c)) && (c < b || not (more (layer_extent i.years l b) (extents i.years l c)))} =
  extents_def i.years l c;
  if c = 0 then () else begin
    extent_in_whole i l (c - 1) b;
    total_positive i c Extent; body_total_def i c Extent; layer_total_def i.years l c Extent
  end
[@@decreases let c : int = c in c]

(* No total of a body is above 10^14 cm2, from pixels or from a layer. *)
let (body_fits @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | not (more (body_total i b t) 100_000_000_000_000Z)} =
  accepted_def i;
  let (extent @ total) (u : unit) : {u : unit | not (more (body_total i b Extent) 100_000_000_000_000Z)} =
    body_total_def i b Extent;
    match i.source with
    | Pixels x ->
      good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x; pixel_total_def i x b Extent;
      sum_in_whole i.years x b Everywhere Extent (size x)
    | Layer l ->
      good_layer_def i l; layer_total_def i.years l b Extent; extent_in_whole i l (Iarray.length i.lists) b in
  extent ();
  match t with
  | Extent -> ()
  | Area (Kharif, y) -> body_nested i b y
  | Area (Rabi, y) -> body_nested i b y
  | Area (Zaid, y) -> body_nested i b y

(* The list of body [b] is line [b - 1] of the lists. *)
let (own_list @ total) (i : input) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (e : int) :
    {l : int iarray | list_of i b === Some l && item l e = cell i.lists (b - 1) e && line i.lists (b - 1) === Some l} =
  ghost_ (list_of_def i b; cell_def i.lists (b - 1) e; line_def i.lists (b - 1));
  match list_of i b with Some l -> l | None -> unreachable_ ()

(* The extents of the bodies 1 to [c] together, a missing one as 0. *)
let[@def] rec extents_to (i : input) (c : int) : number =
  if 0 < c then Bigint.add (extents_to i (c - 1)) (kept (body_total i c Extent)) else 0Z
[@@decreases let c : int = c in if 0 < c then c else 0]

(* The pixels of the bodies 1 to [c], among the first [k]. *)
let[@def] rec wet_to (n : int) (x : pixels) (k : int) (c : int) : number =
  if 0 < c then Bigint.add (wet_to n x k (c - 1)) (sum n x c Everywhere Extent k) else 0Z
[@@decreases let c : int = c in if 0 < c then c else 0]

let rec (wet_step @ total) (n : int) (x : pixels) (k : {k : int | 0 < k}) (c : count) :
    {u : unit | wet_to n x k c === Bigint.add (wet_to n x (k - 1) c)
      (if 1 <= item x.body (k - 1) && item x.body (k - 1) <= c && counts n x Extent (k - 1)
       then Bigint.of_int (item x.ground (k - 1)) else 0Z)} =
  wet_to_def n x k c; wet_to_def n x (k - 1) c;
  if c = 0 then () else begin
    wet_step n x k (c - 1); sum_def n x c Everywhere Extent k; lies_def x Everywhere (k - 1)
  end
[@@decreases let c : int = c in c]

let rec (wet_none @ total) (n : int) (x : pixels) (c : count) : {u : unit | wet_to n x 0 c === 0Z} =
  wet_to_def n x 0 c;
  if c = 0 then () else begin wet_none n x (c - 1); sum_def n x c Everywhere Extent 0 end
[@@decreases let c : int = c in c]

let rec (wet_in_whole @ total) (n : int) (x : pixels) (c : count) (k : {k : count | within x.ground 10_000 2_000_000_000 k}) :
    {u : unit | not (more (wet_to n x k c) (whole_area x.ground k))} =
  within_def x.ground 10_000 2_000_000_000 k; whole_area_def x.ground k;
  if k = 0 then wet_none n x c else begin wet_in_whole n x c (k - 1); wet_step n x k c end
[@@decreases let k : int = k in k]

let rec (extents_are @ total) (i : {i : input | accepted i}) (c : {c : int | 0 <= c && c <= Iarray.length i.lists}) :
    {u : unit | match i.source with
      | Layer l -> extents_to i c === extents i.years l c
      | Pixels x -> not (more (extents_to i c) (wet_to i.years x (size x) c))} =
  extents_to_def i c;
  if c = 0 then (match i.source with Layer l -> extents_def i.years l c | Pixels x -> wet_to_def i.years x (size x) c)
  else begin
    extents_are i (c - 1); body_total_def i c Extent; arguments_ok i;
    match i.source with
    | Layer l -> extents_def i.years l c; layer_total_def i.years l c Extent
    | Pixels x ->
      wet_to_def i.years x (size x) c; pixel_total_def i x c Extent; size_def x;
      accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000;
      seasons_nest i.years x c Everywhere 0 (size x)
  end
[@@decreases let c : int = c in c]

(* All extents together are at most 10^14 cm2. *)
let (bodies_fit @ total) (i : {i : input | accepted i}) :
    {u : unit | not (more (extents_to i (Iarray.length i.lists)) 100_000_000_000_000Z)} =
  accepted_def i; extents_are i (Iarray.length i.lists);
  match i.source with
  | Layer l -> good_layer_def i l
  | Pixels x ->
    good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
    wet_in_whole i.years x (Iarray.length i.lists) (size x)

(* The total that is checked lies between the number of pixels times the smallest area and times
   the largest. When all pixels have one area it is their number times that. *)
let rec (whole_between @ total) (a : int iarray) (low : int) (high : int) (k : {k : count | within a low high k}) :
    {u : unit | not (more (Bigint.mul (Bigint.of_int low) (Bigint.of_int k)) (whole_area a k))
      && not (more (whole_area a k) (Bigint.mul (Bigint.of_int high) (Bigint.of_int k)))} =
  within_def a low high k; whole_area_def a k;
  if k = 0 then () else whole_between a low high (k - 1)
[@@decreases let k : int = k in k]

(* The published area and the one in the results differ by at most 1 + extent / 1,000,000. *)
let (area_agrees @ total) (i : {i : input | accepted i}) (l : {l : layer | i.source === Layer l})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists && 0 < item l.given (b - 1)})
    (y : {y : int | 0 <= y && y < i.years && cell l.area y (b - 1) <> -1 && cell l.k y (b - 1) <> -1
      && cell l.kr y (b - 1) <> -1 && cell l.krz y (b - 1) <> -1}) :
    {u : unit | (let d = Bigint.mul 1_000_000Z (Bigint.sub (body_total i b (Area (Kharif, y))) (Bigint.of_int (cell l.area y (b - 1)))) in
      let most = Bigint.add 1_000_000Z (Bigint.of_int (item l.given (b - 1))) in
      not (more d most) && not (more (Bigint.sub 0Z most) d))} =
  accepted_def i; good_layer_def i l; body_at i l (Iarray.length i.lists) b; year_at i l b i.years y;
  good_year_def i l b y; three_shares_def l b y; layer_extent_def i.years l b;
  body_total_def i b (Area (Kharif, y)); big_def l.area y (b - 1);
  let v = layer_total i.years l b (Area (Kharif, y)) in let a = big l.area y (b - 1) in
  close_def (layer_extent i.years l b) v a; distance_def v a

(* An extent that is given is the extent. *)
let (given_extent @ total) (i : input) (l : {l : layer | i.source === Layer l}) (b : {b : int | 1 <= item l.given (b - 1)}) :
    {u : unit | body_total i b Extent === Bigint.of_int (item l.given (b - 1))} =
  body_total_def i b Extent; layer_total_def i.years l b Extent; layer_extent_def i.years l b

(* An extent that is missing or 0 is recovered from the years, and then from the total area. *)
let (extent_recovered @ total) (i : input) (l : {l : layer | i.source === Layer l}) (b : {b : int | item l.given (b - 1) <= 0}) :
    {u : unit | body_total i b Extent === recovered l b i.years} =
  body_total_def i b Extent; layer_total_def i.years l b Extent; layer_extent_def i.years l b

(* {1 Classes}  The class counts the seasons with water: 2 has one, 3 has two and 4 has three, and
   no other class has any. *)
let (seasons_of_class @ total) (c : int) :
    {u : unit | (if wet Kharif c then 1 else 0) + (if wet Rabi c then 1 else 0) + (if wet Zaid c then 1 else 0)
      = (if 2 <= c && c <= 4 then c - 1 else 0)} =
  wet_def Kharif c; wet_def Rabi c; wet_def Zaid c

(* {1 Missing, in both directions}  A total of a body from pixels. *)

let (gone_is_missing @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | gone (body_total i b t) = missing i x b t} =
  body_total_def i b t; pixel_total_def i x b t; arguments_ok i;
  accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
  match t with
  | Extent -> seasons_nest i.years x b Everywhere 0 (size x)
  | Area (Kharif, y) -> seasons_nest i.years x b Everywhere y (size x)
  | Area (Rabi, y) -> seasons_nest i.years x b Everywhere y (size x)
  | Area (Zaid, y) -> seasons_nest i.years x b Everywhere y (size x)

(* When the year is missing, this pixel has no data, or with [gaps] = 1 one like it has none. When
   it is not missing, this pixel has data, or with [gaps] = 0 one like it has. *)
let (why_missing @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x}) (s : season)
    (y : {y : int | 0 <= y && y < i.years}) (p : {p : int | 0 <= p && p < size x}) :
    {q : int | 0 <= q && q < size x && item x.body q = item x.body p
      && has_data (cell x.classes y q) = not (gone (body_total i (item x.body p) (Area (s, y))))
      && (q = p || (i.gaps = 1) = gone (body_total i (item x.body p) (Area (s, y))))} =
  let b = get x.body p in
  ghost_ (pixel_ok i x p; arguments_ok i; gone_is_missing i x b (Area (s, y)); missing_def i x b (Area (s, y));
          holds_def i.years x (Seen y) p; holds_def i.years x (Unseen y) p);
  if i.gaps = 0 then begin
    if some i.years x b (Seen y) (size x) then begin
      let q = which i.years x b (Seen y) (size x) in
      ghost_ (holds_def i.years x (Seen y) q); q
    end else begin
      ghost_ (if has_data (cell x.classes y p) then one_is_some i.years x b (Seen y) (size x) p else ());
      p
    end
  end else begin
    if some i.years x b (Unseen y) (size x) then begin
      let q = which i.years x b (Unseen y) (size x) in
      ghost_ (holds_def i.years x (Unseen y) q); q
    end else begin
      ghost_ (if has_data (cell x.classes y p) then () else one_is_some i.years x b (Unseen y) (size x) p);
      p
    end
  end

(* An extent is missing only when no pixel of the body has data in any year. *)
let (data_gives_extent @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (p : {p : int | 0 <= p && p < size x}) (y : {y : int | 0 <= y && y < i.years && has_data (cell x.classes y p)}) :
    {u : unit | not (gone (body_total i (item x.body p) Extent))} =
  let b = item x.body p in
  pixel_ok i x p; gone_is_missing i x b Extent; missing_def i x b Extent;
  seen_once x p i.years y; holds_def i.years x Ever_seen p; one_is_some i.years x b Ever_seen (size x) p

(* {2 A watershed} *)

(* A part comes from an entry of the list, or from a pixel that the watershed holds. *)
type origin = Entry of int | Pixel of int

let (part_from @ total) (i : input) (b : int) (w : {w : int | has_part i b w}) :
    {o : origin | match o with
      | Entry e -> (match list_of i b with None -> false | Some l -> 0 <= e && e < Iarray.length l && item l e = w)
      | Pixel p -> i.split = 1 && (match i.source with Layer _ -> false
          | Pixels x -> 0 <= p && p < size x && item x.body p = b && item x.holder p = w)} =
  ghost_ (has_part_def i b w);
  let (by_pixel @ total) (v : {v : int | v = w && (match i.source with Pixels x -> i.split = 1 && some i.years x b (Lies w) (size x) | Layer _ -> false)}) :
      {o : origin | match o with Entry _ -> false
        | Pixel p -> i.split = 1 && (match i.source with Layer _ -> false
            | Pixels x -> 0 <= p && p < size x && item x.body p = b && item x.holder p = w)} =
    match i.source with
    | Pixels x -> let p = which i.years x b (Lies w) (size x) in ghost_ (holds_def i.years x (Lies w) p); Pixel p
    | Layer _ -> unreachable_ () in
  match list_of i b with
  | Some l -> if listed l w (Iarray.length l) then Entry (entry l w (Iarray.length l)) else by_pixel w
  | None -> by_pixel w

let rec (missing_body @ total) (i : input) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (b : {b : body | any_missing i w t (all_bodies i b) b}) :
    {c : int | b <= c && c <= Iarray.length i.lists && has_part i c w && gone (body_total i c t)} =
  ghost_ (all_bodies_def i b; any_missing_def i w t (all_bodies i b) b);
  if b <= Iarray.length i.lists then begin
    ghost_ (look_body i b t);
    if has_part i b w && gone (body_total i b t) then b else missing_body i w t (b + 1)
  end else unreachable_ ()
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then n + 1 - b else 0]

let rec (has_any @ total) (i : input) (w : int) (b : body)
    (c : {c : int | b <= c && c <= Iarray.length i.lists && has_part i c w}) : {u : unit | any_part i w (all_bodies i b) b} =
  all_bodies_def i b; any_part_def i w (all_bodies i b) b;
  if b = c then () else has_any i w (b + 1) c
[@@decreases let b : int = b in let c : int = c in c - b]

(* A watershed with a part has a missing total only because of a body with a part in it that has
   none itself. This gives the body. *)
let (gap_has_cause @ total) (i : input) (c : {c : int | 1 <= c && c <= Iarray.length i.lists})
    (w : {w : int | has_part i c w})
    (t : {t : total | (match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years)
      && accepted i && gone (shed_total i (all_bodies i 1) w t)}) :
    {d : int | 1 <= d && d <= Iarray.length i.lists && has_part i d w && gone (body_total i d t)} =
  ghost_ (has_any i w 1 c; shed_total_def i (all_bodies i 1) w t;
          if any_missing i w t (all_bodies i 1) 1 then () else parts_positive i w t 1);
  missing_body i w t 1

let rec (no_part_at_all @ total) (i : input) (w : int)
    (none : ((c : {c : int | 1 <= c && c <= Iarray.length i.lists}) -> {u : unit | not (has_part i c w)}) @ total)
    (b : {b : body | b <= Iarray.length i.lists + 1}) : {u : unit | not (any_part i w (all_bodies i b) b)} =
  all_bodies_def i b; any_part_def i w (all_bodies i b) b;
  if b <= Iarray.length i.lists then begin none b; no_part_at_all i w none (b + 1) end else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

(* When no body has a part in the watershed, [bare] decides. *)
let (bare_decides @ total) (i : input) (w : int)
    (none : ((c : {c : int | 1 <= c && c <= Iarray.length i.lists}) -> {u : unit | not (has_part i c w)}) @ total) (t : total) :
    {u : unit | shed_total i (all_bodies i 1) w t === (if w = 0 || i.bare = 1 then 0Z else (-1Z))} =
  no_part_at_all i w none 1; without_body i (all_bodies i 1) w t

(* {1 Which result stands where} *)

let[@def] rec body_number (l : body_result list) (k : int) : body_result option =
  match l with [] -> None | r :: later -> if k = 0 then Some r else body_number later (k - 1)

let[@def] rec shed_number (l : shed_result list) (k : int) : shed_result option =
  match l with [] -> None | r :: later -> if k = 0 then Some r else shed_number later (k - 1)

let rec (body_stands @ total) (i : input) (b : body) (c : {c : int | b <= c && c <= Iarray.length i.lists}) :
    {r : body_result | body_number (body_results (all_bodies i b)) (c - b) === Some r
      && r.areas === body_areas i c && r.shares === extent_shares r.areas.extent r.areas.each
      && r.class_ = size_class r.areas.extent} =
  ghost_ (all_bodies_def i b; body_results_def (all_bodies i b); body_number_def (body_results (all_bodies i b)) (c - b));
  if b = c then
    let a = body_areas i b in
    { areas = a; shares = extent_shares a.extent a.each; class_ = size_class a.extent }
  else body_stands i (b + 1) c
[@@decreases let b : int = b in let c : int = c in c - b]

let rec (share_in_year @ total) (e : number) (l : seasons list) (s : season) (y : count) :
    {u : unit | in_year (extent_shares e l) s y === share (in_year l s y) e} =
  let r : {r : seasons list | r === extent_shares e l} = extent_shares e l in
  extent_shares_def e l; in_year_def l s y; in_year_def r s y;
  match l with
  | [] -> share_def (-1Z) e
  | a :: later ->
    if y = 0 then (match r with [] -> () | q :: _ -> of_season_def a s; of_season_def q s)
    else share_in_year e later s (y - 1)

(* Result [b - 1] of the answer is that of body [b]: its areas, the share of each in its extent,
   and the class of its extent. *)
let (body_result_of @ total) (i : input) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (s : season)
    (y : {y : int | 0 <= y && y < i.years}) :
    {r : body_result | body_number (results i).bodies (b - 1) === Some r
      && in_year r.areas.each s y === body_total i b (Area (s, y)) && r.areas.extent === body_total i b Extent
      && in_year r.shares s y === share (body_total i b (Area (s, y))) (body_total i b Extent)
      && r.class_ = size_class (body_total i b Extent)} =
  ghost_ (results_def i);
  let r = body_stands i 1 b in
  ghost_ (look_body i b (Area (s, y)); look_body i b Extent; look_def (body_areas i b) (Area (s, y));
          look_def (body_areas i b) Extent; share_in_year r.areas.extent r.areas.each s y);
  r

let rec (shed_stands @ total) (i : input) (l : areas list) (v : count) (w : {w : int | v < w && w <= i.watersheds}) :
    {r : shed_result | shed_number (shed_results i l v) (w - 1 - v) === Some r && r === shed_result i w (shed_areas i l w)} =
  ghost_ (shed_results_def i l v; shed_number_def (shed_results i l v) (w - 1 - v));
  if w = v + 1 then shed_result i w (shed_areas i l w) else shed_stands i l (v + 1) w
[@@decreases let v : int = v in let w : int = w in w - v]

(* Result [w - 1] is that of watershed [w], with its own areas and its own cropped land. *)
let (shed_result_of @ total) (i : input) (w : {w : int | 1 <= w && w <= i.watersheds})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {r : shed_result | shed_number (results i).sheds (w - 1) === Some r
      && r === shed_result i w (shed_areas i (all_bodies i 1) w)
      && look r.water t === shed_total i (all_bodies i 1) w t} =
  ghost_ (results_def i);
  let r = shed_stands i (all_bodies i 1) 0 w in
  ghost_ (shed_result_def i w (shed_areas i (all_bodies i 1) w); look_shed i (all_bodies i 1) w t);
  r

let (left_over_of @ total) (i : input)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | look (results i).left_over t === shed_total i (all_bodies i 1) 0 t} =
  results_def i; look_shed i (all_bodies i 1) 0 t

let rec (years_of_shed @ total) (i : input) (l : areas list) (w : int) (y : {y : int | 0 <= y && y <= i.years}) :
    {u : unit | years_in (shed_years i l w y) === Bigint.of_int (i.years - y)} =
  shed_years_def i l w y; years_in_def (shed_years i l w y);
  if y < i.years then years_of_shed i l w (y + 1) else ()
[@@decreases let y : int = y in i.years - y]

(* {1 Figures of a watershed} *)

(* When two figures count in the same years and one is never above the other, neither are its
   sum and its mean. *)
let rec (sums_in_order @ total) (i : input) (w : int) (a : areas) (f : figure) (g : figure) (n : int)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | (gone (value i w a f y) && gone (value i w a g y))
      || (not (more 0Z (value i w a f y)) && not (more (value i w a f y) (value i w a g y)))}) @ total)
    (y : {y : int | 0 <= y && y <= n}) :
    {u : unit | number_of i w a f y === number_of i w a g y && not (more 0Z (sum_of i w a f y))
      && not (more (sum_of i w a f y) (sum_of i w a g y))} =
  number_of_def i w a f y; sum_of_def i w a f y; number_of_def i w a g y; sum_of_def i w a g y;
  if y = 0 then () else begin sums_in_order i w a f g n each (y - 1); each (y - 1) end
[@@decreases let y : int = y in y]

let (means_in_order @ total) (i : input) (w : int) (a : areas) (f : figure)
    (g : {g : figure | number_of i w a f i.years === number_of i w a g i.years
      && not (more (sum_of i w a f i.years) (sum_of i w a g i.years))}) :
    {u : unit | (gone (mean i w a f) && gone (mean i w a g)) || not (more (mean i w a f) (mean i w a g))} =
  mean_def i w a f; mean_def i w a g;
  let n = number_of i w a f i.years in
  if more n 0Z then grows (sum_of i w a f i.years) (sum_of i w a g i.years) n else ()

let (water_in_order @ total) (i : {i : input | accepted i}) (w : int) (s : season) (r : season)
    (y : {y : int | 0 <= y && y < i.years && (match s, r with Zaid, Rabi -> true | Rabi, Kharif -> true | _ -> false)}) :
    {u : unit | (let a = shed_areas i (all_bodies i 1) w in
      ((gone (value i w a (Water s) y) && gone (value i w a (Water r) y))
       || (not (more 0Z (value i w a (Water s) y)) && not (more (value i w a (Water s) y) (value i w a (Water r) y))))
      && ((gone (value i w a (Mean_area s) y) && gone (value i w a (Mean_area r) y))
       || (not (more 0Z (value i w a (Mean_area s) y)) && not (more (value i w a (Mean_area s) y) (value i w a (Mean_area r) y)))))} =
  let l = all_bodies i 1 in
  let a = shed_areas i l w in
  value_def i w a (Water s) y; value_def i w a (Water r) y; value_def i w a (Mean_area s) y; value_def i w a (Mean_area r) y;
  shed_nested i w y; look_def a Extent;
  look_shed i l w (Area (Kharif, y)); look_shed i l w (Area (Rabi, y)); look_shed i l w (Area (Zaid, y)); look_shed i l w Extent;
  let p = look a (Area (s, y)) in let q = look a (Area (r, y)) in
  let base = if i.base = 0 then look a (Area (Kharif, y)) else a.extent in
  share_def p base; share_def q base;
  if more p (-1Z) && more base 0Z then begin
    grows (Bigint.mul 1_000_000Z p) (Bigint.mul 1_000_000Z q) base; share_range p base
  end else ()

let (pair_in_order @ total) (i : {i : input | accepted i}) (w : int) (s : season)
    (r : {r : season | match s, r with Zaid, Rabi -> true | Rabi, Kharif -> true | _ -> false}) :
    {u : unit | (let a = shed_areas i (all_bodies i 1) w in
      ((gone (mean i w a (Water s)) && gone (mean i w a (Water r))) || not (more (mean i w a (Water s)) (mean i w a (Water r))))
      && ((gone (mean i w a (Mean_area s)) && gone (mean i w a (Mean_area r)))
          || not (more (mean i w a (Mean_area s)) (mean i w a (Mean_area r))))
      && not (more 0Z (sum_of i w a (Mean_area s) i.years))
      && not (more (sum_of i w a (Mean_area s) i.years) (sum_of i w a (Mean_area r) i.years)))} =
  let a = shed_areas i (all_bodies i 1) w in
  arguments_ok i;
  let n = i.years in
  let f = Water s in let g = Water r in
  let (shares @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | (gone (value i w a f y) && gone (value i w a g y))
      || (not (more 0Z (value i w a f y)) && not (more (value i w a f y) (value i w a g y)))} = water_in_order i w s r y in
  sums_in_order i w a f g n shares n; means_in_order i w a f g;
  let f = Mean_area s in let g = Mean_area r in
  let (areas @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | (gone (value i w a f y) && gone (value i w a g y))
      || (not (more 0Z (value i w a f y)) && not (more (value i w a f y) (value i w a g y)))} = water_in_order i w s r y in
  sums_in_order i w a f g n areas n; means_in_order i w a f g

(* In the result of a watershed no figure of a later season is above that of an earlier one: the
   shares of 8a and the areas of 8c. The ratio 8d is from 0 to 1, or missing. *)
let (figures_in_order @ total) (i : {i : input | accepted i}) (w : int) :
    {u : unit | (let r = shed_result i w (shed_areas i (all_bodies i 1) w) in
      not (more r.of_water.zaid r.of_water.rabi) && not (more r.of_water.rabi r.of_water.kharif)
      && not (more r.mean_rabi r.mean_kharif)
      && (gone r.rabi_ratio || (not (more 0Z r.rabi_ratio) && not (more r.rabi_ratio 10_000Z))))} =
  let a = shed_areas i (all_bodies i 1) w in
  shed_result_def i w a; pair_in_order i w Zaid Rabi; pair_in_order i w Rabi Kharif;
  ratio_def i w a;
  let k = sum_of i w a (Mean_area Kharif) i.years in
  if more k 0Z then stays 0Z 10_000Z (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) k else ()

(* {2 Rounding of the printed figures} *)

(* The ratio is there when kharif has water in some year, and then it is the nearest one. *)
let (ratio_nearest @ total) (i : input) (w : int) (a : {a : areas | not (more 0Z (sum_of i w a (Mean_area Rabi) i.years))}) :
    {u : unit | (let r = (shed_result i w a).rabi_ratio in
      let k = sum_of i w a (Mean_area Kharif) i.years in
      let p = Bigint.mul 20_000Z (sum_of i w a (Mean_area Rabi) i.years) in
      if more k 0Z then not (gone r) && not (more (Bigint.mul 2Z (Bigint.mul r k)) (Bigint.add p k))
        && more (Bigint.add (Bigint.mul 2Z (Bigint.mul r k)) k) p
      else gone r)} =
  shed_result_def i w a; ratio_def i w a;
  let k = sum_of i w a (Mean_area Kharif) i.years in
  let p = Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years) in
  if more k 0Z then begin nearest p k; stays 0Z p p k end else ()

let (mean_nearest @ total) (i : input) (w : int) (a : areas)
    (f : {f : figure | more (number_of i w a f i.years) 0Z}) :
    {u : unit | (let m = Bigint.mul 2Z (Bigint.mul (mean i w a f) (number_of i w a f i.years)) in
      let s = Bigint.mul 2Z (sum_of i w a f i.years) in
      not (more m (Bigint.add s (number_of i w a f i.years))) && more (Bigint.add m (number_of i w a f i.years)) s)} =
  mean_def i w a f; nearest (sum_of i w a f i.years) (number_of i w a f i.years)

(* {2 Years that do not count, dry years and full years}  Said of the printed figures, with the
   land taken from the cells of its tables. *)

let[@def transparent] printed (r : shed_result) (f : figure) : number =
  match f with
  | Water Kharif -> r.of_water.kharif | Water Rabi -> r.of_water.rabi | Water Zaid -> r.of_water.zaid
  | Per_crops Kharif -> r.of_crops.kharif | Per_crops Rabi -> r.of_crops.rabi | Per_crops Zaid -> r.of_crops.zaid
  | Mean_area Kharif -> r.mean_kharif | Mean_area Rabi -> r.mean_rabi
  | Mean_area Zaid -> (-1Z)

let[@def transparent] water_of (a : areas) (f : figure) (y : int) : number =
  match f with Water s -> look a (Area (s, y)) | Per_crops s -> look a (Area (s, y)) | Mean_area s -> look a (Area (s, y))

(* What the water of a year is compared with, and -1 when that is missing. *)
let[@def transparent] whole_of (i : input) (w : int) (a : areas) (f : figure) (y : int) : number =
  match f with
  | Water _ -> if i.base = 1 then a.extent else look a (Area (Kharif, y))
  | Per_crops Zaid -> Bigint.of_int (cell i.cropped.triple y (w - 1))
  | Per_crops Rabi ->
    if cell i.cropped.only_other y (w - 1) < 0 || cell i.cropped.double y (w - 1) < 0 || cell i.cropped.triple y (w - 1) < 0 then (-1Z)
    else Bigint.of_int (cell i.cropped.only_other y (w - 1) + cell i.cropped.double y (w - 1) + cell i.cropped.triple y (w - 1))
  | Per_crops Kharif ->
    if cell i.cropped.only_kharif y (w - 1) < 0 || cell i.cropped.double y (w - 1) < 0 || cell i.cropped.triple y (w - 1) < 0 then (-1Z)
    else Bigint.of_int (cell i.cropped.only_kharif y (w - 1) + cell i.cropped.double y (w - 1) + cell i.cropped.triple y (w - 1))
  | Mean_area _ -> 1Z

(* The year does not count. *)
let[@def transparent] idle (i : input) (w : int) (a : areas) (f : figure) (y : int) =
  more 0Z (water_of a f y) || not (more (whole_of i w a f y) 0Z)

let (value_of_year @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (a : areas)
    (f : figure) (y : {y : int | 0 <= y && y < i.years && (gone (water_of a f y) || not (more 0Z (water_of a f y)))}) :
    {u : unit | gone (value i w a f y) = idle i w a f y
      && (idle i w a f y || match f with
          | Mean_area _ -> value i w a f y === water_of a f y
          | Water _ -> value i w a f y === share (water_of a f y) (whole_of i w a f y)
          | Per_crops _ -> value i w a f y === share (water_of a f y) (whole_of i w a f y))} =
  arguments_ok i; crops_ok i w y; crops_small i w y; value_def i w a f y;
  (match f with Per_crops s -> crops_def i.cropped w s y | _ -> ());
  let p = water_of a f y in let q = whole_of i w a f y in
  share_def p q;
  if more p (-1Z) && more q 0Z then stays 0Z (Bigint.mul 1_000_000Z p) (Bigint.mul 1_000_000Z p) q else ()

(* Every year that counts has the value [v], and year [z] counts: the mean is [v]. *)
let rec (steady_sum @ total) (i : input) (w : int) (a : areas) (f : figure) (v : {v : number | not (gone v)}) (n : int)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (value i w a f y) || value i w a f y === v}) @ total)
    (z : {z : int | 0 <= z && z < n && not (gone (value i w a f z))}) (y : {y : int | 0 <= y && y <= n}) :
    {u : unit | sum_of i w a f y === Bigint.mul v (number_of i w a f y) && not (more 0Z (number_of i w a f y))
      && (y <= z || more (number_of i w a f y) 0Z)} =
  number_of_def i w a f y; sum_of_def i w a f y;
  if y = 0 then () else begin steady_sum i w a f v n each z (y - 1); each (y - 1) end
[@@decreases let y : int = y in y]

let (steady_mean @ total) (i : input) (w : int) (a : areas) (f : figure) (v : {v : number | not (gone v)})
    (n : {n : int | n = i.years})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (value i w a f y) || value i w a f y === v}) @ total)
    (z : {z : int | 0 <= z && z < n && not (gone (value i w a f z))}) : {u : unit | mean i w a f === v} =
  steady_sum i w a f v n each z n; mean_def i w a f;
  let m = number_of i w a f n in
  rounded_def (Bigint.mul v m) m;
  quotient (Bigint.add (Bigint.mul 2Z (Bigint.mul v m)) m) (Bigint.mul 2Z m) v

let rec (no_year_counts @ total) (i : input) (w : int) (a : areas) (f : figure) (n : int)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (value i w a f y)}) @ total)
    (y : {y : int | 0 <= y && y <= n}) : {u : unit | number_of i w a f y === 0Z} =
  number_of_def i w a f y;
  if y = 0 then () else begin no_year_counts i w a f n each (y - 1); each (y - 1) end
[@@decreases let y : int = y in y]

type shown = {f : figure | match f with Mean_area Zaid -> false | _ -> true}

let (printed_is_mean @ total) (i : input) (w : int) (a : areas) (f : shown) :
    {u : unit | printed (shed_result i w a) f === mean i w a f} =
  shed_result_def i w a

(* Without a year that counts the figure is missing. *)
let (idle_figure @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (a : areas) (f : shown)
    (n : {n : int | n = i.years})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit |
      (gone (water_of a f y) || not (more 0Z (water_of a f y))) && idle i w a f y}) @ total) :
    {u : unit | gone (printed (shed_result i w a) f)} =
  arguments_ok i;
  let (gone_each @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | gone (value i w a f y)} =
    each y; value_of_year i w a f y in
  no_year_counts i w a f n gone_each n; mean_def i w a f; printed_is_mean i w a f

(* When the season is dry in all years that count, and year [z] does, the figure is 0. *)
let (dry_figure @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (a : areas) (f : shown)
    (n : {n : int | n = i.years})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (water_of a f y)
      || (not (more 0Z (water_of a f y)) && (idle i w a f y || water_of a f y === 0Z))}) @ total)
    (z : {z : int | 0 <= z && z < n && not (idle i w a f z)}) :
    {u : unit | printed (shed_result i w a) f === 0Z} =
  let v = 0Z in
  let (zero @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | gone (value i w a f y) || value i w a f y === v} =
    each y; value_of_year i w a f y;
    let q = whole_of i w a f y in
    share_def 0Z q;
    if more q 0Z then stays 0Z 0Z 0Z q else () in
  each z; value_of_year i w a f z; steady_mean i w a f v n zero z; printed_is_mean i w a f

(* When the water is as large as what it is compared with in all years that count, and year [z]
   does, the share is 1,000,000. *)
let (full_figure @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (a : areas)
    (f : {f : figure | match f with Mean_area _ -> false | _ -> true}) (n : {n : int | n = i.years})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (water_of a f y)
      || (not (more 0Z (water_of a f y)) && (idle i w a f y || water_of a f y === whole_of i w a f y))}) @ total)
    (z : {z : int | 0 <= z && z < n && not (idle i w a f z)}) :
    {u : unit | printed (shed_result i w a) f === 1_000_000Z} =
  let v = 1_000_000Z in
  let (all @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | gone (value i w a f y) || value i w a f y === v} =
    each y; value_of_year i w a f y;
    let q = whole_of i w a f y in
    if more q 0Z then share_all q else () in
  each z; value_of_year i w a f z; steady_mean i w a f v n all z; printed_is_mean i w a f

(* When the area is [v] in all years that have one, and year [z] does, so is its mean. *)
let (steady_area @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (a : areas)
    (s : {s : season | match s with Zaid -> false | _ -> true}) (v : {v : number | not (more 0Z v)})
    (n : {n : int | n = i.years})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (look a (Area (s, y))) || look a (Area (s, y)) === v}) @ total)
    (z : {z : int | 0 <= z && z < n && look a (Area (s, z)) === v}) :
    {u : unit | (let r = shed_result i w a in match s with Kharif -> r.mean_kharif === v | _ -> r.mean_rabi === v)} =
  let f = Mean_area s in
  let (same @ total) (y : {y : int | 0 <= y && y < n}) : {u : unit | gone (value i w a f y) || value i w a f y === v} =
    each y; value_of_year i w a f y in
  value_of_year i w a f z; steady_mean i w a f v n same z; printed_is_mean i w a f

(* {1 Inputs that are accepted}  The laws speak of accepted input. These two families show that
   there is some, for every pixel area, class, set of arguments, area of cropped land and three
   falling shares, up to the limits, with the areas that they have to give. *)

type flag = {f : int | 0 <= f && f <= 1}
type crop = {v : int | v = -1 || v = 0 || (10_000 <= v && v <= 100_000_000_000_000)}

(* One year and one place. *)
let (single @ total) (v : int) :
    {t : int iarray iarray | Iarray.length t = 1 && cell t 0 0 = v && lines t 1 1
      && (match line t 0 with None -> false | Some l -> Iarray.length l = 1 && item l 0 = v)} =
  let l = [: v :] in
  let t = [: l :] in
  ghost_ (item_def l 0; cell_def t 0 0; line_def t 0; lines_def t 1 1; lines_def t 1 0);
  t

let (crop_of @ total) (i : {i : input | i.years = 1 && i.watersheds = 1}) (v : crop)
    (t : {t : int iarray iarray | Iarray.length t = 1 && lines t 1 1
      && (match line t 0 with None -> false | Some l -> Iarray.length l = 1 && item l 0 = v)}) : {u : unit | crop_table i t} =
  crop_lines_def t 1; crop_lines_def t 0; crop_area_def v;
  (match line t 0 with None -> () | Some l -> crop_line_def l 1; crop_line_def l 0);
  takes_crops i t

let (in_single @ total) (low : int) (high : int) (v : {v : int | low <= v && v <= high})
    (t : {t : int iarray iarray | Iarray.length t = 1
      && (match line t 0 with None -> false | Some l -> Iarray.length l = 1 && item l 0 = v)}) :
    {u : unit | lines_within t low high 1} =
  lines_within_def t low high 1; lines_within_def t low high 0;
  match line t 0 with None -> () | Some l -> within_def l low high 1; within_def l low high 0

let (common @ total) (source : source) (gaps : flag) (split : flag) (base : flag) (bare : flag)
    (one : crop) (other : crop) (two : crop) (three : crop) :
    {i : input | good_common i && i.source === source && i.years = 1 && i.watersheds = 1 && Iarray.length i.lists = 1
      && i.gaps = gaps && i.split = split && i.base = base && i.bare = bare
      && (match list_of i 1 with None -> false | Some l -> Iarray.length l = 1 && item l 0 = 1)} =
  let l = [: 1 :] in
  let lists = [: l :] in
  let only_kharif = single one in let only_other = single other in
  let double = single two in let triple = single three in
  let i = { years = 1; watersheds = 1; lists; source; gaps; split; base; bare;
            cropped = { only_kharif; only_other; double; triple } } in
  ghost_ (item_def l 0; list_of_def i 1; within_def l 0 1 1; within_def l 0 1 0; once_def l 1; once_def l 0;
          listed_def l 1 0; takes_list l 1; good_lists_def i 1; good_lists_def i 0;
          crop_of i one only_kharif; crop_of i other only_other; crop_of i two double; crop_of i three triple;
          takes_common i);
  i

(* One pixel, in the watershed or outside. *)
let (one_pixel @ total) (g : {g : int | 10_000 <= g && g <= 2_000_000_000}) (c : int) (w : flag)
    (gaps : flag) (split : flag) (base : flag) (bare : flag) (one : crop) (other : crop) (two : crop) (three : crop) :
    {i : input | accepted i
      && body_total i 1 (Area (Kharif, 0)) === Bigint.of_int (if c < 1 || 13 < c then -1 else if c = 2 || c = 3 || c = 4 then g else 0)
      && body_total i 1 (Area (Rabi, 0)) === Bigint.of_int (if c < 1 || 13 < c then -1 else if c = 3 || c = 4 then g else 0)
      && body_total i 1 (Area (Zaid, 0)) === Bigint.of_int (if c < 1 || 13 < c then -1 else if c = 4 then g else 0)
      && body_total i 1 Extent === Bigint.of_int (if c < 1 || 13 < c then -1 else if c = 2 || c = 3 || c = 4 then g else 0)} =
  let ground = [: g :] in let body = [: 1 :] in let holder = [: w :] in
  let classes = single c in
  let x = { ground; body; holder; classes } in
  let i = common (Pixels x) gaps split base bare one other two three in
  ghost_ (
    item_def ground 0; item_def body 0; item_def holder 0; size_def x;
    within_def ground 10_000 2_000_000_000 1; within_def ground 10_000 2_000_000_000 0;
    within_def body 1 1 1; within_def body 1 1 0; within_def holder 0 1 1; within_def holder 0 1 0;
    (match list_of i 1 with None -> () | Some l -> listed_def l w 1);
    holders_listed_def i x 1; holders_listed_def i x 0; whole_area_def ground 1; whole_area_def ground 0;
    some_def 1 x 1 Exists 1; holds_def 1 x Exists 0; all_have_pixels_def i x 1; all_have_pixels_def i x 2;
    takes_pixels i x;
    let (of_ @ total) (t : {t : total | match t with Extent -> true | Area (_, y) -> y = 0}) :
        {u : unit | body_total i 1 t === (if not (has_data c) then (-1Z)
          else if (match t with Area (s, _) -> wet s c | Extent -> wet Kharif c) then Bigint.of_int g else 0Z)} =
      body_total_def i 1 t; pixel_total_def i x 1 t; missing_def i x 1 t;
      some_def 1 x 1 (Seen 0) 1; some_def 1 x 1 (Seen 0) 0; holds_def 1 x (Seen 0) 0;
      some_def 1 x 1 (Unseen 0) 1; some_def 1 x 1 (Unseen 0) 0; holds_def 1 x (Unseen 0) 0;
      some_def 1 x 1 Ever_seen 1; some_def 1 x 1 Ever_seen 0; holds_def 1 x Ever_seen 0;
      ever_seen_def x 0 1; ever_seen_def x 0 0; ever_wet_def x 0 1; ever_wet_def x 0 0;
      sum_def 1 x 1 Everywhere t 1; sum_def 1 x 1 Everywhere t 0; lies_def x Everywhere 0; counts_def 1 x t 0 in
    of_ (Area (Kharif, 0)); of_ (Area (Rabi, 0)); of_ (Area (Zaid, 0)); of_ Extent;
    has_data_def c; wet_def Kharif c; wet_def Rabi c; wet_def Zaid c);
  i

(* One body of a layer with a given extent and three shares, and no area. *)
let (one_shape @ total) (e : {e : int | 1 <= e && e <= 100_000_000_000_000}) (k : {k : int | 0 <= k && k <= 1_000_000})
    (kr : {r : int | 0 <= r && r <= k}) (krz : {z : int | 0 <= z && z <= kr})
    (gaps : flag) (base : flag) (bare : flag) (one : crop) (other : crop) (two : crop) (three : crop) :
    {i : input | accepted i && body_total i 1 Extent === Bigint.of_int e
      && body_total i 1 (Area (Kharif, 0)) === rounded (Bigint.mul (Bigint.of_int e) (Bigint.of_int k)) 1_000_000Z
      && body_total i 1 (Area (Rabi, 0)) === rounded (Bigint.mul (Bigint.of_int e) (Bigint.of_int kr)) 1_000_000Z
      && body_total i 1 (Area (Zaid, 0)) === rounded (Bigint.mul (Bigint.of_int e) (Bigint.of_int krz)) 1_000_000Z} =
  let given = [: e :] in let whole = [: -1 :] in
  let area = single (-1) in let tk = single k in let tr = single kr in let tz = single krz in
  let l = { given; whole; area; k = tk; kr = tr; krz = tz } in
  let i = common (Layer l) gaps 0 base bare one other two three in
  ghost_ (
    item_def given 0; item_def whole 0; big_def tk 0 0; big_def tr 0 0; big_def tz 0 0;
    within_def given (-1) 100_000_000_000_000 1; within_def given (-1) 100_000_000_000_000 0;
    within_def whole (-1) 100_000_000_000_000 1; within_def whole (-1) 100_000_000_000_000 0;
    in_single (-1) 100_000_000_000_000 (-1) area; in_single (-1) 1_000_000 k tk; in_single (-1) 1_000_000 kr tr;
    in_single (-1) 1_000_000 krz tz;
    takes_table i 100_000_000_000_000 area; takes_table i 1_000_000 tk; takes_table i 1_000_000 tr; takes_table i 1_000_000 tz;
    takes_year i l 1 0; good_years_def i l 1 1; good_years_def i l 1 0; good_bodies_def i l 1; good_bodies_def i l 0;
    layer_extent_def 1 l 1; extents_def 1 l 1; extents_def 1 l 0; takes_layer i l; three_shares_def l 1 0;
    body_total_def i 1 Extent; body_total_def i 1 (Area (Kharif, 0)); body_total_def i 1 (Area (Rabi, 0)); body_total_def i 1 (Area (Zaid, 0));
    layer_total_def 1 l 1 Extent; layer_total_def 1 l 1 (Area (Kharif, 0)); layer_total_def 1 l 1 (Area (Rabi, 0)); layer_total_def 1 l 1 (Area (Zaid, 0)));
  i
