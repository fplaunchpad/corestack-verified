(* Laws of the figures of a body and of the refusals, in other words. *)
open Walk_spec
open Maps_spec
open Bodies_spec
open Body_laws

(* {1 Sums, row after row and without a division}  [i] pixels are left, and the last of them is before column [c] of row [r]. *)

type part = One | Ground | Sides_x | Sides_y
module Own = struct
  open Bigint
  (* A pixel lies between two edges in each direction. Their sum is twice its centre. *)
  let[@def] part (g : maps) (p : part) (r : int) (c : int) =
    match p with
    | One -> 1Z
    | Ground -> of_int (at g.areas r)
    | Sides_x -> let west = g.x0 + of_int c * g.dx in west + (west + g.dx)
    | Sides_y -> let north = g.y0 - of_int r * g.dy in north + (north - g.dy)
  let[@def] what (p : part) = match p with One -> Number | Ground -> Areas | Sides_x -> East | Sides_y -> North
end
let[@def] rec added (g : maps) (p : part) (a : int iarray) (b : int) (r : int) (c : int) (i : int) : Bigint.t =
  if 0 < i then
    let up = if c = 0 then r - 1 else r in let left = if c = 0 then g.cols - 1 else c - 1 in
    Bigint.add (added g p a b up left (i - 1)) (if at a (i - 1) = b then Own.part g p up left else 0Z)
  else 0Z
[@@decreases let i : int = i in if 0 < i then i else 0]
(* Over the whole map. *)
let[@def] all_added (g : maps) (b : bodies) (p : part) (k : int) : Bigint.t @ ghost = ghost_ (added g p b.numbers k g.rows 0 (Iarray.length b.numbers))

let rec (added_is @ total) (g : {g : maps | 1 <= g.cols && g.cols <= 50_000}) (p : part) (a : int iarray) (b : int) (r : {r : int | 0 <= r && r <= 50_000}) (c : {c : int | 0 <= c && c < g.cols})
    (i : {i : int | 0 <= i && i <= 2_500_000_000 && Forest.B.placed g.cols r c i}) : {u : unit | Bigint.equal (added g p a b r c i) (total g (Own.what p) a b i)} =
  ghost_ (added_def g p a b r c i; total_def g (Own.what p) a b i; Forest.B.placed_def g.cols r c i;
  if 0 < i then begin
    let up = if c = 0 then r - 1 else r in let left = if c = 0 then g.cols - 1 else c - 1 in
    Forest.B.placed_def g.cols up left (i - 1); Forest.place_of g.cols (i - 1) up left; Own.part_def g p up left; Own.what_def p; value_def g (Own.what p) (i - 1);
    added_is g p a b up left (i - 1) end
  else ())
[@@decreases let i : int = i in i]

(* {1 Each body of the list} *)

let[@def] rec nth (l : body list) (k : int) : body option = match l with [] -> None | r :: rest -> if k = 0 then Some r else if 0 < k then nth rest (k - 1) else None

module Fact = struct
  open Bigint
  (* [q] - 1/2 <= [n] / [d] < [q] + 1/2 *)
  let[@def] is_nearest (n : t) (d : t) (q : t) = (2Z * q - 1Z) * d <= 2Z * n && 2Z * n < (2Z * q + 1Z) * d
  let (nearest_is @ total) (n : t) (d : {d : t | 0Z < d}) : {u : unit | is_nearest n d (Real_spec.nearest n d)} =
    ghost_ (let q = Real_spec.nearest n d in is_nearest_def n d q; Real_spec.nearest_def n d;
    let v = 2Z * n + d in let e = 2Z * d in let _ = (let q = v / e in let r = modulo v e in let _ : {u : unit | v = q * e + r && 0Z <= r && r < e} = () in ()) in ())
  let[@def] body_right (g : maps) (pixels : t) (area : t) (x : t) (y : t) (r : body) =
    match r with
    | Body (p, f) ->
      of_int p = pixels && f.area = area && area <= 1_000_000_000_000_000Z && is_nearest (1_000_000_000Z * x) (2Z * pixels * g.unit_of) f.x && is_nearest (1_000_000_000Z * y) (2Z * pixels * g.unit_of) f.y
    | Too_large p -> of_int p = pixels && 1_000_000_000_000_000Z < area
    | Too_wide p -> of_int p = pixels
end

let rec (nth_is @ total) (g : maps) (a : int iarray) (b : int) (l : body list) (all : {n : int | listed g a b l n}) (k : {k : int | 0 <= k && k < long l}) :
    {u : unit | match nth l k with Some r -> body_is g a (b + k) r | None -> false} =
  ghost_ (listed_def g a b l all; nth_def l k; long_def l; match l with [] -> () | r :: rest -> if k = 0 then () else nth_is g a (b + 1) rest all (k - 1))

let (unit_above @ total) (g : {g : maps | Reach.steps_right g && Reach.in_range g && 1 <= g.cols}) : {u : unit | Bigint.( < ) 0Z g.unit_of} =
  Reach.steps_right_def g; Reach.in_range_def g

let (some_pixel @ total) (g : maps) (a : int iarray) (b : int) (n : int) (i : {i : int | 0 <= i && i < n && at a i = b}) : {u : unit | Bigint.( < ) 0Z (total g Number a b n)} =
  ghost_ (total_def g Number a b (i + 1); value_def g Number i; total_def g Number a b 0; total_grows g a b 0 i; total_grows g a b (i + 1) n)

let (figures_right @ total) (g : maps) (b : {b : bodies | accepted g b}) (k : {k : int | 0 <= k && k < long b.bodies}) :
    {u : unit | match nth b.bodies k with Some r -> Fact.body_right g (all_added g b One k) (all_added g b Ground k) (all_added g b Sides_x k) (all_added g b Sides_y k) r | None -> false} =
  ghost_ (open_ g b; found_right_def g b; fits_def g; Reach.pixels_def g; let n = Iarray.length b.numbers in let a = b.numbers in
    Forest.B.placed_def g.cols g.rows 0 n; unit_above g;
    all_added_def g b One k; all_added_def g b Ground k; all_added_def g b Sides_x k; all_added_def g b Sides_y k;
    added_is g One a k g.rows 0 n; added_is g Ground a k g.rows 0 n; added_is g Sides_x a k g.rows 0 n; added_is g Sides_y a k g.rows 0 n;
    Own.what_def One; Own.what_def Ground; Own.what_def Sides_x; Own.what_def Sides_y;
    let p = numbers_used g b k in numbered_is_wet g b p; wets g b p; some_pixel g a k n p;
    nth_is g a 0 b.bodies (before g b.first n) k;
    let t = total g Number a k n in let e = total g East a k n in let s = total g North a k n in
    Fact.nearest_is (Bigint.mul 1_000_000_000Z e) (Bigint.( * ) (Bigint.( * ) 2Z g.unit_of) t); Fact.nearest_is (Bigint.mul 1_000_000_000Z s) (Bigint.( * ) (Bigint.( * ) 2Z g.unit_of) t);
    match nth b.bodies k with
    | Some r -> body_is_def g a k r; Fact.body_right_def g t (total g Areas a k n) e s r; Figure.too_large_def (total g Areas a k n); Figure.most_def (); Figure.mean_def g e t; Figure.mean_def g s t
    | None -> ())

(* {1 Two degrees}  A body is refused as too wide exactly when two of its pixels have outer edges more than 2 degrees apart. *)

module Apart = struct
  open Bigint
  let[@def] apart (g : maps) (p : int) (q : int) =
    2Z * g.unit_of < (of_int (col g.cols q) + 1Z) * g.dx - of_int (col g.cols p) * g.dx || 2Z * g.unit_of < (of_int (row g.cols q) + 1Z) * g.dy - of_int (row g.cols p) * g.dy
end
let rec (between @ total) (g : maps) (axis : axis) (a : int iarray) (b : int) (n : int) (i : {i : int | 0 <= i && i < n && at a i = b}) :
    {u : unit | lowest g axis a b n <= place g axis i && place g axis i <= highest g axis a b n} =
  ghost_ (lowest_def g axis a b n; highest_def g axis a b n; if i = n - 1 then () else between g axis a b (n - 1) i)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (at_lowest @ total) (g : maps) (axis : axis) (a : int iarray) (b : int) (n : {n : int | lowest g axis a b n < 50_000}) :
    {i : int | 0 <= i && i < n && at a i = b && place g axis i = lowest g axis a b n} @ ghost =
  ghost_ (lowest_def g axis a b n; let i = n - 1 in if at a i = b && place g axis i = lowest g axis a b n then i else at_lowest g axis a b i)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (at_highest @ total) (g : maps) (axis : axis) (a : int iarray) (b : int) (n : {n : int | -1 < highest g axis a b n}) :
    {i : int | 0 <= i && i < n && at a i = b && place g axis i = highest g axis a b n} @ ghost =
  ghost_ (highest_def g axis a b n; let i = n - 1 in if at a i = b && place g axis i = highest g axis a b n then i else at_highest g axis a b i)
[@@decreases let n : int = n in if 0 < n then n else 0]

let (place_small @ total) (g : maps) (b : {b : bodies | accepted g b}) (i : {i : int | 0 <= at b.numbers i}) :
    {u : unit | 0 <= row g.cols i && row g.cols i < 50_000 && 0 <= col g.cols i && col g.cols i < 50_000 && 0 <= i && i < Iarray.length b.numbers} =
  ghost_ (number_is g b i; wets g b i; open_ g b; found_right_def g b; fits_def g; let n = Iarray.length b.map in Bodies.In_map.inside_def g n; Reach.pixels_def g; Bodies.In_map.row_in g n i)

let[@def] is_wide (r : body option) = match r with Some (Too_wide _) -> true | _ -> false
let (wide_when @ total) (g : maps) (b : {b : bodies | accepted g b}) (p : {p : int | 0 <= at b.numbers p}) (q : {q : int | at b.numbers q = at b.numbers p && Apart.apart g p q}) :
    {u : unit | is_wide (nth b.bodies (at b.numbers p))} =
  ghost_ (let k = at b.numbers p in let n = Iarray.length b.numbers in let a = b.numbers in
    place_small g b p; place_small g b q; no_more_numbers g b p; open_ g b; found_right_def g b; nth_is g a 0 b.bodies (before g b.first n) k; is_wide_def (nth b.bodies k); Apart.apart_def g p q;
    between g Right a k n p; between g Right a k n q; between g Down a k n p; between g Down a k n q;
    place_def g Right p; place_def g Right q; place_def g Down p; place_def g Down q; Reach.steps_right_def g;
    Figure.wider_def g g.dx (lowest g Right a k n) (highest g Right a k n); Figure.wider_def g g.dy (lowest g Down a k n) (highest g Down a k n);
    match nth b.bodies k with Some r -> body_is_def g a k r | None -> ())
type pair = { from_ : int; upto : int }
let (pair_when_wide @ total) (g : maps) (b : {b : bodies | accepted g b}) (k : {k : int | 0 <= k && k < long b.bodies && is_wide (nth b.bodies k)}) :
    {p : pair | at b.numbers p.from_ = k && at b.numbers p.upto = k && Apart.apart g p.from_ p.upto} @ ghost =
  ghost_ (let n = Iarray.length b.numbers in let a = b.numbers in
    let i = numbers_used g b k in place_small g b i; open_ g b; found_right_def g b; nth_is g a 0 b.bodies (before g b.first n) k; is_wide_def (nth b.bodies k);
    between g Right a k n i; between g Down a k n i; place_def g Right i; place_def g Down i;
    let l = at_lowest g Right a k n in let h = at_highest g Right a k n in let u = at_lowest g Down a k n in let d = at_highest g Down a k n in
    place_def g Right l; place_def g Right h; place_def g Down u; place_def g Down d; Apart.apart_def g l h; Apart.apart_def g u d;
    Figure.wider_def g g.dx (lowest g Right a k n) (highest g Right a k n); Figure.wider_def g g.dy (lowest g Down a k n) (highest g Down a k n);
    (match nth b.bodies k with Some r -> body_is_def g a k r | None -> ());
    if Figure.wider g g.dx (lowest g Right a k n) (highest g Right a k n) then { from_ = l; upto = h } else { from_ = u; upto = d })

(* {1 The centre is within the ranges of a position} *)

module Range = struct
  open Bigint
  let rec (sides @ total) (g : {g : maps | Reach.steps_right g && Reach.in_range g && Stdlib.( <= ) 1 g.cols && Stdlib.( <= ) g.cols 50_000 && Stdlib.( <= ) 1 g.rows})
      (a : int iarray) (b : int) (n : {n : int | Stdlib.( <= ) n 2_500_000_000 && Bodies.In_map.inside g n}) :
      {u : unit | -360Z * g.unit_of * total g Number a b n <= total g East a b n && total g East a b n <= 360Z * g.unit_of * total g Number a b n
        && -120Z * g.unit_of * total g Number a b n <= total g North a b n && total g North a b n <= 120Z * g.unit_of * total g Number a b n} =
    ghost_ (total_def g East a b n; total_def g North a b n; total_def g Number a b n;
    if Stdlib.( < ) 0 n then begin
      let i = Stdlib.( - ) n 1 in
      Bodies.In_map.inside_less g n i; sides g a b i; value_def g East i; value_def g North i; value_def g Number i; Reach.steps_right_def g; Reach.in_range_def g;
      Forest.place_is g.cols i; Forest.B.placed_def g.cols (row g.cols i) (col g.cols i) i; Bodies.In_map.inside_def g n;
      let r = of_int (row g.cols i) in let c = of_int (col g.cols i) in
      let _ : {u : unit | r + 1Z <= of_int g.rows} = (if Stdlib.( < ) (row g.cols i) g.rows then () else ()) in
      let _ : {u : unit | 0Z <= c * g.dx && (c + 1Z) * g.dx <= of_int g.cols * g.dx} = () in
      let _ : {u : unit | 0Z <= r * g.dy && (r + 1Z) * g.dy <= of_int g.rows * g.dy} = () in () end
    else ())
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
  let (rounded @ total) (n : t) (d : {d : t | 0Z < d}) (l : t) (q : {q : t | Fact.is_nearest n d q && ~-l * d <= n && n <= l * d}) : {u : unit | ~-l <= q && q <= l} =
    ghost_ (Fact.is_nearest_def n d q;
      if q < ~-l then (let _ : {u : unit | (2Z * q + 1Z) * d <= (~-(2Z * l) - 1Z) * d} = () in ())
      else if l < q then (let _ : {u : unit | (2Z * l + 1Z) * d <= (2Z * q - 1Z) * d} = () in ()) else ())
  let[@def] within (r : body option) = match r with
    | Some (Body (_, f)) -> -180_000_000_000Z <= f.x && f.x <= 180_000_000_000Z && -60_000_000_000Z <= f.y && f.y <= 60_000_000_000Z && 1Z <= f.area
    | _ -> true
end
let rec (ground @ total) (g : Bodies.good_maps) (a : int iarray) (b : int) (n : {n : int | n <= 2_500_000_000 && Bodies.In_map.inside g n}) :
    {u : unit | Bigint.( <= ) (total g Number a b n) (total g Areas a b n)} =
  ghost_ (total_def g Areas a b n; total_def g Number a b n;
  if 0 < n then begin
    let i = n - 1 in Bodies.In_map.inside_less g n i; ground g a b i; value_def g Areas i; value_def g Number i; Bodies.In_map.row_in g n i; Bodies.area_at g.areas g.rows (row g.cols i) end
  else ())
[@@decreases let n : int = n in if 0 < n then n else 0]
let (centre_within @ total) (g : maps) (b : {b : bodies | accepted g b}) (k : {k : int | 0 <= k && k < long b.bodies}) : {u : unit | Range.within (nth b.bodies k)} =
  ghost_ (let r = nth b.bodies k in Range.within_def r; open_ g b; found_right_def g b; fits_def g; Reach.pixels_def g; unit_above g;
    let n = Iarray.length b.numbers in let a = b.numbers in Bodies.In_map.inside_def g n; Range.sides g a k n; ground g a k n;
    let p = numbers_used g b k in numbered_is_wet g b p; wets g b p; some_pixel g a k n p; nth_is g a 0 b.bodies (before g b.first n) k;
    let t = total g Number a k n in let e = total g East a k n in let s = total g North a k n in let billion = 1_000_000_000Z in let d = Bigint.( * ) (Bigint.( * ) 2Z g.unit_of) t in
    match r with
    | Some (Body (_, f) as r) ->
      body_is_def g a k r; Figure.mean_def g e t; Figure.mean_def g s t; Fact.nearest_is (Bigint.mul billion e) d; Fact.nearest_is (Bigint.mul billion s) d;
      Range.rounded (Bigint.mul billion e) d 180_000_000_000Z f.x; Range.rounded (Bigint.mul billion s) d 60_000_000_000Z f.y
    | _ -> ())

(* {1 What is refused}  Each reason in other words, and in both directions. *)

module Wrong = struct
  open Bigint
  let[@def] rec areas_wrong (a : int iarray) (n : int) = Stdlib.( < ) 0 n && (let v = at a (Stdlib.( - ) n 1) in of_int v < 1Z || 2_000_000_000Z < of_int v || areas_wrong a (Stdlib.( - ) n 1))
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
  let[@def] rec other_size (n : t) (codes : string list) : bool @ ghost = ghost_ (match codes with [] -> false | s :: rest -> of_int (size s) < n || n < of_int (size s) || other_size n rest)
  (* The corner in the south-east is as far from the other as there are steps. *)
  let[@def] wrong (g : maps) (why : reason) : bool @ ghost =
    ghost_ (match why with
      | No_map -> (match g.codes with [] -> true | _ -> false)
      | Do_not_fit ->
        of_int g.rows < 1Z || of_int g.cols < 1Z || 50_000Z < of_int g.rows || 50_000Z < of_int g.cols || Stdlib.( <> ) (Iarray.length g.areas) g.rows
        || other_size (of_int g.cols * of_int g.rows) (g.inside :: g.codes)
      | Bad_step -> g.dx <= 0Z || g.dy <= 0Z
      | Grid_out_of_range ->
        let west = g.x0 in let north = g.y0 in let east = west + g.dx * of_int g.cols in let south = north - g.dy * of_int g.rows in let u = g.unit_of in
        west + 180Z * u < 0Z || 180Z * u - east < 0Z || 60Z * u - north < 0Z || south + 60Z * u < 0Z
      | Bad_pixel_area -> areas_wrong g.areas g.rows
      | Bad_least -> g.least < 1Z)
  let rec (areas_other @ total) (a : int iarray) (n : int) : {u : unit | Stdlib.( = ) (areas_wrong a n) (not (areas_right a n))} =
    ghost_ (areas_wrong_def a n; areas_right_def a n; if Stdlib.( < ) 0 n then areas_other a (Stdlib.( - ) n 1) else ())
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
  let rec (sizes_other @ total) (n : t) (codes : string list) : {u : unit | Stdlib.( = ) (other_size n codes) (not (all_have n codes))} =
    ghost_ (other_size_def n codes; all_have_def n codes; match codes with [] -> () | _ :: rest -> sizes_other n rest)
  let (unfold @ total) (g : maps) : {u : unit | Stdlib.( = ) (wrong g No_map) ((match g.codes with [] -> true | _ -> false)) && Stdlib.( = ) (wrong g Do_not_fit) (not (fits g)) && Stdlib.( = ) (wrong g Bad_step) (not (Reach.steps_right g))
      && Stdlib.( = ) (wrong g Grid_out_of_range) (not (Reach.in_range g)) && Stdlib.( = ) (wrong g Bad_pixel_area) (not (areas_right g.areas g.rows)) && Stdlib.( = ) (wrong g Bad_least) (not (Reach.least_right g))} =
    ghost_ (wrong_def g No_map; wrong_def g Do_not_fit; wrong_def g Bad_step; wrong_def g Grid_out_of_range; wrong_def g Bad_pixel_area; wrong_def g Bad_least;
      fits_def g; Reach.steps_right_def g; Reach.in_range_def g; Reach.least_right_def g; Reach.pixels_def g; areas_other g.areas g.rows;
      sizes_other (Reach.pixels g) g.codes; other_size_def (Reach.pixels g) (g.inside :: g.codes))
end
let (refused_is_wrong @ total) (g : maps) (why : {w : reason | right g (Refused w)}) : {u : unit | Wrong.wrong g why} =
  ghost_ (right_def g (Refused why); refused_def g; Wrong.unfold g)
let (accepted_is_right @ total) (g : maps) (b : {b : bodies | accepted g b}) (why : reason) : {u : unit | not (Wrong.wrong g why)} =
  ghost_ (open_ g b; refused_def g; Wrong.unfold g)
let (right_is_accepted @ total) (g : {g : maps | not (Wrong.wrong g No_map) && not (Wrong.wrong g Do_not_fit) && not (Wrong.wrong g Bad_step) && not (Wrong.wrong g Grid_out_of_range)
      && not (Wrong.wrong g Bad_pixel_area) && not (Wrong.wrong g Bad_least)}) (r : {r : answer | right g r}) : {u : unit | match r with Found b -> accepted g b | Refused _ -> false} =
  ghost_ (right_def g r; refused_def g; Wrong.unfold g; match r with Found b -> accepted_def g b | _ -> ())
(* The first reason in the order of section 9 is the one that is given: no reason before it holds. *)
let (first_refusal @ total) (g : maps) (why : {w : reason | right g (Refused w)}) :
    {u : unit | let no (r : reason) = not (Wrong.wrong g r) in
      match why with
      | No_map -> true | Do_not_fit -> no No_map | Bad_step -> no No_map && no Do_not_fit | Grid_out_of_range -> no No_map && no Do_not_fit && no Bad_step
      | Bad_pixel_area -> no No_map && no Do_not_fit && no Bad_step && no Grid_out_of_range
      | Bad_least -> no No_map && no Do_not_fit && no Bad_step && no Grid_out_of_range && no Bad_pixel_area} =
  ghost_ (right_def g (Refused why); refused_def g; Wrong.unfold g)
