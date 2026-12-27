(* The rule a second time. Every number of the results is described here in another way than in
   [Water_spec]. The proofs say that both descriptions agree for all accepted inputs, however many
   years, pixels, bodies and entries they have. What the two have in common is the reading of the rule and of the tables
   ([cell], [list_of], [line]). *)
open Values
open Water_spec
open Water_valid
open Water_laws
open Water_accept

(* {1 Descriptions} *)

(* The nearest whole number: the quotient, and one more when the remainder is a half or more. *)
let[@def] near (a : number) (b : number) : number =
  let q = Bigint.div a b in
  if more b (Bigint.mul 2Z (Bigint.sub a (Bigint.mul q b))) then q else Bigint.add q 1Z

(* In how many seasons a class has water, or -1 without data. Water stays from kharif on. *)
let[@def] depth (c : int) =
  if c < 1 || 13 < c then -1 else if 2 <= c && c <= 4 then c - 1 else 0

(* The most seasons of any of the first [n] years. *)
let[@def] rec deepest (x : pixels) (p : int) (n : int) =
  if 0 < n then
    let d = depth (cell x.classes (n - 1) p) in
    let r = deepest x p (n - 1) in
    if r < d then d else r
  else -1
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] depth_of (n : int) (x : pixels) (t : total) (p : int) =
  match t with Area (_, y) -> depth (cell x.classes y p) | Extent -> deepest x p n

(* The seasons that a pixel needs to be in the total. *)
let[@def] needs (t : total) = match t with
  | Area (Kharif, _) -> 1 | Area (Rabi, _) -> 2 | Area (Zaid, _) -> 3 | Extent -> 1

(* Pixels with data, pixels without, and the area in the total. *)
type tally = { seen : number; unseen : number; land_ : number }

let[@def] rec tally (n : int) (x : pixels) (b : int) (h : place) (t : total) (k : int) : tally =
  if 0 < k then
    let r = tally n x b h t (k - 1) in
    if item x.body (k - 1) = b && (match h with Everywhere -> true | Held w -> item x.holder (k - 1) = w) then
      let d = depth_of n x t (k - 1) in
      { seen = (if 0 <= d then Bigint.add r.seen 1Z else r.seen);
        unseen = (if 0 <= d then r.unseen else Bigint.add r.unseen 1Z);
        land_ = (if needs t <= d then Bigint.add r.land_ (Bigint.of_int (item x.ground (k - 1))) else r.land_) }
    else r
  else { seen = 0Z; unseen = 0Z; land_ = 0Z }
[@@decreases let k : int = k in if 0 < k then k else 0]

(* The newest of the first [n] years with an area and a share, or -1. *)
let[@def] rec newest (l : layer) (b : int) (n : int) =
  if 0 < n then
    if cell l.area (n - 1) (b - 1) <= 0 || cell l.k (n - 1) (b - 1) <= 0 then newest l b (n - 1) else n - 1
  else -1
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] extent_again (n : int) (l : layer) (b : int) : number =
  let y = newest l b n in
  if 1 <= item l.given (b - 1) then Bigint.of_int (item l.given (b - 1))
  else if 0 <= y then near (Bigint.mul 1_000_000Z (Bigint.of_int (cell l.area y (b - 1)))) (Bigint.of_int (cell l.k y (b - 1)))
  else if 1 <= item l.whole (b - 1) then Bigint.of_int (item l.whole (b - 1))
  else (-1Z)

(* A total of body [b]. *)
let[@def] body_again (i : input) (b : int) (t : total) : number =
  match i.source with
  | Pixels x ->
    let r = tally i.years x b Everywhere t (Iarray.length x.body) in
    let gap = match t with Extent -> false | Area _ -> i.gaps = 1 && more r.unseen 0Z in
    if gap || not (more r.seen 0Z) then (-1Z) else r.land_
  | Layer l ->
    let e = extent_again i.years l b in
    match t with
    | Extent -> e
    | Area (s, y) ->
      let k = cell l.k y (b - 1) in let kr = cell l.kr y (b - 1) in let krz = cell l.krz y (b - 1) in
      if k < 0 || kr < 0 || krz < 0 || more 0Z e then (-1Z)
      else near (Bigint.mul (Bigint.of_int (match s with Kharif -> k | Rabi -> kr | Zaid -> krz)) e) 1_000_000Z

(* A share, or -1 when there is no part or nothing to compare it with. *)
let[@def] percent (v : number) (whole : number) : number =
  if more 0Z v || not (more whole 0Z) then (-1Z) else near (Bigint.mul v 1_000_000Z) whole

(* One class for each limit that is reached. *)
let[@def] class_again (e : number) =
  if more 0Z e then -1
  else (if more e 4_999_999Z then 1 else 0) + (if more e 9_999_999Z then 1 else 0) + (if more e 49_999_999Z then 1 else 0)

(* How often a watershed is among the first [e] entries. *)
let[@def] rec entries (l : int iarray) (w : int) (e : int) : number =
  if 0 < e then (if item l (e - 1) = w then Bigint.add 1Z (entries l w (e - 1)) else entries l w (e - 1)) else 0Z
[@@decreases let e : int = e in if 0 < e then e else 0]

(* What they give to it: each the quotient, and one of what the division leaves to each of the
   first entries of the list. *)
let[@def] rec dealt (l : int iarray) (v : number) (w : int) (e : int) : number =
  if 0 < e then
    let m = Bigint.of_int (Iarray.length l) in
    if item l (e - 1) = w then
      Bigint.add (dealt l v w (e - 1))
        (if more (Bigint.modulo v m) (Bigint.of_int (e - 1)) then Bigint.add (Bigint.div v m) 1Z else Bigint.div v m)
    else dealt l v w (e - 1)
  else 0Z
[@@decreases let e : int = e in if 0 < e then e else 0]

(* Body [b] is one of those of watershed [w]: the watershed is in the list. The left-over also has
   the bodies with a pixel in 0, when each place gets its own pixels. *)
let[@def] touches (i : input) (b : int) (w : int) =
  match list_of i b with
  | None -> false
  | Some l ->
    more (entries l w (Iarray.length l)) 0Z
    || (match i.source with
        | Layer _ -> false
        | Pixels x ->
          let r = tally i.years x b (Held 0) Extent (Iarray.length x.body) in
          w = 0 && i.split = 1 && more (Bigint.add r.seen r.unseen) 0Z)

let[@def] part_again (i : input) (b : int) (w : int) (t : total) (v : number) : number =
  match i.source with
  | Pixels x when i.split <> 0 -> let r = tally i.years x b (Held w) t (Iarray.length x.body) in r.land_
  | _ -> (match list_of i b with None -> 0Z | Some l -> dealt l v w (Iarray.length l))

(* The bodies of a watershed, those without the total, and the parts of the others. *)
type together = { bodies_ : number; without : number; parts_ : number }

let[@def] rec together (i : input) (w : int) (t : total) (b : int) : together =
  if b <= Iarray.length i.lists then
    let r = together i w t (b + 1) in
    if touches i b w then
      let v = body_again i b t in
      if more 0Z v then { r with bodies_ = Bigint.add r.bodies_ 1Z; without = Bigint.add r.without 1Z }
      else { r with bodies_ = Bigint.add r.bodies_ 1Z; parts_ = Bigint.add r.parts_ (part_again i b w t v) }
    else r
  else { bodies_ = 0Z; without = 0Z; parts_ = 0Z }
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then Bigint.sub (Bigint.of_int (n + 1)) (Bigint.of_int b) else 0Z]

(* A total of watershed [w], or of the left-over. *)
let[@def] shed_again (i : input) (w : int) (t : total) : number =
  let r = together i w t 1 in
  if more r.without 0Z then (-1Z)
  else if more r.bodies_ 0Z then r.parts_
  else if w = 0 || i.bare <> 0 then 0Z
  else (-1Z)

let[@def] three_lands (one : int) (two : int) (three : int) : number =
  if one < 0 || two < 0 || three < 0 then (-1Z)
  else Bigint.add (Bigint.add (Bigint.of_int three) (Bigint.of_int two)) (Bigint.of_int one)

let[@def] land_again (c : cropped) (w : int) (s : season) (y : int) : number =
  match s with
  | Kharif -> three_lands (cell c.only_kharif y (w - 1)) (cell c.double y (w - 1)) (cell c.triple y (w - 1))
  | Rabi -> three_lands (cell c.only_other y (w - 1)) (cell c.double y (w - 1)) (cell c.triple y (w - 1))
  | Zaid -> Bigint.of_int (cell c.triple y (w - 1))

(* What a year gives to a figure, or a number below 0. *)
let[@def] of_year (i : input) (w : int) (f : figure) (y : int) : number =
  match f with
  | Mean_area s -> shed_again i w (Area (s, y))
  | Per_crops s -> percent (shed_again i w (Area (s, y))) (land_again i.cropped w s y)
  | Water s -> percent (shed_again i w (Area (s, y))) (shed_again i w (if i.base <> 0 then Extent else Area (Kharif, y)))

(* The years that count and what they give together. *)
type over_years = { years_ : number; sum_ : number }

let[@def] rec over_years (i : input) (w : int) (f : figure) (y : int) : over_years =
  if 0 < y then
    let r = over_years i w f (y - 1) in
    let v = of_year i w f (y - 1) in
    if more 0Z v then r else { years_ = Bigint.add 1Z r.years_; sum_ = Bigint.add v r.sum_ }
  else { years_ = 0Z; sum_ = 0Z }
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] mean_again (i : input) (w : int) (f : figure) : number =
  let r = over_years i w f i.years in
  if more r.years_ 0Z then near r.sum_ r.years_ else (-1Z)

let[@def] ratio_again (i : input) (w : int) : number =
  let kharif = over_years i w (Mean_area Kharif) i.years in
  let rabi = over_years i w (Mean_area Rabi) i.years in
  if more kharif.sum_ 0Z then near (Bigint.mul rabi.sum_ 10_000Z) kharif.sum_ else (-1Z)

(* {1 Both agree: a body} *)

let (near_is @ total) (a : number) (b : {b : number | more b 0Z}) : {u : unit | near a b === rounded a b} =
  near_def a b; rounded_def a b;
  quotient (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b) (near a b)

let (percent_is @ total) (v : number) (whole : number) : {u : unit | percent v whole === share v whole} =
  percent_def v whole; share_def v whole;
  if more whole 0Z then near_is (Bigint.mul v 1_000_000Z) whole else ()

let (class_is @ total) (e : number) : {u : unit | class_again e = size_class e} =
  class_again_def e; size_class_def e

let (depth_is @ total) (c : int) :
    {u : unit | has_data c = (0 <= depth c) && wet Kharif c = (1 <= depth c) && wet Rabi c = (2 <= depth c)
      && wet Zaid c = (3 <= depth c) && -1 <= depth c} =
  depth_def c; has_data_def c; wet_def Kharif c; wet_def Rabi c; wet_def Zaid c

let rec (deepest_is @ total) (x : pixels) (p : int) (n : count) :
    {u : unit | ever_seen x p n = (0 <= deepest x p n) && ever_wet x p n = (1 <= deepest x p n)} =
  deepest_def x p n; ever_seen_def x p n; ever_wet_def x p n;
  if n = 0 then () else begin deepest_is x p (n - 1); depth_is (cell x.classes (n - 1) p) end
[@@decreases let n : int = n in n]

(* With data in the year of the total, or in any year for the extent. *)
let[@def transparent] asks (t : total) = match t with Area (_, y) -> Seen y | Extent -> Ever_seen

let (depth_of_is @ total) (n : count) (x : pixels) (t : total) (p : int) :
    {u : unit | counts n x t p = (needs t <= depth_of n x t p) && holds n x (asks t) p = (0 <= depth_of n x t p)} =
  depth_of_def n x t p; needs_def t; counts_def n x t p; holds_def n x (asks t) p; deepest_is x p n;
  match t with Extent -> () | Area (_, y) -> depth_is (cell x.classes y p)

let rec (tally_is @ total) (n : count) (x : pixels) (b : int) (h : place) (t : total) (k : count) :
    {u : unit | (tally n x b h t k).land_ === sum n x b h t k
      && not (more 0Z (tally n x b h t k).seen) && not (more 0Z (tally n x b h t k).unseen)} =
  tally_def n x b h t k; sum_def n x b h t k;
  if k = 0 then () else begin tally_is n x b h t (k - 1); depth_of_is n x t (k - 1); lies_def x h (k - 1) end
[@@decreases let k : int = k in k]

let rec (tally_seen @ total) (n : count) (x : pixels) (b : int) (t : total) (k : count) :
    {u : unit | some n x b (asks t) k = more (tally n x b Everywhere t k).seen 0Z} =
  tally_def n x b Everywhere t k; some_def n x b (asks t) k;
  if k = 0 then () else begin tally_seen n x b t (k - 1); tally_is n x b Everywhere t (k - 1); depth_of_is n x t (k - 1) end
[@@decreases let k : int = k in k]

let rec (tally_unseen @ total) (n : count) (x : pixels) (b : int) (s : season) (y : int) (k : count) :
    {u : unit | some n x b (Unseen y) k = more (tally n x b Everywhere (Area (s, y)) k).unseen 0Z
      && some n x b Exists k = more (Bigint.add (tally n x b Everywhere (Area (s, y)) k).seen (tally n x b Everywhere (Area (s, y)) k).unseen) 0Z} =
  let t = Area (s, y) in
  tally_def n x b Everywhere t k; some_def n x b (Unseen y) k; some_def n x b Exists k;
  if k = 0 then () else begin
    tally_unseen n x b s y (k - 1); tally_is n x b Everywhere t (k - 1); depth_of_def n x t (k - 1);
    holds_def n x (Unseen y) (k - 1); holds_def n x Exists (k - 1); depth_is (cell x.classes y (k - 1))
  end
[@@decreases let k : int = k in k]

let rec (tally_held @ total) (n : count) (x : pixels) (b : int) (w : int) (t : total) (k : count) :
    {u : unit | some n x b (Lies w) k = more (Bigint.add (tally n x b (Held w) t k).seen (tally n x b (Held w) t k).unseen) 0Z} =
  tally_def n x b (Held w) t k; some_def n x b (Lies w) k;
  if k = 0 then () else begin
    tally_held n x b w t (k - 1); tally_is n x b (Held w) t (k - 1); holds_def n x (Lies w) (k - 1)
  end
[@@decreases let k : int = k in k]

let rec (newest_is @ total) (l : layer) (b : int) (n : count) :
    {u : unit | newest l b n < n && -1 <= newest l b n && recovered l b n ===
      (if 0 <= newest l b n then share (big l.area (newest l b n) (b - 1)) (big l.k (newest l b n) (b - 1))
       else if 0 < item l.whole (b - 1) then Bigint.of_int (item l.whole (b - 1)) else (-1Z))
      && (newest l b n = -1 || (0 < cell l.area (newest l b n) (b - 1) && 0 < cell l.k (newest l b n) (b - 1)))} =
  newest_def l b n; recovered_def l b n;
  if n = 0 then () else newest_is l b (n - 1)
[@@decreases let n : int = n in n]

let (extent_is @ total) (n : count) (l : layer) (b : int) : {u : unit | extent_again n l b === layer_extent n l b} =
  extent_again_def n l b; layer_extent_def n l b; newest_is l b n;
  let y = newest l b n in
  let a = big l.area y (b - 1) in let k = big l.k y (b - 1) in
  big_def l.area y (b - 1); big_def l.k y (b - 1);
  if 0 <= y then begin share_def a k; near_is (Bigint.mul 1_000_000Z a) k end else ()

(* The shares of a layer are missing or not below 0. *)
let[@def transparent] shares_there (l : layer) (b : int) (y : int) =
  -1 <= cell l.k y (b - 1) && -1 <= cell l.kr y (b - 1) && -1 <= cell l.krz y (b - 1)

let (extent_sign @ total) (n : count) (l : layer) (b : int) :
    {u : unit | gone (extent_again n l b) = more 0Z (extent_again n l b)} =
  extent_again_def n l b; newest_is l b n;
  let y = newest l b n in
  if 0 <= y then begin
    let a = Bigint.mul 1_000_000Z (Bigint.of_int (cell l.area y (b - 1))) in
    let k = Bigint.of_int (cell l.k y (b - 1)) in
    near_is a k; nearest a k
  end else ()

let (layer_is @ total) (i : {i : input | 0 <= i.years}) (l : {l : layer | i.source === Layer l}) (b : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> shares_there l b y}) :
    {u : unit | body_again i b t === layer_total i.years l b t} =
  body_again_def i b t; layer_total_def i.years l b t; extent_is i.years l b; extent_sign i.years l b;
  match t with
  | Extent -> ()
  | Area (s, y) ->
    three_shares_def l b y; big_def l.k y (b - 1); big_def l.kr y (b - 1); big_def l.krz y (b - 1);
    let e = layer_extent i.years l b in
    (match s with
     | Kharif -> near_is (Bigint.mul (big l.k y (b - 1)) e) 1_000_000Z
     | Rabi -> near_is (Bigint.mul (big l.kr y (b - 1)) e) 1_000_000Z
     | Zaid -> near_is (Bigint.mul (big l.krz y (b - 1)) e) 1_000_000Z)

(* Every total of every body, for any accepted input. *)
let (body_is @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | body_again i b t === body_total i b t} =
  arguments_ok i; body_total_def i b t;
  match i.source with
  | Layer l -> (match t with Extent -> () | Area (_, y) -> layer_ok i l b y); layer_is i l b t
  | Pixels x ->
    let n : count = i.years in let k : count = Iarray.length x.body in
    body_again_def i b t; pixel_total_def i x b t; missing_def i x b t; size_def x;
    tally_is n x b Everywhere t k; tally_seen n x b t k;
    accepted_def i; all_have i x 1 b;
    (match t with Extent -> () | Area (s, y) -> tally_unseen n x b s y k)

let (no_body_below @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | gone (body_again i b t) = more 0Z (body_again i b t)} =
  arguments_ok i; body_is i b t; body_again_def i b t;
  match i.source with
  | Layer l ->
    extent_sign i.years l b;
    (match t with Extent -> () | Area (s, y) ->
      layer_ok i l b y;
      let e = extent_again i.years l b in
      let k = Bigint.of_int (match s with Kharif -> cell l.k y (b - 1) | Rabi -> cell l.kr y (b - 1) | Zaid -> cell l.krz y (b - 1)) in
      if more 0Z e || more 0Z k then () else begin near_is (Bigint.mul k e) 1_000_000Z; nearest (Bigint.mul k e) 1_000_000Z end)
  | Pixels x ->
    accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
    let k : count = Iarray.length x.body in
    tally_is i.years x b Everywhere t k;
    (match t with
     | Extent -> seasons_nest i.years x b Everywhere 0 k
     | Area (Kharif, y) -> seasons_nest i.years x b Everywhere y k
     | Area (Rabi, y) -> seasons_nest i.years x b Everywhere y k
     | Area (Zaid, y) -> seasons_nest i.years x b Everywhere y k)

(* {1 Both agree: a watershed} *)

let rec (entries_are @ total) (l : int iarray) (w : int) (e : count) :
    {u : unit | listed l w e = more (entries l w e) 0Z && not (more 0Z (entries l w e))} =
  entries_def l w e; listed_def l w e;
  if e = 0 then () else entries_are l w (e - 1)
[@@decreases let e : int = e in e]

let rec (dealt_is @ total) (l : {l : int iarray | 1 <= Iarray.length l && Iarray.length l <= 100}) (v : number) (w : int)
    (e : {e : int | 0 <= e && e <= Iarray.length l}) : {u : unit | dealt l v w e === equal_parts l v w e} =
  dealt_def l v w e; equal_parts_def l v w e;
  if e = 0 then () else begin dealt_is l v w (e - 1); one_part v (Iarray.length l) (e - 1) end
[@@decreases let e : int = e in e]

type here = {b : int | 1 <= b}

let (touches_is @ total) (i : {i : input | accepted i}) (b : {b : here | b <= Iarray.length i.lists})
    (w : {w : int | 0 <= w}) : {u : unit | touches i b w = has_part i b w} =
  touches_def i b w; has_part_def i b w; arguments_ok i;
  let l = list_ok i b in
  entries_are l w (Iarray.length l);
  match i.source with
  | Layer _ -> ()
  | Pixels x ->
    size_def x;
    let k : count = Iarray.length x.body in
    tally_held i.years x b 0 Extent k;
    if w <> 0 && some i.years x b (Lies w) k then begin
      let p = which i.years x b (Lies w) k in
      holds_def i.years x (Lies w) p; pixel_ok i x p
    end else ()

let (part_is @ total) (i : {i : input | accepted i}) (b : {b : here | b <= Iarray.length i.lists})
    (w : int) (t : total) (v : number) : {u : unit | part_again i b w t v === part i b w t v} =
  part_again_def i b w t v; part_def i b w t v; arguments_ok i;
  let l = list_ok i b in
  dealt_is l v w (Iarray.length l);
  match i.source with
  | Layer _ -> ()
  | Pixels x -> size_def x; tally_is i.years x b (Held w) t (Iarray.length x.body)

let rec (together_is @ total) (i : {i : input | accepted i}) (w : {w : int | 0 <= w})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (b : {b : here | b <= Iarray.length i.lists + 1}) :
    {u : unit | (let r = together i w t b in let l = all_bodies i b in
      any_part i w l b = more r.bodies_ 0Z && any_missing i w t l b = more r.without 0Z
      && not (more 0Z r.bodies_) && not (more 0Z r.without)
      && (any_missing i w t l b || add_parts i w t l b === r.parts_)
      && (any_part i w l b || r.parts_ === 0Z))} =
  let l = all_bodies i b in
  together_def i w t b; all_bodies_def i b; any_part_def i w l b; any_missing_def i w t l b; add_parts_def i w t l b;
  if b <= Iarray.length i.lists then begin
    together_is i w t (b + 1); touches_is i b w; look_body i b t; body_is i b t; no_body_below i b t;
    part_is i b w t (body_total i b t)
  end else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

(* Every total of every watershed and of the left-over. *)
let (shed_is @ total) (i : {i : input | accepted i}) (w : {w : int | 0 <= w})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | shed_again i w t === shed_total i (all_bodies i 1) w t} =
  let l = all_bodies i 1 in
  shed_again_def i w t; shed_total_def i l w t; together_is i w t 1; arguments_ok i

let rec (dealt_sign @ total) (l : {l : int iarray | 1 <= Iarray.length l}) (v : {v : number | not (more 0Z v)}) (w : int)
    (e : count) : {u : unit | not (more 0Z (dealt l v w e))} =
  dealt_def l v w e;
  if e = 0 then () else dealt_sign l v w (e - 1)
[@@decreases let e : int = e in e]

let (part_sign @ total) (i : {i : input | accepted i}) (b : {b : here | b <= Iarray.length i.lists}) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (v : {v : number | not (more 0Z v)}) : {u : unit | not (more 0Z (part_again i b w t v))} =
  part_again_def i b w t v; arguments_ok i;
  let l = list_ok i b in
  dealt_sign l v w (Iarray.length l);
  match i.source with
  | Layer _ -> ()
  | Pixels x ->
    accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
    let k : count = Iarray.length x.body in
    tally_is i.years x b (Held w) t k;
    (match t with
     | Extent -> seasons_nest i.years x b (Held w) 0 k
     | Area (Kharif, y) -> seasons_nest i.years x b (Held w) y k
     | Area (Rabi, y) -> seasons_nest i.years x b (Held w) y k
     | Area (Zaid, y) -> seasons_nest i.years x b (Held w) y k)

let rec (together_sign @ total) (i : {i : input | accepted i}) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (b : {b : here | b <= Iarray.length i.lists + 1}) : {u : unit | not (more 0Z (together i w t b).parts_)} =
  together_def i w t b;
  if b <= Iarray.length i.lists then begin
    together_sign i w t (b + 1);
    let v = body_again i b t in
    if more 0Z v then () else part_sign i b w t v
  end else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

let (shed_sign @ total) (i : {i : input | accepted i}) (w : {w : int | 0 <= w})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | gone (shed_again i w t) = more 0Z (shed_again i w t)} =
  shed_again_def i w t; together_sign i w t 1

(* {1 Both agree: the figures} *)

let (percent_sign @ total) (v : number) (whole : number) : {u : unit | gone (percent v whole) = more 0Z (percent v whole)} =
  percent_def v whole;
  if more 0Z v || not (more whole 0Z) then () else begin
    near_is (Bigint.mul v 1_000_000Z) whole; nearest (Bigint.mul v 1_000_000Z) whole
  end

let (land_is @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (s : season)
    (y : {y : int | 0 <= y && y < i.years}) : {u : unit | land_again i.cropped w s y === crops i.cropped w s y} =
  let c = i.cropped in
  land_again_def c w s y; crops_def c w s y; crops_ok i w y;
  three_lands_def (cell c.only_kharif y (w - 1)) (cell c.double y (w - 1)) (cell c.triple y (w - 1));
  three_lands_def (cell c.only_other y (w - 1)) (cell c.double y (w - 1)) (cell c.triple y (w - 1))

let (year_is @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (f : figure)
    (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | of_year i w f y === value i w (shed_areas i (all_bodies i 1) w) f y && gone (of_year i w f y) = more 0Z (of_year i w f y)} =
  let l = all_bodies i 1 in
  let a = shed_areas i l w in
  of_year_def i w f y; value_def i w a f y; arguments_ok i;
  let (total_is @ total) (t : {t : total | match t with Extent -> true | Area (_, z) -> z = y}) :
      {u : unit | shed_again i w t === look a t && gone (shed_again i w t) = more 0Z (shed_again i w t)} =
    shed_is i w t; shed_sign i w t; look_shed i l w t in
  look_def a Extent;
  match f with
  | Mean_area s -> total_is (Area (s, y))
  | Per_crops s ->
    let v = shed_again i w (Area (s, y)) in let q = land_again i.cropped w s y in
    total_is (Area (s, y)); land_is i w s y; percent_is v q; percent_sign v q
  | Water s ->
    let v = shed_again i w (Area (s, y)) in
    let q = shed_again i w (if i.base <> 0 then Extent else Area (Kharif, y)) in
    total_is (Area (s, y)); total_is Extent; total_is (Area (Kharif, y)); percent_is v q; percent_sign v q

let rec (over_years_is @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (f : figure)
    (y : {y : int | 0 <= y && y <= i.years}) :
    {u : unit | (let r = over_years i w f y in let a = shed_areas i (all_bodies i 1) w in
      r.years_ === number_of i w a f y && r.sum_ === sum_of i w a f y)} =
  let a = shed_areas i (all_bodies i 1) w in
  over_years_def i w f y; number_of_def i w a f y; sum_of_def i w a f y;
  if y = 0 then () else begin over_years_is i w f (y - 1); year_is i w f (y - 1) end
[@@decreases let y : int = y in y]

let (mean_is @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (f : figure) :
    {u : unit | mean_again i w f === mean i w (shed_areas i (all_bodies i 1) w) f} =
  let a = shed_areas i (all_bodies i 1) w in
  arguments_ok i; mean_again_def i w f; mean_def i w a f; over_years_is i w f i.years;
  let r = over_years i w f i.years in
  if more r.years_ 0Z then near_is r.sum_ r.years_ else ()

let (ratio_is @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) :
    {u : unit | ratio_again i w === ratio i w (shed_areas i (all_bodies i 1) w)} =
  let a = shed_areas i (all_bodies i 1) w in
  arguments_ok i; ratio_again_def i w; ratio_def i w a;
  over_years_is i w (Mean_area Kharif) i.years; over_years_is i w (Mean_area Rabi) i.years;
  let kharif = over_years i w (Mean_area Kharif) i.years in
  let rabi = over_years i w (Mean_area Rabi) i.years in
  if more kharif.sum_ 0Z then near_is (Bigint.mul rabi.sum_ 10_000Z) kharif.sum_ else ()
