(* Laws of the results: what holds between the areas and figures of an accepted input. *)
open Values
open Water_spec
open Water_valid
open Water_laws
open Water_accept

type count = {k : int | 0 <= k}

(* {1 Rounding} *)

let (grows @ total) (a : number) (c : {c : number | not (more a c)}) (b : {b : number | more b 0Z}) :
    {u : unit | not (more (rounded a b) (rounded c b))} =
  nearest a b; nearest c b;
  if more (rounded a b) (rounded c b) then () else ()

(* A quotient between two whole numbers stays between them. *)
let (stays @ total) (low : number) (high : number) (a : number)
    (b : {b : number | more b 0Z && not (more (Bigint.mul low b) a) && not (more a (Bigint.mul high b))}) :
    {u : unit | not (more low (rounded a b)) && not (more (rounded a b) high)} =
  nearest a b;
  if more low (rounded a b) then () else if more (rounded a b) high then () else ()

(* {1 Missing data} *)

(* A class of water is data. *)
let (water_is_data @ total) (s : season) (c : {c : int | wet s c}) : {u : unit | has_data c && wet Kharif c} =
  wet_def s c; wet_def Kharif c; has_data_def c

let rec (seen_once @ total) (x : pixels) (p : int) (n : int)
    (y : {y : int | 0 <= y && y < n && has_data (cell x.classes y p)}) : {u : unit | ever_seen x p n} =
  ever_seen_def x p n;
  if y = n - 1 then () else seen_once x p (n - 1) y
[@@decreases let n : int = n in if 0 < n then n else 0]

let (seen_in_a_year @ total) (n : int) (x : pixels) (b : int) (y : {y : int | 0 <= y && y < n})
    (k : {k : int | some n x b (Seen y) k}) : {u : unit | some n x b Ever_seen k} =
  let p = which n x b (Seen y) k in
  holds_def n x (Seen y) p; holds_def n x Ever_seen p; seen_once x p n y; one_is_some n x b Ever_seen k p

(* A year that is there with [gaps] = 1, where all pixels need data, is there with 0. *)
let (all_is_some @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (y : {y : int | not (some i.years x b (Unseen y) (size x))}) :
    {u : unit | some i.years x b (Seen y) (size x)} =
  let p = a_pixel i x b in
  holds_def i.years x (Unseen y) p; holds_def i.years x (Seen y) p;
  if has_data (cell x.classes y p) then one_is_some i.years x b (Seen y) (size x) p
  else one_is_some i.years x b (Unseen y) (size x) p

(* What a year without data hides is no water that anyone saw: the sum is 0. *)
let rec (unseen_is_dry @ total) (n : int) (x : pixels) (b : int) (h : place) (s : season) (y : int)
    (k : {k : count | not (some n x b (Seen y) k)}) : {u : unit | sum n x b h (Area (s, y)) k === 0Z} =
  sum_def n x b h (Area (s, y)) k; some_def n x b (Seen y) k;
  if k = 0 then () else begin
    holds_def n x (Seen y) (k - 1); counts_def n x (Area (s, y)) (k - 1);
    let c = cell x.classes y (k - 1) in
    if wet s c then water_is_data s c else ();
    unseen_is_dry n x b h s y (k - 1)
  end
[@@decreases let k : int = k in k]

(* {1 Zaid, rabi, kharif, extent}  All three seasons are missing, or each is at most the next,
   and kharif at most the extent, which is then there. *)

let[@def transparent] nested (z : number) (r : number) (k : number) (e : number) =
  (gone z && gone r && gone k)
  || (not (more 0Z z) && not (more z r) && not (more r k) && not (more k e))

let (body_pixels @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | nested (pixel_total i x b (Area (Zaid, y))) (pixel_total i x b (Area (Rabi, y)))
      (pixel_total i x b (Area (Kharif, y))) (pixel_total i x b Extent)} =
  pixel_total_def i x b (Area (Zaid, y)); pixel_total_def i x b (Area (Rabi, y));
  pixel_total_def i x b (Area (Kharif, y)); pixel_total_def i x b Extent;
  missing_def i x b (Area (Zaid, y)); missing_def i x b (Area (Rabi, y));
  missing_def i x b (Area (Kharif, y)); missing_def i x b Extent;
  accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
  if missing i x b (Area (Kharif, y)) then () else begin
    if i.gaps = 0 then () else all_is_some i x b y;
    seen_in_a_year i.years x b y (size x);
    seasons_nest i.years x b Everywhere y (size x)
  end

(* A recovered extent is missing or not negative. *)
let rec (recovered_positive @ total) (i : {i : input | accepted i}) (l : {l : layer | i.source === Layer l})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (y : {y : int | 0 <= y && y <= i.years}) :
    {u : unit | gone (recovered l b y) || not (more 0Z (recovered l b y))} =
  recovered_def l b y;
  if 0 < y then begin
    if 0 < cell l.area (y - 1) (b - 1) && 0 < cell l.k (y - 1) (b - 1) then begin
      let a = big l.area (y - 1) (b - 1) in
      let k = big l.k (y - 1) (b - 1) in
      big_def l.area (y - 1) (b - 1); big_def l.k (y - 1) (b - 1);
      share_def a k; nearest (Bigint.mul 1_000_000Z a) k;
      if more 0Z (share a k) then () else ()
    end else recovered_positive i l b (y - 1)
  end else ()
[@@decreases let y : int = y in y]

let (body_layer @ total) (i : {i : input | accepted i}) (l : {l : layer | i.source === Layer l})
    (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | nested (layer_total i.years l b (Area (Zaid, y))) (layer_total i.years l b (Area (Rabi, y)))
      (layer_total i.years l b (Area (Kharif, y))) (layer_total i.years l b Extent)} =
  let n = i.years in
  layer_ok i l b y;
  layer_total_def n l b (Area (Zaid, y)); layer_total_def n l b (Area (Rabi, y));
  layer_total_def n l b (Area (Kharif, y)); layer_total_def n l b Extent; three_shares_def l b y;
  big_def l.k y (b - 1); big_def l.kr y (b - 1); big_def l.krz y (b - 1);
  let e = layer_extent n l b in
  layer_extent_def n l b; recovered_positive i l b n;
  if three_shares l b y && not (gone e) then begin
    let z = big l.krz y (b - 1) in let r = big l.kr y (b - 1) in let k = big l.k y (b - 1) in
    let (less @ total) (p : number) (q : {q : number | not (more p q)}) :
        {u : unit | not (more (Bigint.mul e p) (Bigint.mul e q))} = () in
    less 0Z z; less z r; less r k; less k 1_000_000Z;
    grows (Bigint.mul e z) (Bigint.mul e r) 1_000_000Z; grows (Bigint.mul e r) (Bigint.mul e k) 1_000_000Z;
    stays 0Z e (Bigint.mul e z) 1_000_000Z; stays 0Z e (Bigint.mul e k) 1_000_000Z
  end else ()

let (body_nested @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | nested (body_total i b (Area (Zaid, y))) (body_total i b (Area (Rabi, y)))
      (body_total i b (Area (Kharif, y))) (body_total i b Extent)} =
  body_total_def i b (Area (Zaid, y)); body_total_def i b (Area (Rabi, y));
  body_total_def i b (Area (Kharif, y)); body_total_def i b Extent;
  match i.source with Pixels x -> body_pixels i x b y | Layer l -> body_layer i l b y

(* {1 The parts keep this order} *)

let rec (parts_grow @ total) (l : {l : int iarray | 1 <= Iarray.length l && Iarray.length l <= 100}) (w : int) (v : number) (c : {c : number | not (more v c)})
    (e : {e : int | 0 <= e && e <= Iarray.length l}) :
    {u : unit | not (more (equal_parts l v w e) (equal_parts l c w e))} =
  equal_parts_def l v w e; equal_parts_def l c w e;
  if e = 0 then () else begin
    parts_grow l w v c (e - 1);
    let m = Iarray.length l in
    equal_part_def v m (e - 1); equal_part_def c m (e - 1);
    if more (equal_part v m (e - 1)) (equal_part c m (e - 1)) then () else ()
  end
[@@decreases let e : int = e in e]

let rec (none_of_0 @ total) (l : {l : int iarray | 1 <= Iarray.length l && Iarray.length l <= 100}) (w : int)
    (e : {e : int | 0 <= e && e <= Iarray.length l}) : {u : unit | equal_parts l 0Z w e === 0Z} =
  equal_parts_def l 0Z w e;
  if e = 0 then () else begin
    none_of_0 l w (e - 1); equal_part_def 0Z (Iarray.length l) (e - 1);
    quotient (Bigint.sub (Bigint.add 0Z (Bigint.of_int (Iarray.length l))) (Bigint.of_int e)) (Bigint.of_int (Iarray.length l)) 0Z
  end
[@@decreases let e : int = e in e]

(* The parts of one watershed in four totals of a body that is not missing. *)
let (part_nested @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (w : int)
    (y : {y : int | 0 <= y && y < i.years}) (z : number) (r : number) (k : number)
    (e : {e : number | not (more 0Z z) && not (more z r) && not (more r k) && not (more k e)}) :
    {u : unit | not (more 0Z (part i b w (Area (Zaid, y)) z))
      && not (more (part i b w (Area (Zaid, y)) z) (part i b w (Area (Rabi, y)) r))
      && not (more (part i b w (Area (Rabi, y)) r) (part i b w (Area (Kharif, y)) k))
      && not (more (part i b w (Area (Kharif, y)) k) (part i b w Extent e))} =
  part_def i b w (Area (Zaid, y)) z; part_def i b w (Area (Rabi, y)) r;
  part_def i b w (Area (Kharif, y)) k; part_def i b w Extent e;
  let (by_list @ total) (u : unit) :
      {u : unit | match list_of i b with None -> false | Some l -> (let m = Iarray.length l in
        not (more 0Z (equal_parts l z w m)) && not (more (equal_parts l z w m) (equal_parts l r w m))
        && not (more (equal_parts l r w m) (equal_parts l k w m)) && not (more (equal_parts l k w m) (equal_parts l e w m)))} =
    let l = list_ok i b in
    let m = Iarray.length l in
    none_of_0 l w m; parts_grow l w 0Z z m; parts_grow l w z r m; parts_grow l w r k m; parts_grow l w k e m in
  match i.source with
  | Pixels x when i.split = 1 ->
    accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
    seasons_nest i.years x b (Held w) y (size x)
  | _ -> by_list ()

(* {1 The areas of a watershed} *)

type body = {b : int | 1 <= b}

let rec (sheds_nested @ total) (i : {i : input | accepted i}) (w : int) (y : {y : int | 0 <= y && y < i.years})
    (b : {b : body | b <= Iarray.length i.lists + 1}) :
    {u : unit | (let l = all_bodies i b in
      any_missing i w (Area (Zaid, y)) l b = any_missing i w (Area (Kharif, y)) l b
      && any_missing i w (Area (Rabi, y)) l b = any_missing i w (Area (Kharif, y)) l b
      && (any_missing i w (Area (Kharif, y)) l b
          || (not (any_missing i w Extent l b) && not (more 0Z (add_parts i w (Area (Zaid, y)) l b))
              && not (more (add_parts i w (Area (Zaid, y)) l b) (add_parts i w (Area (Rabi, y)) l b))
              && not (more (add_parts i w (Area (Rabi, y)) l b) (add_parts i w (Area (Kharif, y)) l b))
              && not (more (add_parts i w (Area (Kharif, y)) l b) (add_parts i w Extent l b)))))} =
  let l = all_bodies i b in
  all_bodies_def i b;
  any_missing_def i w (Area (Zaid, y)) l b; any_missing_def i w (Area (Rabi, y)) l b;
  any_missing_def i w (Area (Kharif, y)) l b; any_missing_def i w Extent l b;
  add_parts_def i w (Area (Zaid, y)) l b; add_parts_def i w (Area (Rabi, y)) l b;
  add_parts_def i w (Area (Kharif, y)) l b; add_parts_def i w Extent l b;
  if b <= Iarray.length i.lists then begin
    sheds_nested i w y (b + 1); body_nested i b y;
    look_body i b (Area (Zaid, y)); look_body i b (Area (Rabi, y)); look_body i b (Area (Kharif, y)); look_body i b Extent;
    let z = body_total i b (Area (Zaid, y)) in let r = body_total i b (Area (Rabi, y)) in
    let k = body_total i b (Area (Kharif, y)) in let e = body_total i b Extent in
    if gone k then () else part_nested i b w y z r k e
  end else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

let (shed_nested @ total) (i : {i : input | accepted i}) (w : int) (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | (let l = all_bodies i 1 in nested (shed_total i l w (Area (Zaid, y))) (shed_total i l w (Area (Rabi, y)))
      (shed_total i l w (Area (Kharif, y))) (shed_total i l w Extent))} =
  let l = all_bodies i 1 in
  sheds_nested i w y 1;
  shed_total_def i l w (Area (Zaid, y)); shed_total_def i l w (Area (Rabi, y));
  shed_total_def i l w (Area (Kharif, y)); shed_total_def i l w Extent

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

(* {1 Step 7 for a watershed} *)

(* Body [c] has a part in the watershed and no total: the watershed has none. *)
let rec (gap_found @ total) (i : input) (w : int) (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (b : body) (c : {c : int | b <= c && c <= Iarray.length i.lists && gone (body_total i c t) && has_part i c w}) :
    {u : unit | any_missing i w t (all_bodies i b) b} =
  all_bodies_def i b; any_missing_def i w t (all_bodies i b) b;
  if b = c then look_body i b t else gap_found i w t (b + 1) c
[@@decreases let b : int = b in let c : int = c in c - b]

let (gap_spreads @ total) (i : input) (w : int) (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (c : {c : int | 1 <= c && c <= Iarray.length i.lists && gone (body_total i c t) && has_part i c w}) :
    {u : unit | gone (shed_total i (all_bodies i 1) w t)} =
  gap_found i w t 1 c; shed_total_def i (all_bodies i 1) w t

let rec (no_part @ total) (i : input) (w : int) (t : total) (l : areas list) (b : {b : int | not (any_part i w l b)}) :
    {u : unit | not (any_missing i w t l b) && add_parts i w t l b === 0Z} =
  any_part_def i w l b; any_missing_def i w t l b; add_parts_def i w t l b;
  match l with [] -> () | _ :: later -> no_part i w t later (b + 1)

(* A watershed in which no body has a part has -1 or 0, as [bare] says. The left-over has 0 then. *)
let (without_body @ total) (i : input) (l : areas list) (w : {w : int | not (any_part i w l 1)}) (t : total) :
    {u : unit | shed_total i l w t === (if w = 0 || i.bare = 1 then 0Z else (-1Z))} =
  no_part i w t l 1; shed_total_def i l w t

(* {1 No area is negative} *)

let (total_positive @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | gone (body_total i b t) || not (more 0Z (body_total i b t))} =
  match t with
  | Area (Kharif, y) -> body_nested i b y
  | Area (Rabi, y) -> body_nested i b y
  | Area (Zaid, y) -> body_nested i b y
  | Extent ->
    body_total_def i b Extent; arguments_ok i;
    (match i.source with
     | Pixels x ->
       accepted_def i; good_pixels_def i x; full_def x.ground (size x) 10_000 2_000_000_000; size_def x;
       pixel_total_def i x b Extent; seasons_nest i.years x b Everywhere 0 (size x)
     | Layer l -> layer_total_def i.years l b Extent; layer_extent_def i.years l b; recovered_positive i l b i.years)

let (part_positive @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) (v : {v : number | not (more 0Z v)}) :
    {u : unit | not (more 0Z (part i b w t v))} =
  arguments_ok i;
  match t with
  | Area (Zaid, y) -> part_nested i b w y v v v v
  | Area (Rabi, y) -> part_nested i b w y 0Z v v v
  | Area (Kharif, y) -> part_nested i b w y 0Z 0Z v v
  | Extent -> part_nested i b w 0 0Z 0Z 0Z v

let rec (parts_positive @ total) (i : {i : input | accepted i}) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years})
    (b : {b : body | b <= Iarray.length i.lists + 1 && not (any_missing i w t (all_bodies i b) b)}) :
    {u : unit | not (more 0Z (add_parts i w t (all_bodies i b) b))} =
  let l = all_bodies i b in
  all_bodies_def i b; any_missing_def i w t l b; add_parts_def i w t l b;
  if b <= Iarray.length i.lists then begin
    look_body i b t; total_positive i b t; parts_positive i w t (b + 1);
    if has_part i b w then part_positive i b w t (body_total i b t) else ()
  end else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

(* An area of a watershed, or of the left-over, is missing or not negative. *)
let (shed_positive @ total) (i : {i : input | accepted i}) (w : int)
    (t : {t : total | match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years}) :
    {u : unit | gone (shed_total i (all_bodies i 1) w t) || not (more 0Z (shed_total i (all_bodies i 1) w t))} =
  shed_total_def i (all_bodies i 1) w t;
  if any_missing i w t (all_bodies i 1) 1 then () else parts_positive i w t 1

(* {1 Nothing is lost in the results}  The figures of the watersheds 0 to [w], a missing one as 0. *)

let[@def transparent] kept (v : number) : number = if gone v then 0Z else v

let[@def] rec results_to (i : input) (l : areas list) (t : total) (w : int) : number =
  if 0 <= w then Bigint.add (results_to i l t (w - 1)) (kept (shed_total i l w t)) else 0Z
[@@decreases let w : int = w in if 0 <= w then Bigint.add (Bigint.of_int w) 1Z else 0Z]

let rec (none_gone @ total) (i : input) (w : int) (t : total) (l : {l : areas list | all_there l t}) (b : int) :
    {u : unit | not (any_missing i w t l b)} =
  all_there_def l t; any_missing_def i w t l b;
  match l with [] -> () | _ :: later -> none_gone i w t later (b + 1)

let rec (results_are_sums @ total) (i : {i : input | accepted i})
    (t : {t : total | (match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years) && all_there (all_bodies i 1) t})
    (w : {w : int | -1 <= w}) :
    {u : unit | results_to i (all_bodies i 1) t w === all_sheds i t (all_bodies i 1) 1 w} =
  let l = all_bodies i 1 in
  results_to_def i l t w; all_sheds_def i t l 1 w;
  if w = -1 then () else begin
    results_are_sums i t (w - 1); none_gone i w t l 1; parts_positive i w t 1; shed_total_def i l w t;
    if any_part i w l 1 then () else no_part i w t l 1
  end
[@@decreases let w : int = w in Bigint.add (Bigint.of_int w) 1Z]

(* The totals of the left-over and of all watersheds add up to that of all bodies, when each body
   has it. *)
let (results_add_up @ total) (i : {i : input | accepted i})
    (t : {t : total | (match t with Extent -> true | Area (_, y) -> 0 <= y && y < i.years) && all_there (all_bodies i 1) t}) :
    {u : unit | results_to i (all_bodies i 1) t i.watersheds === add_bodies (all_bodies i 1) t} =
  accepted_def i; good_common_def i;
  results_are_sums i t i.watersheds; nothing_lost i t 1

(* {1 Figures} *)

(* Every value that counts is from [low] to [high]. *)
let rec (sum_between @ total) (i : input) (w : int) (a : areas) (f : figure) (n : int)
    (high : {h : number | not (more 0Z h)})
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | gone (value i w a f y)
      || (not (more 0Z (value i w a f y)) && not (more (value i w a f y) high))}) @ total)
    (y : {y : int | 0 <= y && y <= n}) :
    {u : unit | not (more 0Z (number_of i w a f y)) && not (more (number_of i w a f y) (Bigint.of_int y))
      && not (more 0Z (sum_of i w a f y)) && not (more (sum_of i w a f y) (Bigint.mul high (number_of i w a f y)))} =
  number_of_def i w a f y; sum_of_def i w a f y;
  if y = 0 then () else begin sum_between i w a f n high each (y - 1); each (y - 1) end
[@@decreases let y : int = y in y]

(* The share of water of any season is from 0 to 100%, or missing, with both values of [base]. *)
let (water_range @ total) (i : {i : input | accepted i}) (w : int) (s : season) :
    {u : unit | (let v = mean i w (shed_areas i (all_bodies i 1) w) (Water s) in
      gone v || (not (more 0Z v) && not (more v 1_000_000Z)))} =
  let l = all_bodies i 1 in
  let a = shed_areas i l w in
  arguments_ok i;
  let f = Water s in
  let high = 1_000_000Z in
  let n = i.years in
  let (each @ total) (y : {y : int | 0 <= y && y < n}) :
      {u : unit | gone (value i w a f y)
        || (not (more 0Z (value i w a f y)) && not (more (value i w a f y) high))} =
    value_def i w a (Water s) y; shed_nested i w y;
    look_shed i l w (Area (s, y)); look_shed i l w (Area (Kharif, y)); look_shed i l w Extent;
    look_def a Extent;
    let v = look a (Area (s, y)) in
    let base = if i.base = 0 then look a (Area (Kharif, y)) else a.extent in
    share_def v base;
    if more v (-1Z) && more base 0Z then
      (match s with
       | Kharif -> share_range v base
       | Rabi -> share_range v base
       | Zaid -> share_range v base)
    else () in
  sum_between i w a f n high each n;
  mean_def i w a (Water s);
  let m = number_of i w a (Water s) i.years in
  if more m 0Z then stays 0Z 1_000_000Z (sum_of i w a (Water s) i.years) m else ()

(* {1 Size classes}  From the class back to the extent. *)
let (class_limits @ total) (e : number) :
    {u : unit | match size_class e with
      | -1 -> more 0Z e
      | 0 -> not (more 0Z e) && not (more e 4_999_999Z)
      | 1 -> not (more 5_000_000Z e) && not (more e 9_999_999Z)
      | 2 -> not (more 10_000_000Z e) && not (more e 49_999_999Z)
      | 3 -> not (more 50_000_000Z e)
      | _ -> false} =
  size_class_def e

(* {1 The recovered extent}  It comes from year [y] when that has an area and a share, and no
   later year has both. *)
let rec (newest_of @ total) (l : layer) (b : int) (n : int)
    (y : {y : int | 0 <= y && y < n && 0 < cell l.area y (b - 1) && 0 < cell l.k y (b - 1)})
    (later : ((z : {z : int | y < z && z < n}) -> {u : unit | cell l.area z (b - 1) <= 0 || cell l.k z (b - 1) <= 0}) @ total)
    (m : {m : int | y < m && m <= n}) :
    {u : unit | recovered l b m === rounded (Bigint.mul 1_000_000Z (big l.area y (b - 1))) (big l.k y (b - 1))} =
  recovered_def l b m;
  if y = m - 1 then begin
    share_def (big l.area y (b - 1)) (big l.k y (b - 1)); big_def l.area y (b - 1); big_def l.k y (b - 1)
  end else begin later (m - 1); newest_of l b n y later (m - 1) end
[@@decreases let m : int = m in if 0 < m then m else 0]

(* Without such a year it is the total area, if that is above 0. *)
let rec (no_year @ total) (l : layer) (b : int) (n : int)
    (never : ((z : {z : int | 0 <= z && z < n}) -> {u : unit | cell l.area z (b - 1) <= 0 || cell l.k z (b - 1) <= 0}) @ total)
    (m : {m : int | 0 <= m && m <= n}) :
    {u : unit | recovered l b m === Bigint.of_int (if 1 <= item l.whole (b - 1) then item l.whole (b - 1) else -1)} =
  recovered_def l b m;
  if m = 0 then () else begin never (m - 1); no_year l b n never (m - 1) end
[@@decreases let m : int = m in m]

(* {1 The order of the pixels}  [x] and [z] hold the same pixels, but those at [i] and [j] have
   changed places. Every sum and every answer over all pixels is the same. *)

let[@def] gain (n : int) (x : pixels) (b : int) (h : place) (t : total) (p : int) : number =
  if item x.body p = b && lies x h p && counts n x t p then Bigint.of_int (item x.ground p) else 0Z

let[@def] yes (n : int) (x : pixels) (b : int) (q : question) (p : int) = item x.body p = b && holds n x q p

let rec (sum_exchange @ total) (n : int) (x : pixels) (z : pixels) (b : int) (h : place) (t : total)
    (i : {i : int | 0 <= i})
    (j : {j : int | i < j && gain n x b h t i === gain n z b h t j && gain n x b h t j === gain n z b h t i})
    (same : ((p : {p : int | 0 <= p && p <> i && p <> j}) -> {u : unit | gain n x b h t p === gain n z b h t p}) @ total)
    (k : count) :
    {u : unit | sum n x b h t k === (if i < k && k <= j
        then Bigint.add (sum n z b h t k) (Bigint.sub (gain n x b h t i) (gain n z b h t i)) else sum n z b h t k)} =
  sum_def n x b h t k; sum_def n z b h t k;
  if k = 0 then () else begin
    sum_exchange n x z b h t i j same (k - 1); gain_def n x b h t (k - 1); gain_def n z b h t (k - 1);
    if k - 1 = i || k - 1 = j then () else same (k - 1)
  end
[@@decreases let k : int = k in k]

let rec (has_yes @ total) (n : int) (x : pixels) (b : int) (q : question) (i : {i : int | 0 <= i}) (k : count) :
    {u : unit | k <= i || not (yes n x b q i) || some n x b q k} =
  some_def n x b q k; yes_def n x b q i;
  if k <= i || k - 1 = i then () else has_yes n x b q i (k - 1)
[@@decreases let k : int = k in k]

let rec (some_exchange @ total) (n : int) (x : pixels) (z : pixels) (b : int) (q : question)
    (i : {i : int | 0 <= i})
    (j : {j : int | i < j && yes n x b q i = yes n z b q j && yes n x b q j = yes n z b q i})
    (same : ((p : {p : int | 0 <= p && p <> i && p <> j}) -> {u : unit | yes n x b q p = yes n z b q p}) @ total)
    (k : count) :
    {u : unit | if k <= i || j < k then some n x b q k = some n z b q k
      else (some n x b q k || yes n z b q i) = (some n z b q k || yes n x b q i)} =
  some_def n x b q k; some_def n z b q k;
  if k = 0 then () else begin
    some_exchange n x z b q i j same (k - 1); yes_def n x b q (k - 1); yes_def n z b q (k - 1);
    has_yes n x b q i (k - 1); has_yes n z b q i (k - 1);
    if k - 1 = i || k - 1 = j then () else same (k - 1)
  end
[@@decreases let k : int = k in k]

(* {1 Number of results} *)

let[@def] rec years_in (l : seasons list) : number = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (years_in later)
let[@def] rec bodies_in (l : body_result list) : number = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (bodies_in later)
let[@def] rec sheds_in (l : shed_result list) : number = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (sheds_in later)

let rec (all_the_bodies @ total) (i : input) (b : {b : body | b <= Iarray.length i.lists + 1}) :
    {u : unit | bodies_in (body_results (all_bodies i b)) === Bigint.of_int (Iarray.length i.lists + 1 - b)} =
  all_bodies_def i b; body_results_def (all_bodies i b); bodies_in_def (body_results (all_bodies i b));
  if b <= Iarray.length i.lists then all_the_bodies i (b + 1) else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

let rec (all_the_sheds @ total) (i : input) (l : areas list) (w : {w : int | 0 <= w && w <= i.watersheds}) :
    {u : unit | sheds_in (shed_results i l w) === Bigint.of_int (i.watersheds - w)} =
  shed_results_def i l w; sheds_in_def (shed_results i l w);
  if w < i.watersheds then all_the_sheds i l (w + 1) else ()
[@@decreases let w : int = w in i.watersheds - w]

let rec (all_the_years @ total) (i : input) (b : int) (y : {y : int | 0 <= y && y <= i.years}) :
    {u : unit | years_in (body_years i b y) === Bigint.of_int (i.years - y)} =
  body_years_def i b y; years_in_def (body_years i b y);
  if y < i.years then all_the_years i b (y + 1) else ()
[@@decreases let y : int = y in i.years - y]

let rec (shares_of_all_years @ total) (e : number) (l : seasons list) :
    {u : unit | years_in (extent_shares e l) === years_in l} =
  extent_shares_def e l; years_in_def l; years_in_def (extent_shares e l);
  match l with [] -> () | _ :: later -> shares_of_all_years e later

(* {1 From pixels to a layer and back}  A layer holds the extent of a body and the shares of it
   in place of the areas. The area that section 4 gives is as near to the real one as section 5
   asks, so the check of the area of kharif does not refuse a layer that is rounded as step 4 says. *)
let (there_and_back @ total) (e : {e : number | more e 0Z}) (a : {a : number | not (more 0Z a)}) :
    {u : unit | close e (rounded (Bigint.mul e (share a e)) 1_000_000Z) a} =
  let k = share a e in
  let r = rounded (Bigint.mul e k) 1_000_000Z in
  share_def a e; nearest (Bigint.mul 1_000_000Z a) e; nearest (Bigint.mul e k) 1_000_000Z;
  close_def e r a; distance_def r a
