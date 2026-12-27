(* From the maps to the three labels with their shares: [terrain_labels]. *)
open Values
open Terrain_spec
open Terrain_zone

(* {1 Specification} *)

(* One label. [parts] are areas in square centimetres, [whole] is their divisor and [total]
   the area of the watershed on that map. [shares] are in hundredths of a percent. [gap] is the
   squared distance of the second nearest centre minus that of the nearest, and [slack] what
   rounding can take from it. [safe]: rounding cannot have changed the label, nor that there is
   none. *)
type figures = {
  parts : int iarray; whole : int; total : int; shares : int iarray; label : int; gap : int; slack : int;
    safe : bool }

(* The shares are those of the parts. A label is [possible] when nothing exact rules it out, and
   [asked] for when it is also wanted here. It is the nearest centre when it is asked for and
   there is land to divide by, and otherwise -1. [sure]: rounding cannot have changed what is asked
   for. A label is safe when that is so and its lead over every other centre is more than the
   slack. That there is no label is safe when that is so or when a label is not possible. *)
let[@def] figured (slopes : bool) (cs : points) (possible : bool) (asked : bool) (sure : bool) (f : figures) =
  Iarray.length f.shares = Iarray.length f.parts
  && all_shares f.parts f.whole f.shares (Iarray.length f.parts)
  && (if asked && 0 < f.whole then
        f.label = nearest slopes f.shares cs && f.gap = gap slopes f.shares cs f.label
        && f.slack = slack_to slopes f.shares cs f.label (second slopes f.shares cs f.label)
        && f.safe = (sure && safe slopes f.shares cs f.label (Iarray.length cs))
      else f.label = -1 && f.gap = -1 && f.slack = -1 && f.safe = (sure || not possible))

let[@def] rec all_minus_one (a : int iarray) (n : int) =
  if 0 < n then item a (n - 1) = -1 && all_minus_one a (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The figures of [n] parts when the input is refused: -1 everywhere. *)
let[@def] blank (n : int) (f : figures) =
  Iarray.length f.parts = n && Iarray.length f.shares = n && all_minus_one f.parts n && all_minus_one f.shares n
  && f.whole = -1 && f.total = -1 && f.label = -1 && f.gap = -1
  && f.slack = -1 && not f.safe

(* The largest watershed: 40,000 square kilometres. *)
let[@def transparent] most_ground (u : unit) = 400_000_000_000_000

let[@def] small (z : Zone.rows) (a : Zone.areas) = Laws.below z a 15 (Iarray.length z) <= most_ground ()

(* What input is accepted. *)
let[@def] accepted (c : centres) (m : maps) =
  good_centres c && shaped m && small m.forms m.forms_ground && small m.relief m.ground

(* Land cover gets a label in a watershed of the area [size] with a terrain label on the list. *)
let[@def] asked (r : rule) (size : int) (label : int) (list : int iarray) =
  r.least < size && 0 <= label && Mode.listed list label (Iarray.length list)

(* [status]: 0 when there is an answer, 1 when the input is refused, 2 when a zone that was
   filled in does not have its codes. Then the zones are the ones that were filled in. *)
type outcome = {
  status : int;
  plains_zone : Zone.rows; slopes_zone : Zone.rows;
  terrain : figures; plains : figures; slopes : figures }

(* The figures of one side, from the zone of its codes. [label] is that of the terrain. It decides
   whether this side gets one, so that nothing is sure here when [sure] does not hold there. *)
let[@def] side_right (s : side) (r : rule) (cs : points) (list : int iarray) (m : maps) (size : int) (label : int)
    (sure : bool) (z : Zone.rows) (f : figures) =
  holds s r.tie m z && side_parts r.own r.empty z m.ground f.parts f.whole
  && f.total = Laws.below m.relief m.ground 15 (Iarray.length m.relief)
  && figured (match s with Plains -> false | Slopes -> true) cs (r.least < size) (asked r size label list) sure f

(* {2 The contract}  From the maps [m], the centres [c], the rule [r] and the area [size] of the
   watershed to everything that is reported. *)
let[@def] right (r : rule) (c : centres) (m : maps) (size : int) (o : outcome) =
  if o.status = 0 then
    accepted c m
    && terrain_parts m.forms m.forms_ground o.terrain.parts o.terrain.whole
    && o.terrain.total = Laws.below m.forms m.forms_ground 15 (Iarray.length m.forms)
    && figured false c.of_terrain true true true o.terrain
    && side_right Plains r c.of_plains c.with_plains m size o.terrain.label o.terrain.safe o.plains_zone o.plains
    && side_right Slopes r c.of_slopes c.with_slopes m size o.terrain.label o.terrain.safe o.slopes_zone o.slopes
  else
    ((o.status = 1 && not (accepted c m) && Iarray.length o.plains_zone = 0 && Iarray.length o.slopes_zone = 0)
      || (o.status = 2 && accepted c m && not (holds Plains r.tie m o.plains_zone && holds Slopes r.tie m o.slopes_zone)))
    && blank 5 o.terrain && blank 7 o.plains && blank 7 o.slopes

(* {1 What an answer promises} *)

(* A watershed of just the least area gets no label for its land cover. *)
let (not_at_least @ total) (r : rule) (label : int) (list : int iarray) :
  {u : unit | not (asked r r.least label list)} =
  asked_def r r.least label list

(* For figures with the centres [cs] and any number [i]. The parts fit in the whole and that in the
   watershed, and the shares are together from 0 to 10,000. When a label is asked for and there is
   land to divide by, it is one of the centres, no centre is nearer, none before it is as
   near, and all others are farther by at least the gap, and by more than their slack when the
   label is safe. *)
let[@def] promised (slopes : bool) (cs : points) (yes : bool) (f : figures) (i : int) =
  let n : int = Iarray.length cs in
  let k : int = f.label in
  0 <= f.whole && f.whole <= f.total && f.total <= most_ground ()
  && Terrain_laws.parts_fit f.parts f.whole (Iarray.length f.parts)
  && (f.whole <= 0
    || (0 <= Terrain_laws.added f.shares (Iarray.length f.shares)
      && Terrain_laws.added f.shares (Iarray.length f.shares) <= 10_000))
  && (if yes && 0 < f.whole then
        0 <= k && k < n && (f.gap = -1) = (n = 1) && -1 <= f.gap
        && (not (0 <= i && i < n) || (far slopes f.shares cs k <= far slopes f.shares cs i
          && (k <= i || far slopes f.shares cs k < far slopes f.shares cs i)
          && (i = k || far slopes f.shares cs k + f.gap <= far slopes f.shares cs i)
          && (i = k || not f.safe
            || slack_to slopes f.shares cs k i < far slopes f.shares cs i - far slopes f.shares cs k)))
        && (not f.safe || n = 1 || f.slack < f.gap)
      else k = -1 && f.gap = -1)

let (keeps @ total) (slopes : bool) (size : {s : int | Terrain_laws.fits slopes s})
    (cs : {cs : points | good_table size cs}) (possible : bool) (yes : bool) (sure : bool)
    (f : {f : figures | figured slopes cs possible yes sure f && 0 <= f.whole && f.whole <= f.total && f.total <= most_ground ()
      && (Iarray.length f.parts = 5 || Iarray.length f.parts = 7)
      && (if slopes then Iarray.length f.parts = 7 else Iarray.length f.parts = size)
      && Terrain_laws.parts_fit f.parts f.whole (Iarray.length f.parts)}) (i : int) :
    {u : unit | promised slopes cs yes f i} =
  promised_def slopes cs yes f i; figured_def slopes cs possible yes sure f; good_table_def size cs;
  if 0 < f.whole then begin
    let w : Terrain_laws.whole = f.whole in
    let p = f.parts in
    let x = f.shares in
    Terrain_laws.shares_fit p w x (Iarray.length p);
    if yes then begin
      let (real @ total) (j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) :
          {u : unit | 0 <= item x j && item x j <= 10_000} = Terrain_laws.each_share p w x (Iarray.length p) j in
      let j : {j : int | 0 <= j && j < Iarray.length cs && (j = i || i < 0 || Iarray.length cs <= i)} =
        if 0 <= i && i < Iarray.length cs then i else 0 in
      Terrain_laws.nearest_is slopes size x cs real j;
      let s = Terrain_laws.gap_is slopes size x cs real f.label j in
      if f.safe then begin
        if j <> f.label then Terrain_laws.each_lead slopes x cs f.label (Iarray.length cs) j else ();
        if 0 <= s then Terrain_laws.each_lead slopes x cs f.label (Iarray.length cs) s else ()
      end else ()
    end else ()
  end else ()

(* The contract gives all this for the three labels, with the area of the watershed made up of the
   areas of the fifteen codes, and the same on both sides as on the map of landforms. *)
let (promises @ total) (r : rule) (c : centres) (m : maps) (size : int)
    (o : {o : outcome | right r c m size o && o.status = 0}) (i : int) :
    {u : unit | promised false c.of_terrain true o.terrain i
      && promised false c.of_plains (asked r size o.terrain.label c.with_plains) o.plains i
      && promised true c.of_slopes (asked r size o.terrain.label c.with_slopes) o.slopes i
      && o.plains.total = o.slopes.total
      && o.terrain.total = Laws.sum m.forms m.forms_ground (Iarray.length m.forms) 15
      && o.plains.total = Laws.sum o.plains_zone m.ground (Iarray.length o.plains_zone) 15
      && o.slopes.total = Laws.sum o.slopes_zone m.ground (Iarray.length o.slopes_zone) 15} =
  let t = o.terrain in let p = o.plains in let s = o.slopes in
  let zp = o.plains_zone in let zs = o.slopes_zone in
  right_def r c m size o; accepted_def c m; good_centres_def c;
  small_def m.forms m.forms_ground; small_def m.relief m.ground;
  terrain_parts_def m.forms m.forms_ground t.parts t.whole;
  Terrain_laws.terrain_parts_fit m.forms m.forms_ground t.parts t.whole;
  Terrain_laws.fits_def false 5; Terrain_laws.fits_def false 7; Terrain_laws.fits_def true 3;
  keeps false 5 c.of_terrain true true true t i; Laws.conserved m.forms m.forms_ground;
  side_right_def Plains r c.of_plains c.with_plains m size t.label t.safe zp p;
  holds_def Plains r.tie m zp; same_ground Plains r.tie m zp m.ground (Iarray.length zp);
  side_parts_def r.own r.empty zp m.ground p.parts p.whole; Terrain_laws.side_parts_fit r.own r.empty zp m.ground p.parts p.whole;
  keeps false 7 c.of_plains (r.least < size) (asked r size t.label c.with_plains) t.safe p i; Laws.conserved zp m.ground;
  side_right_def Slopes r c.of_slopes c.with_slopes m size t.label t.safe zs s;
  holds_def Slopes r.tie m zs; same_ground Slopes r.tie m zs m.ground (Iarray.length zs);
  side_parts_def r.own r.empty zs m.ground s.parts s.whole; Terrain_laws.side_parts_fit r.own r.empty zs m.ground s.parts s.whole;
  keeps true 3 c.of_slopes (r.least < size) (asked r size t.label c.with_slopes) t.safe s i; Laws.conserved zs m.ground

(* {1 Code} *)

(* The areas of all codes of a zone. *)
let[@def] tells (z : Zone.rows) (a : Zone.areas) (t : int iarray) =
  let n : int = Iarray.length z in
  Iarray.length t = 15
  && item t 0 = Zone.area z a 0 n && item t 1 = Zone.area z a 1 n && item t 2 = Zone.area z a 2 n
  && item t 3 = Zone.area z a 3 n && item t 4 = Zone.area z a 4 n && item t 5 = Zone.area z a 5 n
  && item t 6 = Zone.area z a 6 n && item t 7 = Zone.area z a 7 n && item t 8 = Zone.area z a 8 n
  && item t 9 = Zone.area z a 9 n && item t 10 = Zone.area z a 10 n && item t 11 = Zone.area z a 11 n
  && item t 12 = Zone.area z a 12 n && item t 13 = Zone.area z a 13 n && item t 14 = Zone.area z a 14 n

type fifteen = { areas : int iarray; all : int }

(* Three more codes in the area of all codes below [g]. *)
let (three_more @ total) (z : Zone.rows) (a : Zone.areas) (g : {g : int | 0 <= g && g <= 12})
    (s : {s : int | s = Laws.sum z a (Iarray.length z) g}) (x : {x : int | x = Zone.area z a g (Iarray.length z)})
    (y : {y : int | y = Zone.area z a (g + 1) (Iarray.length z)})
    (w : {w : int | w = Zone.area z a (g + 2) (Iarray.length z)}) :
    {t : int | t = Laws.sum z a (Iarray.length z) (g + 3)} =
  ghost_ (Laws.sum_def z a (Iarray.length z) (g + 1); Laws.sum_def z a (Iarray.length z) (g + 2);
          Laws.sum_def z a (Iarray.length z) (g + 3));
  s + x + y + w

let (measure @ total) (z : Zone.rows) (a : {a : Zone.areas | Iarray.length a = Iarray.length z}) :
    {t : fifteen | tells z a t.areas && t.all = Laws.below z a 15 (Iarray.length z)} =
  ghost_ (Laws.sum_def z a (Iarray.length z) 0; Laws.conserved z a);
  let #{ Kernel.a = t0; b = t1; c = t2 } = Kernel.totals z a 0 1 2 in
  let s = three_more z a 0 0 t0 t1 t2 in
  let #{ Kernel.a = t3; b = t4; c = t5 } = Kernel.totals z a 3 4 5 in
  let s = three_more z a 3 s t3 t4 t5 in
  let #{ Kernel.a = t6; b = t7; c = t8 } = Kernel.totals z a 6 7 8 in
  let s = three_more z a 6 s t6 t7 t8 in
  let #{ Kernel.a = t9; b = t10; c = t11 } = Kernel.totals z a 9 10 11 in
  let s = three_more z a 9 s t9 t10 t11 in
  let #{ Kernel.a = t12; b = t13; c = t14 } = Kernel.totals z a 12 13 14 in
  let s = three_more z a 12 s t12 t13 t14 in
  let areas = [: t0; t1; t2; t3; t4; t5; t6; t7; t8; t9; t10; t11; t12; t13; t14 :] in
  ghost_ (tells_def z a areas;
    item_def areas 0; item_def areas 1; item_def areas 2; item_def areas 3; item_def areas 4;
    item_def areas 5; item_def areas 6; item_def areas 7; item_def areas 8; item_def areas 9;
    item_def areas 10; item_def areas 11; item_def areas 12; item_def areas 13; item_def areas 14);
  { areas; all = s }

(* The area of the landforms below [g] of kind [k], from the areas of all codes. *)
let rec (kind_of @ total) (z : Zone.rows) (a : Zone.areas) (t : {t : int iarray | tells z a t}) (k : int)
    (g : {g : int | 0 <= g && g <= 15}) : {v : int | v = kind_area z a (Iarray.length z) k g} =
  ghost_ (kind_area_def z a (Iarray.length z) k g; tells_def z a t);
  if g = 0 then 0
  else
    let v = kind_of z a t k (g - 1) in
    let x : {x : int | x = Zone.area z a (g - 1) (Iarray.length z)} = get t (g - 1) in
    if terrain_of (g - 1) = k then v + x else v
[@@decreases let g : int = g in g]

type whole_parts = { p : int iarray; w : int }

let (terrain_parts_of @ total) (z : Zone.rows) (a : Zone.areas) (t : {t : int iarray | tells z a t}) :
    {o : whole_parts | terrain_parts z a o.p o.w} =
  let a0 = kind_of z a t 0 15 in
  let a1 = kind_of z a t 1 15 in
  let a2 = kind_of z a t 2 15 in
  let a3 = kind_of z a t 3 15 in
  let a4 = kind_of z a t 4 15 in
  let p = [: a0; a1; a2; a3; a4 :] in
  let w = a0 + a1 + a2 + a3 + a4 in
  ghost_ (terrain_parts_def z a p w; item_def p 0; item_def p 1; item_def p 2; item_def p 3; item_def p 4);
  { p; w }

let (side_parts_of @ total) (own : bool) (empty : bool) (z : Zone.rows) (a : Zone.areas) (t : {t : int iarray | tells z a t}) :
    {o : whole_parts | side_parts own empty z a o.p o.w} =
  let a1 = get t 1 in let a2 = get t 2 in let a3 = get t 3 in let a4 = get t 4 in
  let a5 = get t 5 in let a6 = get t 6 in let a7 = get t 7 in
  let p = [: a1; a2; a3; a4; a5; a6; a7 :] in
  let nine : {v : int | v = (if own then 0 else Zone.area z a 9 (Iarray.length z))} =
    ghost_ (tells_def z a t); if own then 0 else get t 9 in
  let none : {v : int | v = (if empty then Zone.area z a 12 (Iarray.length z)
      + (if own then 0 else Zone.area z a 13 (Iarray.length z)) else 0)} =
    ghost_ (tells_def z a t); if empty then get t 12 + (if own then 0 else get t 13) else 0 in
  let w = a1 + a2 + a3 + a4 + a5 + a6 + a7 + get t 8 + get t 11 + nine + none in
  ghost_ (tells_def z a t; side_parts_def own empty z a p w; item_def p 0; item_def p 1; item_def p 2;
          item_def p 3; item_def p 4; item_def p 5; item_def p 6);
  { p; w }

(* {2 Shares} *)

type part = {p : int | p <= 400_000_000_000_000}

let (share_of @ total) (p : part) (w : part) : {q : int | share p w q} =
  ghost_ (Shares.most_def Shares.Per_ten_thousand);
  let q = Shares.share_of Rounding.Down Shares.Per_ten_thousand p w (-1) in
  ghost_ (share_def p w q);
  q

let (five_shares @ total) (w : part)
    (p : {p : int iarray | Iarray.length p = 5 && item p 0 <= 400_000_000_000_000 && item p 1 <= 400_000_000_000_000
      && item p 2 <= 400_000_000_000_000 && item p 3 <= 400_000_000_000_000 && item p 4 <= 400_000_000_000_000}) :
    {x : int iarray | Iarray.length x = 5 && all_shares p w x 5} =
  let q0 = share_of (get p 0) w in
  let q1 = share_of (get p 1) w in
  let q2 = share_of (get p 2) w in
  let q3 = share_of (get p 3) w in
  let q4 = share_of (get p 4) w in
  let x = [: q0; q1; q2; q3; q4 :] in
  ghost_ (item_def x 0; item_def x 1; item_def x 2; item_def x 3; item_def x 4;
    all_shares_def p w x 0; all_shares_def p w x 1; all_shares_def p w x 2; all_shares_def p w x 3;
      all_shares_def p w x 4; all_shares_def p w x 5);
  x

let (seven_shares @ total) (w : part)
    (p : {p : int iarray | Iarray.length p = 7 && item p 0 <= 400_000_000_000_000 && item p 1 <= 400_000_000_000_000
      && item p 2 <= 400_000_000_000_000 && item p 3 <= 400_000_000_000_000 && item p 4 <= 400_000_000_000_000
      && item p 5 <= 400_000_000_000_000 && item p 6 <= 400_000_000_000_000}) :
    {x : int iarray | Iarray.length x = 7 && all_shares p w x 7} =
  let q0 = share_of (get p 0) w in
  let q1 = share_of (get p 1) w in
  let q2 = share_of (get p 2) w in
  let q3 = share_of (get p 3) w in
  let q4 = share_of (get p 4) w in
  let q5 = share_of (get p 5) w in
  let q6 = share_of (get p 6) w in
  let x = [: q0; q1; q2; q3; q4; q5; q6 :] in
  ghost_ (item_def x 0; item_def x 1; item_def x 2; item_def x 3; item_def x 4; item_def x 5; item_def x 6;
    all_shares_def p w x 0; all_shares_def p w x 1; all_shares_def p w x 2; all_shares_def p w x 3;
      all_shares_def p w x 4; all_shares_def p w x 5; all_shares_def p w x 6; all_shares_def p w x 7);
  x

(* {2 The nearest centre} *)

let (square_of @ total) (x : {x : int | -10_000 <= x && x <= 10_000}) : {t : int | t = square x} =
  ghost_ (square_def x);
  let y = if x < 0 then - x else x in
  Arith.mul y y

let rec (distance_of @ total) (slopes : bool) (x : int iarray) (c : int iarray)
    (n : {n : int | 0 <= n && n <= 7 && coordinates c n})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < n)}) -> {u : unit | 0 <= item x j
      && item x j <= 10_000}) @ total) :
    {d : int | d = distance slopes x c n} =
  ghost_ (distance_def slopes x c n);
  if n = 0 then 0
  else begin
    let j = n - 1 in
    let p = if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5) else j in
    ghost_ (place_def slopes j; coordinates_def c n; real p);
    let (fewer @ total) (i : {i : int | 0 <= i && i < 7 && (slopes || i < j)}) :
        {u : unit | 0 <= item x i && item x i <= 10_000} = real i in
    distance_of slopes x c j fewer + square_of (get x p - get c j)
  end
[@@decreases let n : int = n in n]

let (far_of @ total) (slopes : bool) (size : {s : int | Terrain_laws.fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) -> {u : unit | 0 <= item x j
      && item x j <= 10_000}) @ total)
    (i : int) : {d : int | d = far slopes x cs i} =
  ghost_ (far_def slopes x cs i; Terrain_laws.fits_def slopes size; good_table_def size cs);
  if 0 <= i && i < Iarray.length cs then begin
    ghost_ (Terrain_laws.point size cs (Iarray.length cs) i; good_point_def size cs i);
    distance_of slopes x (Iarray.Refined.get cs i) size real
  end else -1

let (nearest_of @ total) (slopes : bool) (size : {s : int | Terrain_laws.fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) -> {u : unit | 0 <= item x j
      && item x j <= 10_000}) @ total) :
    {k : int | k = nearest slopes x cs} =
  ghost_ (nearest_def slopes x cs);
  let at = ((score slopes) x) cs in
  let (f @ total) (i : int) : {v : int | v = at i} =
    ghost_ (score_def slopes x cs i); far_of slopes size x cs real i in
  let (g @ total) (i : int) : {v : int | v = no_key i} = ghost_ (no_key_def i); 0 in
  Best.best_by smallest at no_key f g (Iarray.length cs)

let (second_of @ total) (slopes : bool) (size : {s : int | Terrain_laws.fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) ->
      {u : unit | 0 <= item x j && item x j <= 10_000}) @ total)
    (k : int) : {s : int | s = second slopes x cs k} =
  ghost_ (second_def slopes x cs k);
  let at = (((others slopes) x) cs) k in
  let (f @ total) (i : int) : {v : int | v = at i} =
    ghost_ (others_def slopes x cs k i);
    if i = k then -1 else far_of slopes size x cs real i in
  let (g @ total) (i : int) : {v : int | v = no_key i} = ghost_ (no_key_def i); 0 in
  Best.best_by smallest at no_key f g (Iarray.length cs)

(* {2 Slack} *)

let rec (slack_of @ total) (slopes : bool) (x : int iarray) (c : int iarray) (d : int iarray)
    (n : {n : int | 0 <= n}) : {s : int | s = slack slopes x c d n} =
  ghost_ (slack_def slopes x c d n);
  if n = 0 then 0
  else begin
    let j = n - 1 in
    ghost_ (place_def slopes j);
    let y = get x (if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5) else j) in
    let a = get c j in
    let b = get d j in
    slack_of slopes x c d j
    + (2 * (if a <= b then b - a else 0) + (if y <= a then a - y else y - a) + (if y <= b then b - y else y - b) + 2)
  end
[@@decreases let n : int = n in n]

let (slack_to_of @ total) (slopes : bool) (x : int iarray) (cs : points) (k : int) (i : int) :
    {s : int | s = slack_to slopes x cs k i} =
  ghost_ (slack_to_def slopes x cs k i);
  if 0 <= k && k < Iarray.length cs && 0 <= i && i < Iarray.length cs then begin
    let c : int iarray = Iarray.Refined.get cs k in
    slack_of slopes x c (Iarray.Refined.get cs i) (Iarray.length c)
  end else -1

let rec (is_safe @ total) (slopes : bool) (size : {s : int | Terrain_laws.fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) ->
      {u : unit | 0 <= item x j && item x j <= 10_000}) @ total)
    (k : int) (n : {n : int | 0 <= n}) : {b : bool | b = safe slopes x cs k n} =
  ghost_ (safe_def slopes x cs k n);
  if n = 0 then true
  else begin
    let i = n - 1 in
    (i = k || slack_to_of slopes x cs k i < far_of slopes size x cs real i - far_of slopes size x cs real k)
    && is_safe slopes size x cs real k i
  end
[@@decreases let n : int = n in n]

(* {2 One label} *)

let (finish @ total) (slopes : bool) (size : {s : int | Terrain_laws.fits slopes s})
    (cs : {cs : points | good_table size cs}) (possible : bool) (yes : bool) (sure : bool)
    (p : int iarray) (w : part) (total : int)
    (x : {x : int iarray | Iarray.length x = Iarray.length p && all_shares p w x (Iarray.length p)
      && (Iarray.length p = 5 || Iarray.length p = 7) && (if slopes then Iarray.length p = 7
      else Iarray.length p = size)
      && (w <= 0 || Terrain_laws.parts_fit p w (Iarray.length p))}) :
    {f : figures | figured slopes cs possible yes sure f && f.parts === p && f.whole = w && f.total = total} =
  if yes && 0 < w then begin
    let (real @ total) (j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) :
        {u : unit | 0 <= item x j && item x j <= 10_000} =
      Terrain_laws.each_share p w x (Iarray.length p) j in
    let label = nearest_of slopes size x cs real in
    let s = second_of slopes size x cs real label in
    ghost_ (gap_def slopes x cs label);
    let gap = if s < 0 then -1 else far_of slopes size x cs real s - far_of slopes size x cs real label in
    let slack = slack_to_of slopes x cs label s in
    let safe = sure && is_safe slopes size x cs real label (Iarray.length cs) in
    let f = { parts = p; whole = w; total; shares = x; label; gap; slack; safe } in
    ghost_ (figured_def slopes cs possible yes sure f);
    f
  end else begin
    let f = { parts = p; whole = w; total; shares = x; label = -1; gap = -1; slack = -1;
      safe = sure || not possible } in
    ghost_ (figured_def slopes cs possible yes sure f);
    f
  end

(* {2 Input that is accepted} *)

let rec (check_coordinates @ total) (c : int iarray) (n : {n : int | 0 <= n}) : {b : bool | b = coordinates c n} =
  ghost_ (coordinates_def c n);
  if n = 0 then true
  else let v = get c (n - 1) in 0 <= v && v <= 10_000 && check_coordinates c (n - 1)
[@@decreases let n : int = n in n]

let rec (check_points @ total) (size : {s : int | 0 <= s}) (cs : points) (n : {n : int | 0 <= n
  && n <= Iarray.length cs}) :
    {b : bool | b = good_points size cs n} =
  ghost_ (good_points_def size cs n);
  if n = 0 then true
  else begin
    ghost_ (good_point_def size cs (n - 1));
    let c : int iarray = Iarray.Refined.get cs (n - 1) in
    Iarray.length c = size && check_coordinates c size && check_points size cs (n - 1)
  end
[@@decreases let n : int = n in n]

let (check_table @ total) (size : {s : int | 0 <= s}) (cs : points) : {b : bool | b = good_table size cs} =
  ghost_ (good_table_def size cs);
  let n = Iarray.length cs in
  1 <= n && n <= 100 && check_points size cs n

let rec (check_labels @ total) (size : int) (list : int iarray) (n : {n : int | 0 <= n}) :
    {b : bool | b = labels_of size list n} =
  ghost_ (labels_of_def size list n);
  if n = 0 then true
  else let v = get list (n - 1) in 0 <= v && v < size && check_labels size list (n - 1)
[@@decreases let n : int = n in n]

let (check_centres @ total) (c : centres) : {b : bool | b = good_centres c} =
  ghost_ (good_centres_def c);
  let n = Iarray.length c.of_terrain in
  check_table 5 c.of_terrain && check_table 7 c.of_plains && check_table 3 c.of_slopes
  && check_labels n c.with_plains (Iarray.length c.with_plains) && check_labels n c.with_slopes (Iarray.length c.with_slopes)

let (is_asked @ total) (r : rule) (size : int) (label : int) (list : int iarray) : {b : bool | b = asked r size label list} =
  ghost_ (asked_def r size label list);
  r.least < size && 0 <= label && Mode.is_listed list label (Iarray.length list)

(* {2 From the maps to the labels} *)

let (blank_of @ total) (n : {n : int | n = 5 || n = 7}) : {f : figures | blank n f} =
  let a : {a : int iarray | Iarray.length a = n && all_minus_one a n} =
    if n = 5 then begin
      let a = [: -1; -1; -1; -1; -1 :] in
      ghost_ (item_def a 0; item_def a 1; item_def a 2; item_def a 3; item_def a 4;
              all_minus_one_def a 0; all_minus_one_def a 1; all_minus_one_def a 2;
              all_minus_one_def a 3; all_minus_one_def a 4; all_minus_one_def a 5);
      a
    end else begin
      let a = [: -1; -1; -1; -1; -1; -1; -1 :] in
      ghost_ (item_def a 0; item_def a 1; item_def a 2; item_def a 3; item_def a 4; item_def a 5; item_def a 6;
              all_minus_one_def a 0; all_minus_one_def a 1; all_minus_one_def a 2; all_minus_one_def a 3;
              all_minus_one_def a 4; all_minus_one_def a 5; all_minus_one_def a 6; all_minus_one_def a 7);
      a
    end in
  let f = { parts = a; whole = -1; total = -1; shares = a; label = -1; gap = -1; slack = -1; safe = false } in
  ghost_ (blank_def n f);
  f

let (refused @ total) (r : rule) (c : centres) (m : maps) (size : int) (p : Zone.rows) (s : Zone.rows)
    (status : {k : int | (k = 1 && not (accepted c m) && Iarray.length p = 0 && Iarray.length s = 0)
      || (k = 2 && accepted c m && not (holds Plains r.tie m p && holds Slopes r.tie m s))}) :
    {o : outcome | right r c m size o && o.status = status} =
  let seven = blank_of 7 in
  let o = { status; plains_zone = p; slopes_zone = s; terrain = blank_of 5; plains = seven; slopes = seven } in
  ghost_ (right_def r c m size o);
  o

let (terrain_figures @ total) (cs : {cs : points | good_table 5 cs}) (z : Zone.rows)
    (a : {a : Zone.areas | small z a}) (t : {t : fifteen | tells z a t.areas
      && t.all = Laws.below z a 15 (Iarray.length z)}) :
    {f : figures | terrain_parts z a f.parts f.whole && f.total = Laws.below z a 15 (Iarray.length z)
      && figured false cs true true true f} =
  let { p; w } = terrain_parts_of z a t.areas in
  ghost_ (small_def z a; Terrain_laws.terrain_parts_fit z a p w; terrain_parts_def z a p w;
          Terrain_laws.fits_def false 5);
  let x = five_shares w p in
  finish false 5 cs true true true p w t.all x

let (side_figures @ total) (s : side) (r : rule) (cs : {cs : points | good_table (match s with Plains -> 7 | Slopes
  -> 3) cs})
    (list : int iarray) (m : {m : maps | shaped m && small m.relief m.ground}) (size : int) (label : int)
    (sure : bool) (z : {z : Zone.rows | holds s r.tie m z}) :
    {f : figures | side_right s r cs list m size label sure z f} =
  ghost_ (shaped_def m; holds_def s r.tie m z; small_def m.relief m.ground;
          same_ground s r.tie m z m.ground (Iarray.length z));
  let t = measure z m.ground in
  let { p; w } = side_parts_of r.own r.empty z m.ground t.areas in
  ghost_ (Terrain_laws.side_parts_fit r.own r.empty z m.ground p w; side_parts_def r.own r.empty z m.ground p w;
          Terrain_laws.fits_def false 7; Terrain_laws.fits_def true 3);
  let x = seven_shares w p in
  let yes = is_asked r size label list in
  let slopes = match s with Plains -> false | Slopes -> true in
  let f = finish slopes (match s with Plains -> 7 | Slopes -> 3) cs (r.least < size) yes sure p w t.all x in
  ghost_ (side_right_def s r cs list m size label sure z f);
  f

let none : {z : Zone.rows | Iarray.length z = 0} = [: :]

(* The labels from the maps and two zones that may hold anything. The answer is missing exactly when
   the input is not accepted or one of these zones does not have its codes. *)
let (labels_from @ total) (r : rule) (c : centres) (m : maps) (size : int) (p : Zone.rows) (s : Zone.rows) :
    {o : outcome | right r c m size o
      && (o.status = 0) = (accepted c m && holds Plains r.tie m p && holds Slopes r.tie m s)
      && (o.status = 1) = not (accepted c m)} =
  ghost_ (accepted_def c m; good_centres_def c; shaped_def m; small_def m.forms m.forms_ground; small_def m.relief m.ground);
  if check_centres c && check_shaped m then begin
    let forms = measure m.forms m.forms_ground in
    let relief = measure m.relief m.ground in
    if forms.all <= 400_000_000_000_000 && relief.all <= 400_000_000_000_000 then begin
      if check_holds Plains r.tie m p && check_holds Slopes r.tie m s then begin
        let terrain = terrain_figures c.of_terrain m.forms m.forms_ground forms in
        let plains = side_figures Plains r c.of_plains c.with_plains m size terrain.label terrain.safe p in
        let slopes = side_figures Slopes r c.of_slopes c.with_slopes m size terrain.label terrain.safe s in
        let o = { status = 0; plains_zone = p; slopes_zone = s; terrain; plains; slopes } in
        ghost_ (right_def r c m size o);
        o
      end else refused r c m size p s 2
    end else refused r c m size none none 1
  end else refused r c m size none none 1

(* The same with zones that [fill] makes. This function is not total: [Input] can stop it. *)
let terrain_labels (r : rule) (c : centres) (m : maps) (size : int) : {o : outcome | right r c m size o} =
  if check_shaped m then labels_from r c m size (fill Plains r.tie m) (fill Slopes r.tie m)
  else labels_from r c m size none none
