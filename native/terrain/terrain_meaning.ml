(* What the definitions mean, said once more in other words, and in both directions where a
   definition says yes or no. A mistake made in a definition and in its code together breaks
   one of these. *)
open Values
open Terrain_spec
open Terrain_zone
open Terrain_labels

type natural = {n : int | 0 <= n}
type class_ = {k : int | 1 <= k && k <= 13}

(* {1 Years} *)

(* A class is what has a group. *)
let (classes_are @ total) (v : int) : {u : unit | is_class v = (group v <> 11)} =
  is_class_def v; Terrain_laws.group_is v

(* Two years with different classes, [v] before [w], and one without. *)
let (two_differ @ total) (t : tie) (v : class_) (w : {w : class_ | w <> v}) (c : {c : int | c < 1 || 13 < c})
    (k : {k : int | k = (match t with Lowest -> if v < w then v else w | Latest -> w | Nothing -> 0)}) :
    {u : unit | usual t v w c = k && usual t v c w = k && usual t c v w = k} =
  Terrain_laws.usual_cases t v w c; Terrain_laws.usual_cases t v c w; Terrain_laws.usual_cases t c v w;
  Terrain_laws.by_cases_def t v w c; Terrain_laws.by_cases_def t v c w; Terrain_laws.by_cases_def t c v w;
  Terrain_laws.kept_def v; Terrain_laws.kept_def w; Terrain_laws.kept_def c;
  Terrain_laws.lower_def v w; Terrain_laws.lower_def v 0; Terrain_laws.lower_def 0 v;
  Terrain_laws.lower_def w 0; Terrain_laws.lower_def (Terrain_laws.lower v w) 0;
  Terrain_laws.last_def v w 0; Terrain_laws.last_def v 0 w; Terrain_laws.last_def 0 v w

(* {1 Parts and shares} *)

(* The parts of the terrain, by landform: slopes, plains, ridges, valleys and hill slopes. *)
let (terrain_order @ total) (z : Zone.rows) (a : Zone.areas) (p : int iarray) (w : {w : int | terrain_parts z a p w})
    (n : {n : int | n = Iarray.length z}) :
    {u : unit | item p 0 = Zone.area z a 6 n && item p 1 = Zone.area z a 5 n
      && item p 2 = Zone.area z a 3 n + Zone.area z a 7 n + Zone.area z a 10 n + Zone.area z a 11 n
      && item p 3 = Zone.area z a 1 n + Zone.area z a 2 n + Zone.area z a 4 n + Zone.area z a 9 n
      && item p 4 = Zone.area z a 8 n} =
  terrain_parts_def z a p w;
  let (one @ total) (k : {k : int | 0 <= k && k <= 4}) : {u : unit | kind_area z a n k 15
      = (if k = 0 then Zone.area z a 6 n else if k = 1 then Zone.area z a 5 n
         else if k = 2 then Zone.area z a 3 n + Zone.area z a 7 n + Zone.area z a 10 n + Zone.area z a 11 n
         else if k = 3 then Zone.area z a 1 n + Zone.area z a 2 n + Zone.area z a 4 n + Zone.area z a 9 n
         else Zone.area z a 8 n)} =
    let (step @ total) (g : {g : int | 0 <= g && g <= 14}) : {u : unit | kind_area z a n k (g + 1)
        = kind_area z a n k g + (if terrain g = k then Zone.area z a g n else 0)} = kind_area_def z a n k (g + 1) in
    kind_area_def z a n k 0; step 0; step 1; step 2; step 3; step 4; step 5; step 6; step 7; step 8; step 9;
    step 10; step 11; step 12; step 13; step 14;
    Terrain_laws.terrain_is 0; Terrain_laws.terrain_is 1; Terrain_laws.terrain_is 2; Terrain_laws.terrain_is 3;
    Terrain_laws.terrain_is 4; Terrain_laws.terrain_is 5; Terrain_laws.terrain_is 6; Terrain_laws.terrain_is 7;
    Terrain_laws.terrain_is 8; Terrain_laws.terrain_is 9; Terrain_laws.terrain_is 10; Terrain_laws.terrain_is 11;
    Terrain_laws.terrain_is 12; Terrain_laws.terrain_is 13; Terrain_laws.terrain_is 14 in
  one 0; one 1; one 2; one 3; one 4

(* The parts of a side, by class: barren land 7, two crops 10, shrub 12, one crop in kharif 8, in
   another season 9, trees 6 and plantation 13, three crops 11. *)
let (side_order @ total) (own : bool) (empty : bool) (z : Zone.rows) (a : Zone.areas) (p : int iarray)
    (w : {w : int | side_parts own empty z a p w}) (n : {n : int | n = Iarray.length z}) :
    {u : unit | item p 0 = Zone.area z a (group 7) n && item p 1 = Zone.area z a (group 10) n
      && item p 2 = Zone.area z a (group 12) n && item p 3 = Zone.area z a (group 8) n
      && item p 4 = Zone.area z a (group 9) n && item p 5 = Zone.area z a (group 6) n
      && item p 6 = Zone.area z a (group 11) n && group 13 = group 6} =
  side_parts_def own empty z a p w;
  Terrain_laws.group_is 7; Terrain_laws.group_is 10; Terrain_laws.group_is 12; Terrain_laws.group_is 8;
  Terrain_laws.group_is 9; Terrain_laws.group_is 6; Terrain_laws.group_is 11; Terrain_laws.group_is 13

module Quotient = struct
  open Bigint
  (* q <= 10,000 p / w < q + 1 *)
  let[@def] is (p : int) (w : int) (q : int) =
    of_int q * of_int w <= of_int 10_000 * of_int p && of_int 10_000 * of_int p < of_int q * of_int w + of_int w
end

let (share_is @ total) (p : {p : int | 0 <= p && p <= 400_000_000_000_000}) (w : int) (q : {q : int | share p w q}) :
    {u : unit | if 0 < w then Quotient.is p w q else q = -1} =
  share_def p w q; Shares.is_share_def Rounding.Down Shares.Per_ten_thousand p w (-1) q;
  Shares.scaled_def Shares.Per_ten_thousand p; Rounding.rounds_def Rounding.Down (p * 10_000) w q;
  Rounding.Exact.down_def (p * 10_000) w q; Quotient.is_def p w q

(* Each share is that of the part in the same place, also when there is no land. *)
let rec (in_place @ total) (p : int iarray) (w : int) (x : int iarray) (n : {n : natural | all_shares p w x n})
    (j : {j : int | 0 <= j && j < n}) : {u : unit | share (item p j) w (item x j)} =
  all_shares_def p w x n;
  if j = n - 1 then () else in_place p w x (n - 1) j
[@@decreases let n : int = n in n]

(* {1 Distance} *)

(* One square for each share, and for slopes those of barren land, shrub and trees. *)
let (distance_is @ total) (x : int iarray) (c : int iarray) :
    {u : unit | distance true x c 3
        = square (item x 0 - item c 0) + square (item x 2 - item c 1) + square (item x 5 - item c 2)
      && distance false x c 5 = square (item x 0 - item c 0) + square (item x 1 - item c 1)
        + square (item x 2 - item c 2) + square (item x 3 - item c 3) + square (item x 4 - item c 4)
      && distance false x c 7 = distance false x c 5 + square (item x 5 - item c 5) + square (item x 6 - item c 6)} =
  distance_def true x c 0; distance_def true x c 1; distance_def true x c 2; distance_def true x c 3;
  place_def true 0; place_def true 1; place_def true 2;
  distance_def false x c 0; distance_def false x c 1; distance_def false x c 2; distance_def false x c 3;
  distance_def false x c 4; distance_def false x c 5; distance_def false x c 6; distance_def false x c 7;
  place_def false 0; place_def false 1; place_def false 2; place_def false 3; place_def false 4;
  place_def false 5; place_def false 6

(* {1 Slack} *)

let[@def] size_of (x : int) = if x < 0 then - x else x

(* What one more share adds: how far [d] is above [c], twice, how far the share is from both,
   and 2. So the slack of [c] over [d] is not that of [d] over [c]. *)
let (slack_is @ total) (slopes : bool) (x : int iarray) (c : int iarray) (d : int iarray) (n : {n : int | 0 < n && n <= 7})
    (y : {y : int | y = item x (place slopes (n - 1)) && 0 <= y && y <= 10_000})
    (a : {a : int | a = item c (n - 1) && 0 <= a && a <= 10_000}) (b : {b : int | b = item d (n - 1) && 0 <= b && b <= 10_000}) :
    {u : unit | slack slopes x c d 0 = 0
      && slack slopes x c d n = slack slopes x c d (n - 1) + (b - a + size_of (b - a) + size_of (y - a) + size_of (y - b) + 2)} =
  slack_def slopes x c d n; slack_def slopes x c d 0; size_of_def (b - a); size_of_def (y - a); size_of_def (y - b)

module Lead = struct
  open Bigint
  let[@def] times (x : t) = x * x
  (* What one share adds to the lead of [a] over [b]: how much farther [y] is from [b], squared. *)
  let[@def] gain (y : t) (a : t) (b : t) = times (y - b) - times (y - a)
  let[@def] stretched (x : t) (k : int) =
    times (of_int 10 * x + of_int k) = of_int 100 * times x + of_int 20 * (of_int k * x) + of_int k * of_int k
  (* A hundred times the lead less the slack is at most the lead of the same numbers in tenths. *)
  let[@def] covered (s : int) (y : int) (a : int) (b : int) (y' : int) (a' : int) (b' : int) =
    of_int 100 * gain (of_int y) (of_int a) (of_int b) - of_int 100 * of_int s <= gain (of_int y') (of_int a') (of_int b')
end

let (stretch @ total) (x : Bigint.t) (k : {k : int | k = -5 || k = 5 || k = 15}) : {u : unit | Lead.stretched x k} =
  Lead.stretched_def x k; Lead.times_def x; Lead.times_def Bigint.(of_int 10 * x + of_int k)

(* Why this is enough, for one share. In tenths, the exact share is [e] above [y], and the exact
   centres are [p] and [q] from [a] and [b]. The lead then loses at most the slack. This is for the
   ends of their ranges; [program_safe] in Lean has all values between them, and all shares. *)
let (slack_covers @ total) (y : {y : int | 0 <= y && y <= 10_000}) (a : {a : int | 0 <= a && a <= 10_000})
    (b : {b : int | 0 <= b && b <= 10_000}) (e : {e : int | e = 0 || e = 10}) (p : {p : int | p = 5 || p = -5})
    (q : {q : int | q = 5 || q = -5}) (s : {s : int | s = b - a + size_of (b - a) + size_of (y - a) + size_of (y - b) + 2})
    (y' : {v : int | v = 10 * y + e}) (a' : {v : int | v = 10 * a + p}) (b' : {v : int | v = 10 * b + q}) :
    {u : unit | Lead.covered s y a b y' a' b'} =
  size_of_def (b - a); size_of_def (y - a); size_of_def (y - b);
  Lead.covered_def s y a b y' a' b';
  let u : {k : int | k = e - q} = e - q and v : {k : int | k = e - p} = e - p in
  let open Bigint in
  Lead.gain_def (of_int y) (of_int a) (of_int b); Lead.gain_def (of_int y') (of_int a') (of_int b');
  stretch (of_int y - of_int b) u; stretch (of_int y - of_int a) v;
  Lead.stretched_def (of_int y - of_int b) u; Lead.stretched_def (of_int y - of_int a) v

(* The slack of centre [k] over centre [i] has [k] first. *)
let (slack_to_is @ total) (slopes : bool) (x : int iarray) (cs : points) (k : {k : int | 0 <= k && k < Iarray.length cs})
    (i : {i : int | 0 <= i && i < Iarray.length cs}) (c : {c : int iarray | c === Iarray.Refined.get cs k})
    (d : {d : int iarray | d === Iarray.Refined.get cs i}) :
    {u : unit | slack_to slopes x cs k i = slack slopes x c d (Iarray.length c)} =
  slack_to_def slopes x cs k i

(* A centre that leads over each other one by more than the slack is safe. [Terrain_laws.each_lead] is
   the other direction. *)
let rec (then_safe @ total) (slopes : bool) (x : int iarray) (cs : points) (k : int) (n : natural)
    (leads : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | i = k
      || slack_to slopes x cs k i < far slopes x cs i - far slopes x cs k}) @ total) :
    {u : unit | safe slopes x cs k n} =
  safe_def slopes x cs k n;
  if n = 0 then () else begin
    let m : {m : natural | m = n - 1} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | i = k
      || slack_to slopes x cs k i < far slopes x cs i - far slopes x cs k} = leads i in
    leads m; then_safe slopes x cs k m fewer
  end
[@@decreases let n : int = n in n]

(* {1 What is asked for} *)

(* A side gets a label when the watershed is larger than the least area and the terrain label is on
   the list, at some place [j]. *)
let (then_asked @ total) (r : rule) (size : {s : int | r.least < s}) (list : int iarray)
    (j : {j : int | 0 <= j && j < Iarray.length list && 0 <= item list j}) :
    {u : unit | asked r size (item list j) list} =
  asked_def r size (item list j) list; Mode.on_the_list list (Iarray.length list) j

let rec (find @ total) (list : int iarray) (label : int) (n : {n : natural | Mode.listed list label n}) :
    {j : int | 0 <= j && j < n && item list j = label} =
  Mode.listed_def list label n;
  if n = 0 then 0 else if item list (n - 1) = label then n - 1 else find list label (n - 1)
[@@decreases let n : int = n in n]

let (only_asked @ total) (r : rule) (size : int) (label : int) (list : {l : int iarray | asked r size label l}) :
    {j : int | r.least < size && 0 <= label && 0 <= j && j < Iarray.length list && item list j = label} =
  asked_def r size label list; find list label (Iarray.length list)

(* {1 What is accepted} *)

let rec (then_coordinates @ total) (c : int iarray) (n : natural)
    (good : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | 0 <= item c j && item c j <= 10_000}) @ total) :
    {u : unit | coordinates c n} =
  coordinates_def c n;
  if n = 0 then () else begin
    let m : {m : natural | m = n - 1} = n - 1 in
    let (fewer @ total) (j : {j : int | 0 <= j && j < m}) : {u : unit | 0 <= item c j && item c j <= 10_000} = good j in
    good m; then_coordinates c m fewer
  end
[@@decreases let n : int = n in n]

let (then_point @ total) (size : natural) (cs : points) (i : {i : int | 0 <= i && i < Iarray.length cs})
    (c : {c : int iarray | c === Iarray.Refined.get cs i && Iarray.length c = size})
    (good : ((j : {j : int | 0 <= j && j < size}) -> {u : unit | 0 <= item c j && item c j <= 10_000}) @ total) :
    {u : unit | good_point size cs i} =
  good_point_def size cs i; then_coordinates c size good

let rec (then_points @ total) (size : int) (cs : points) (n : natural)
    (good : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | good_point size cs i}) @ total) :
    {u : unit | good_points size cs n} =
  good_points_def size cs n;
  if n = 0 then () else begin
    let m : {m : natural | m = n - 1} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | good_point size cs i} = good i in
    good m; then_points size cs m fewer
  end
[@@decreases let n : int = n in n]

let (then_table @ total) (size : int) (cs : {cs : points | 1 <= Iarray.length cs && Iarray.length cs <= 100})
    (good : ((i : {i : int | 0 <= i && i < Iarray.length cs}) -> {u : unit | good_point size cs i}) @ total) :
    {u : unit | good_table size cs} =
  good_table_def size cs;
  let n : {n : int | n = Iarray.length cs && 0 <= n} = Iarray.length cs in
  let (each @ total) (i : {i : int | 0 <= i && i < n}) : {u : unit | good_point size cs i} = good i in
  then_points size cs n each

let rec (then_labels @ total) (size : int) (list : int iarray) (n : natural)
    (good : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | 0 <= item list j && item list j < size}) @ total) :
    {u : unit | labels_of size list n} =
  labels_of_def size list n;
  if n = 0 then () else begin
    let m : {m : natural | m = n - 1} = n - 1 in
    let (fewer @ total) (j : {j : int | 0 <= j && j < m}) : {u : unit | 0 <= item list j && item list j < size} = good j in
    good m; then_labels size list m fewer
  end
[@@decreases let n : int = n in n]

let rec (only_labels @ total) (size : int) (list : int iarray) (n : {n : natural | labels_of size list n})
    (j : {j : int | 0 <= j && j < n}) : {u : unit | 0 <= item list j && item list j < size} =
  labels_of_def size list n;
  if j = n - 1 then () else only_labels size list (n - 1) j
[@@decreases let n : int = n in n]

(* The four maps of the land cover have pixels at the same places. *)
let[@def] alike (m : maps) (r : int) (i : int) =
  width m.a r = width m.relief r && width m.b r = width m.relief r && width m.c r = width m.relief r
  && (at m.relief r i = 15) = (at m.a r i = 15) && (at m.relief r i = 15) = (at m.b r i = 15)
  && (at m.relief r i = 15) = (at m.c r i = 15)

let rec (then_row @ total) (m : maps) (r : int) (n : natural)
    (good : ((r : int) -> ((i : int) -> {u : unit | alike m r i}) @ total) @ total) : {u : unit | row_agrees m r n} =
  row_agrees_def m r n;
  if n = 0 then () else begin
    (good r) (n - 1); alike_def m r (n - 1); agree_def m r (n - 1); then_row m r (n - 1) good
  end
[@@decreases let n : int = n in n]

let rec (then_rows @ total) (m : maps) (n : natural)
    (good : ((r : int) -> ((i : int) -> {u : unit | alike m r i}) @ total) @ total) : {u : unit | rows_agree m n} =
  rows_agree_def m n;
  if n = 0 then () else begin
    let r = n - 1 in
    (good r) 0; alike_def m r 0; width_range m.relief r; then_row m r (width m.relief r) good; then_rows m r good
  end
[@@decreases let n : int = n in n]

(* Everything that is accepted, apart from the pixels and the numbers in the lists. *)
let[@def] sizes (c : centres) (m : maps) =
  Iarray.length m.a = Iarray.length m.relief && Iarray.length m.b = Iarray.length m.relief
  && Iarray.length m.c = Iarray.length m.relief && Iarray.length m.ground = Iarray.length m.relief
  && Iarray.length m.forms_ground = Iarray.length m.forms
  && Laws.below m.forms m.forms_ground 15 (Iarray.length m.forms) <= 400_000_000_000_000
  && Laws.below m.relief m.ground 15 (Iarray.length m.relief) <= 400_000_000_000_000
  && good_table 5 c.of_terrain && good_table 7 c.of_plains && good_table 3 c.of_slopes

(* Such input is accepted when the maps are alike and the lists have labels of the terrain. *)
let (then_accepted @ total) (c : centres) (m : {m : maps | sizes c m})
    (good : ((r : int) -> ((i : int) -> {u : unit | alike m r i}) @ total) @ total)
    (plains : ((j : {j : int | 0 <= j && j < Iarray.length c.with_plains}) ->
      {u : unit | 0 <= item c.with_plains j && item c.with_plains j < Iarray.length c.of_terrain}) @ total)
    (slopes : ((j : {j : int | 0 <= j && j < Iarray.length c.with_slopes}) ->
      {u : unit | 0 <= item c.with_slopes j && item c.with_slopes j < Iarray.length c.of_terrain}) @ total) :
    {u : unit | accepted c m} =
  accepted_def c m; good_centres_def c; shaped_def m; small_def m.forms m.forms_ground; small_def m.relief m.ground;
  sizes_def c m; then_rows m (Iarray.length m.relief) good;
  let size : {n : int | n = Iarray.length c.of_terrain} = Iarray.length c.of_terrain in
  let n_plains : {n : natural | n = Iarray.length c.with_plains} = Iarray.length c.with_plains in
  let (p @ total) (j : {j : int | 0 <= j && j < n_plains}) :
      {u : unit | 0 <= item c.with_plains j && item c.with_plains j < size} = plains j in
  then_labels size c.with_plains n_plains p;
  let n_slopes : {n : natural | n = Iarray.length c.with_slopes} = Iarray.length c.with_slopes in
  let (s @ total) (j : {j : int | 0 <= j && j < n_slopes}) :
      {u : unit | 0 <= item c.with_slopes j && item c.with_slopes j < size} = slopes j in
  then_labels size c.with_slopes n_slopes s

(* And only then: for any row [r] and pixel [i], and any place [j] of a list. *)
let (only_accepted @ total) (c : centres) (m : {m : maps | accepted c m}) (r : int) (i : int) (j : natural) :
    {u : unit | sizes c m && alike m r i
      && (Iarray.length c.with_plains <= j || (0 <= item c.with_plains j && item c.with_plains j < Iarray.length c.of_terrain))
      && (Iarray.length c.with_slopes <= j || (0 <= item c.with_slopes j && item c.with_slopes j < Iarray.length c.of_terrain))} =
  accepted_def c m; good_centres_def c; shaped_def m; small_def m.forms m.forms_ground; small_def m.relief m.ground;
  sizes_def c m; alike_def m r i;
  let n = Iarray.length m.relief in
  if 0 <= r && r < n then begin
    agreed m n r; width_range m.relief r;
    if 0 <= i && i < width m.relief r then begin row_agreed m r (width m.relief r) i; agree_def m r i end
    else begin beyond m.relief r i; beyond m.a r i; beyond m.b r i; beyond m.c r i end
  end else begin
    width_def m.relief r; width_def m.a r; width_def m.b r; width_def m.c r;
    beyond m.relief r i; beyond m.a r i; beyond m.b r i; beyond m.c r i
  end;
  if j < Iarray.length c.with_plains then only_labels (Iarray.length c.of_terrain) c.with_plains (Iarray.length c.with_plains) j else ();
  if j < Iarray.length c.with_slopes then only_labels (Iarray.length c.of_terrain) c.with_slopes (Iarray.length c.with_slopes) j else ()

(* {1 What an answer says} *)

let rec (each_minus @ total) (a : int iarray) (n : {n : natural | all_minus_one a n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | item a j = -1} =
  all_minus_one_def a n;
  if j = n - 1 then () else each_minus a (n - 1) j
[@@decreases let n : int = n in n]

(* The five or seven places [j] and all other numbers of a refusal. *)
let[@def] empty_figures (n : int) (f : figures) (j : int) =
  Iarray.length f.parts = n && Iarray.length f.shares = n
  && (not (0 <= j && j < n) || (item f.parts j = -1 && item f.shares j = -1))
  && f.whole = -1 && f.total = -1 && f.label = -1 && f.gap = -1 && f.slack = -1 && f.safe = false

let (blank_is @ total) (n : natural) (f : {f : figures | blank n f}) (j : int) : {u : unit | empty_figures n f j} =
  blank_def n f; empty_figures_def n f j;
  if 0 <= j && j < n then begin each_minus f.parts n j; each_minus f.shares n j end else ()

(* The status is 0, 1 or 2, and 1 exactly when the input is not accepted. Without an answer there is
   no number that could be taken for one. *)
let (refusal_is @ total) (r : rule) (c : centres) (m : maps) (size : int) (o : {o : outcome | right r c m size o}) (j : int) :
    {u : unit | 0 <= o.status && o.status <= 2 && (o.status = 1) = not (accepted c m)
      && (o.status = 0 || (empty_figures 5 o.terrain j && empty_figures 7 o.plains j && empty_figures 7 o.slopes j))} =
  right_def r c m size o;
  if o.status = 0 then () else begin blank_is 5 o.terrain j; blank_is 7 o.plains j; blank_is 7 o.slopes j end

(* What is said about a label: which centre, how far ahead, and what rounding could take. *)
let[@def] told (slopes : bool) (cs : points) (f : figures) =
  f.label = nearest slopes f.shares cs && f.gap = gap slopes f.shares cs f.label
  && f.slack = slack_to slopes f.shares cs f.label (second slopes f.shares cs f.label)

let[@def] leads (slopes : bool) (cs : points) (f : figures) = safe slopes f.shares cs f.label (Iarray.length cs)

(* A side, with [t] the terrain. It has a label exactly when one is asked for and there is land. The
   side is safe in three cases: the watershed is not above the least area; no land has a landform;
   or the terrain is safe and either no label is asked for, or there is no land to divide by, or the
   label leads by enough itself. This is `safeSide` of [Envspec.Terrain] in Lean, where [side_safe]
   proves that the label, or that there is none, is then the same without any rounding. *)
let[@def] side_told (slopes : bool) (r : rule) (cs : points) (list : int iarray) (size : int) (t : figures) (f : figures) =
  (0 <= f.label) = (asked r size t.label list && 0 < f.whole)
  && (if 0 <= f.label then told slopes cs f else f.label = -1)
  && f.safe = (size <= r.least || t.whole <= 0
      || (t.safe && (not (asked r size t.label list) || f.whole <= 0 || leads slopes cs f)))

let (side_is @ total) (s : side) (r : rule) (cs : points) (list : int iarray) (m : maps) (size : int) (t : figures)
    (z : Zone.rows) (f : {f : figures | (t.safe || 0 < t.whole) && (0 < t.whole || t.label = -1) && side_right s r cs list m size t.label t.safe z f})
    (i : {i : int | promised (match s with Plains -> false | Slopes -> true) cs (asked r size t.label list) f i}) :
    {u : unit | side_told (match s with Plains -> false | Slopes -> true) r cs list size t f} =
  let b : {b : bool | b = (match s with Plains -> false | Slopes -> true)} = match s with Plains -> false | Slopes -> true in
  side_right_def s r cs list m size t.label t.safe z f; promised_def b cs (asked r size t.label list) f i;
  figured_def b cs (r.least < size) (asked r size t.label list) t.safe f;
  asked_def r size t.label list; side_told_def b r cs list size t f; told_def b cs f; leads_def b cs f

let (labels_are @ total) (r : rule) (c : centres) (m : maps) (size : int)
    (o : {o : outcome | right r c m size o && o.status = 0}) :
    {u : unit | (0 <= o.terrain.label) = (0 < o.terrain.whole)
      && (if 0 <= o.terrain.label then told false c.of_terrain o.terrain && o.terrain.safe = leads false c.of_terrain o.terrain
          else o.terrain.label = -1 && o.terrain.safe)
      && side_told false r c.of_plains c.with_plains size o.terrain o.plains
      && side_told true r c.of_slopes c.with_slopes size o.terrain o.slopes} =
  let t = o.terrain in
  right_def r c m size o; promises r c m size o 0;
  promised_def false c.of_terrain true t 0; figured_def false c.of_terrain true true true t;
  told_def false c.of_terrain t; leads_def false c.of_terrain t;
  side_is Plains r c.of_plains c.with_plains m size t o.plains_zone o.plains 0;
  side_is Slopes r c.of_slopes c.with_slopes m size t o.slopes_zone o.slopes 0

(* With two zones that have their codes, input that is accepted gets an answer. *)
let (answered @ total) (r : rule) (c : centres) (m : {m : maps | accepted c m}) (size : int)
    (p : {z : Zone.rows | holds Plains r.tie m z}) (s : {z : Zone.rows | holds Slopes r.tie m z}) :
    {o : outcome | o === labels_from r c m size p s && o.status = 0 && right r c m size o} =
  labels_from r c m size p s
