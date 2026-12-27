(* What follows from [Terrain_spec]. *)
open Values
open Terrain_spec

(* {1 Kinds and groups} *)

(* The landforms of each kind, listed by kind. Every other number is no landform. *)
let (terrain_is @ total) (l : int) :
    {u : unit | (terrain l = 0) = (l = 6) && (terrain l = 1) = (l = 5)
      && (terrain l = 2) = (l = 3 || l = 7 || l = 10 || l = 11)
      && (terrain l = 3) = (l = 1 || l = 2 || l = 4 || l = 9)
      && (terrain l = 4) = (l = 8) && (terrain l = -1) = (l < 1 || 11 < l)} =
  let t = { Codes.first = 1; answers = kinds; other = -1 } in
  terrain_def l; Codes.answer_def t l; Codes.listed_def t l

(* The classes of each group, listed by group. *)
let (group_is @ total) (k : int) :
    {u : unit | (group k = 1) = (k = 7) && (group k = 2) = (k = 10) && (group k = 3) = (k = 12)
      && (group k = 4) = (k = 8) && (group k = 5) = (k = 9) && (group k = 6) = (k = 6 || k = 13)
      && (group k = 7) = (k = 11) && (group k = 8) = (1 <= k && k <= 5)
      && (group k = 11) = (k < 1 || 13 < k)} =
  let t = { Codes.first = 1; answers = members; other = 11 } in
  group_def k; Codes.answer_def t k; Codes.listed_def t k

(* {1 One class for three years} *)

let[@def] kept (v : int) = if 1 <= v && v <= 13 then v else 0
let[@def] lower (a : int) (b : int) = if a = 0 then b else if b = 0 then a else if a <= b then a else b
let[@def] last (a : int) (b : int) (c : int) = if c <> 0 then c else if b <> 0 then b else a

(* The same rule told by cases and without counting votes. *)
let[@def] by_cases (tie : tie) (x : int) (y : int) (z : int) =
  let a : int = kept x in
  let b : int = kept y in
  let c : int = kept z in
  if a <> 0 && (a = b || a = c) then a
  else if b <> 0 && b = c then b
  else match tie with
  | Lowest -> lower (lower a b) c
  | Latest -> last a b c
  | Nothing -> if (a = 0 && b = 0) || (a = 0 && c = 0) || (b = 0 && c = 0) then last a b c else 0

let[@def] same (a : int) (b : int) = if a = b then 1 else 0

let[@def] votes (a : int) (b : int) (c : int) (g : int) = same a g + same b g + same c g

let (votes_of_three @ total) (a : int) (b : int) (c : int) (g : int) :
    {u : unit | Mode.votes (three a b c) g 3 = votes a b c g} =
  let y = three a b c in
  Mode.votes_def y g 3; Mode.votes_def y g 2; Mode.votes_def y g 1; Mode.votes_def y g 0;
  votes_def a b c g; same_def a g; same_def b g; same_def c g

(* [m] wins against the class [v]: more votes, or as many and before it in the order. *)
let[@def] wins (down : bool) (a : int) (b : int) (c : int) (m : int) (v : int) =
  kept v = 0
  || (kept m <> 0 && (votes a b c v < votes a b c m
    || (votes a b c v = votes a b c m && (if down then v <= m else m <= v))))

(* The most frequent class is one of the three years, or 0, and wins against all three. *)
let (most @ total) (down : bool) (a : int) (b : int) (c : int) :
    {m : int | m = Mode.mode (three a b c) (if down then downward else upward) 0
      && ((m = 0 && kept a = 0 && kept b = 0 && kept c = 0)
        || (kept m = m && m <> 0 && (m = a || m = b || m = c)))
      && wins down a b c m a && wins down a b c m b && wins down a b c m c} =
  let y = three a b c in
  let o : {o : int iarray | o === (if down then downward else upward)} = if down then downward else upward in
  let m : {m : int | m = Mode.mode y o 0} = Mode.mode y o 0 in
  let w : {w : int | w = Mode.winner y o 13} = Mode.winner y o 13 in
  Mode.mode_def y o 0; Mode.winner_range y o 13;
  let (at @ total) (k : {k : int | 0 <= k && k < 13}) :
      {u : unit | item o k = (if down then 13 - k else k + 1) && Mode.votes_for y o k = votes a b c (item o k)} =
    Mode.votes_for_def y o k; votes_of_three a b c (item o k) in
  if 0 <= w then at w else ();
  let (seen @ total) (v : {v : int | v = a || v = b || v = c}) :
      {u : unit | wins down a b c m v && (kept v = 0 || 0 <= w)} =
    wins_def down a b c m v; kept_def v; kept_def m;
    votes_def a b c v; same_def a v; same_def b v; same_def c v;
    if 1 <= v && v <= 13 then begin
      let k : {k : int | 0 <= k && k < 13 && k = (if down then 13 - v else v - 1)} =
        if down then 13 - v else v - 1 in
      at k; Mode.most_frequent y o 0 k
    end else () in
  seen a; seen b; seen c;
  kept_def m; votes_def a b c m; same_def a m; same_def b m; same_def c m;
  m

(* The place of the class with the most votes, and of the latest such year. *)
let (latest_place @ total) (a : int) (b : int) (c : int) :
    {i : int | i = Mode.mode_place classes (three a b c) recent
      && ((i = -1 && kept a = 0 && kept b = 0 && kept c = 0)
        || (0 <= i && i < 3 && kept (item (three a b c) i) = item (three a b c) i && item (three a b c) i <> 0))
      && (kept a = 0 || votes a b c a < votes a b c (item (three a b c) i)
        || (votes a b c a = votes a b c (item (three a b c) i) && 0 <= i))
      && (kept b = 0 || votes a b c b < votes a b c (item (three a b c) i)
        || (votes a b c b = votes a b c (item (three a b c) i) && 1 <= i))
      && (kept c = 0 || votes a b c c < votes a b c (item (three a b c) i)
        || (votes a b c c = votes a b c (item (three a b c) i) && 2 <= i))} =
  let y = three a b c in
  let r = classes in
  let score = Mode.support r y in
  let key = item recent in
  let i : {i : int | i = Mode.mode_place r y recent} = Mode.mode_place r y recent in
  Mode.mode_place_def r y recent; Mode.by_votes_def ();
  Best.best_range (Mode.by_votes ()) score key 3;
  present_def (Mode.by_votes ()).range (score i);
  Mode.support_def r y i;
  let (of_place @ total) (j : {j : int | 0 <= j && j < 3}) :
      {u : unit | known r y j = (kept (item y j) <> 0)
        && (not (known r y j) || (0 < Mode.support r y j && Mode.support r y j = votes a b c (item y j)))} =
    known_def r y j; present_def r (item y j); kept_def (item y j);
    if known r y j then begin Mode.known_votes r y j; votes_of_three a b c (item y j) end else () in
  let (seen @ total) (j : {j : int | 0 <= j && j < 3}) :
      {u : unit | kept (item y j) = 0 || (0 <= i && i < 3
        && (votes a b c (item y j) < votes a b c (item y i)
          || (votes a b c (item y j) = votes a b c (item y i) && j <= i)))} =
    of_place j;
    if known r y j then begin Mode.place_means r y recent j i; of_place i end else () in
  seen 0; seen 1; seen 2;
  if 0 <= i then begin known_def r y i; of_place i; kept_def (item y i) end else ();
  i

(* The definition by votes and the one by cases agree, for each way to end a tie. *)
let (usual_cases @ total) (tie : tie) (a : int) (b : int) (c : int) :
    {u : unit | usual tie a b c = by_cases tie a b c} =
  let (facts @ total) (m : int) :
      {u : unit | votes a b c m = same a m + same b m + same c m
        && same a m = (if a = m then 1 else 0) && same b m = (if b = m then 1 else 0)
        && same c m = (if c = m then 1 else 0)} =
    votes_def a b c m; same_def a m; same_def b m; same_def c m in
  usual_def tie a b c; by_cases_def tie a b c; kept_def a; kept_def b; kept_def c;
  lower_def (kept a) (kept b); lower_def (lower (kept a) (kept b)) (kept c);
  last_def (kept a) (kept b) (kept c);
  facts a; facts b; facts c;
  match tie with
  | Lowest ->
    let m = most false a b c in
    facts m; kept_def m;
    wins_def false a b c m a; wins_def false a b c m b; wins_def false a b c m c
  | Latest ->
    let i = latest_place a b c in
    let y = three a b c in
    facts (item y i); kept_def (item y i)
  | Nothing ->
    let m = most false a b c in
    let l = most true a b c in
    facts m; kept_def m; facts l; kept_def l;
    wins_def false a b c m a; wins_def false a b c m b; wins_def false a b c m c;
    wins_def true a b c l a; wins_def true a b c l b; wins_def true a b c l c

(* A class of two of the three years is the class, however ties end. *)
let (usual_two @ total) (tie : tie) (a : {a : int | 1 <= a && a <= 13}) (c : int) :
    {u : unit | usual tie a a c = a && usual tie a c a = a && usual tie c a a = a} =
  usual_cases tie a a c; usual_cases tie a c a; usual_cases tie c a a;
  by_cases_def tie a a c; by_cases_def tie a c a; by_cases_def tie c a a; kept_def a; kept_def c

(* One year with a class is enough, and three years without one give none. *)
let (usual_one @ total) (tie : tie) (a : int) (b : {b : int | b < 1 || 13 < b}) (c : {c : int | c < 1 || 13 < c}) :
    {u : unit | usual tie a b c = kept a && usual tie b a c = kept a && usual tie b c a = kept a} =
  usual_cases tie a b c; usual_cases tie b a c; usual_cases tie b c a;
  by_cases_def tie a b c; by_cases_def tie b a c; by_cases_def tie b c a;
  kept_def a; kept_def b; kept_def c;
  lower_def (kept a) 0; lower_def 0 (kept a); lower_def 0 0; lower_def (kept a) 0;
  last_def (kept a) 0 0; last_def 0 (kept a) 0; last_def 0 0 (kept a)

(* Three different classes: the smallest, the latest, or none. *)
let (usual_tie @ total) (a : {a : int | 1 <= a && a <= 13}) (b : {b : int | 1 <= b && b <= 13 && b <> a})
    (c : {c : int | 1 <= c && c <= 13 && c <> a && c <> b}) :
    {u : unit | usual Latest a b c = c && usual Nothing a b c = 0
      && usual Lowest a b c <= a && usual Lowest a b c <= b && usual Lowest a b c <= c
      && (usual Lowest a b c = a || usual Lowest a b c = b || usual Lowest a b c = c)} =
  usual_cases Latest a b c; usual_cases Nothing a b c; usual_cases Lowest a b c;
  by_cases_def Latest a b c; by_cases_def Nothing a b c; by_cases_def Lowest a b c;
  kept_def a; kept_def b; kept_def c; lower_def a b; lower_def (lower a b) c; last_def a b c

(* {1 The code of a pixel} *)

(* A pixel has one of the codes 1 to 15, and 15 exactly outside. *)
let (code_range @ total) (side : side) (tie : tie) (inside : bool) (l : int) (a : int) (b : int) (c : int) :
    {u : unit | 1 <= code side tie inside l a b c && code side tie inside l a b c <= 15
      && (code side tie inside l a b c = 15) = not inside} =
  code_def side tie inside l a b c; terrain_is l; group_is (usual tie a b c)

(* The landform with plains and slopes exchanged. *)
let[@def] mirror (l : int) = if l = 5 then 6 else if l = 6 then 5 else l

(* Plains and slopes exchanged give the other side, code by code. *)
let (swapped @ total) (tie : tie) (inside : bool) (l : int) (a : int) (b : int) (c : int) :
    {u : unit | code Slopes tie inside (mirror l) a b c = code Plains tie inside l a b c
      && code Plains tie inside (mirror l) a b c = code Slopes tie inside l a b c} =
  code_def Slopes tie inside (mirror l) a b c; code_def Plains tie inside l a b c;
  code_def Plains tie inside (mirror l) a b c; code_def Slopes tie inside l a b c;
  mirror_def l; terrain_is l; terrain_is (mirror l)

(* The code belongs to this side, or to the other one. *)
let[@def] here (g : int) = (1 <= g && g <= 8) || g = 11 || g = 12
let[@def] there (g : int) = g = 9 || g = 13

(* Ground of one side is the other side for the other, and only plains and slopes are either.
   Ground without a landform has a code of its own. *)
let (two_sides @ total) (tie : tie) (l : int) (a : int) (b : int) (c : int) :
    {u : unit | here (code Plains tie true l a b c) = (l = 5) && there (code Plains tie true l a b c) = (l = 6)
      && here (code Slopes tie true l a b c) = (l = 6) && there (code Slopes tie true l a b c) = (l = 5)
      && (code Plains tie true l a b c = 14) = (l < 1 || 11 < l)
      && (code Slopes tie true l a b c = 14) = (l < 1 || 11 < l)} =
  code_def Plains tie true l a b c; code_def Slopes tie true l a b c; terrain_is l;
  here_def (code Plains tie true l a b c); there_def (code Plains tie true l a b c);
  here_def (code Slopes tie true l a b c); there_def (code Slopes tie true l a b c);
  group_is (usual tie a b c)

(* Plains or slopes without a class: 12 and 13 when no year has one, 11 when a tie gives none. *)
let (no_class @ total) (side : side) (tie : tie) (l : {l : int | l = 5 || l = 6}) (a : int) (b : int) (c : int) :
    {u : unit | (code side tie true l a b c = 12 || code side tie true l a b c = 13)
        = (not (is_class a) && not (is_class b) && not (is_class c))
      && (code side tie true l a b c <> 11 || (tie === Nothing && usual tie a b c = 0))} =
  code_def side tie true l a b c; terrain_is l; group_is (usual tie a b c);
  is_class_def a; is_class_def b; is_class_def c; usual_cases tie a b c; by_cases_def tie a b c;
  kept_def a; kept_def b; kept_def c; lower_def (kept a) (kept b); lower_def (lower (kept a) (kept b)) (kept c);
  last_def (kept a) (kept b) (kept c)

(* Values of the maps and the codes that [Zone.meaning] gives them count alike. *)
let (code_meaning @ total) (side : side) (tie : tie) (l : int) (a : int) (b : int) (c : int) :
    {u : unit | code side tie true (Zone.meaning true l) (Zone.meaning true a) (Zone.meaning true b) (Zone.meaning true c)
      = code side tie true l a b c} =
  Zone.meaning_def true l; Zone.meaning_def true a; Zone.meaning_def true b; Zone.meaning_def true c;
  let l' = Zone.meaning true l in let a' = Zone.meaning true a in
  let b' = Zone.meaning true b in let c' = Zone.meaning true c in
  code_def side tie true l' a' b' c'; code_def side tie true l a b c;
  terrain_is l; terrain_is l'; terrain_def l; terrain_def l';
  is_class_def a; is_class_def b; is_class_def c; is_class_def a'; is_class_def b'; is_class_def c';
  usual_cases tie a b c; usual_cases tie a' b' c'; by_cases_def tie a b c; by_cases_def tie a' b' c';
  kept_def a; kept_def b; kept_def c; kept_def a'; kept_def b'; kept_def c'

(* [Zone.meaning] leaves a code as it is. *)
let (meaning_code @ total) (side : side) (tie : tie) (inside : bool) (l : int) (a : int) (b : int) (c : int) :
    {u : unit | Zone.meaning inside (code side tie inside l a b c) = code side tie inside l a b c} =
  code_range side tie inside l a b c; Zone.meaning_def inside (code side tie inside l a b c)

(* {1 Areas} *)

type height = {n : int | 0 <= n && n <= 40_000}
type codes = {g : int | 0 <= g && g <= 15}

let rec (kind_range @ total) (z : Zone.rows) (a : Zone.areas) (n : height) (k : int) (g : codes) :
    {u : unit | 0 <= kind_area z a n k g && kind_area z a n k g <= Laws.below z a g n} =
  kind_area_def z a n k g; Laws.below_range z a g n;
  if g = 0 then () else begin
    kind_range z a n k (g - 1); Zone.area_range z a (g - 1) n; Laws.step z a (g - 1) n;
    Laws.below_range z a (g - 1) n
  end
[@@decreases let g : int = g in g]

(* The five kinds and the land without a landform make up all land below code [g]. *)
let[@def] kinds_together (z : Zone.rows) (a : Zone.areas) (n : int) (g : int) =
  kind_area z a n 0 g + kind_area z a n 1 g + kind_area z a n 2 g + kind_area z a n 3 g
  + kind_area z a n 4 g + kind_area z a n (-1) g

let (regroup @ total) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int)
    (p : int) (q : int) (r : int) (s : int) (t : int) (u : int) :
    {o : unit | (a + p) + (b + q) + (c + r) + (d + s) + (e + t) + (f + u)
      = (a + b + c + d + e + f) + (p + q + r + s + t + u)} =
  Laws.swap a p b q; Laws.swap (a + b) (p + q) c r; Laws.swap (a + b + c) (p + q + r) d s;
  Laws.swap (a + b + c + d) (p + q + r + s) e t; Laws.swap (a + b + c + d + e) (p + q + r + s + t) f u

let (one_kind @ total) (t : {t : int | -1 <= t && t <= 4}) (x : int) :
    {u : unit | (if t = 0 then x else 0) + (if t = 1 then x else 0) + (if t = 2 then x else 0)
      + (if t = 3 then x else 0) + (if t = 4 then x else 0) + (if t = -1 then x else 0) = x} =
  if t = 0 then () else if t = 1 then () else if t = 2 then () else if t = 3 then () else if t = 4 then () else ()

let rec (kinds_add_up @ total) (z : Zone.rows) (a : Zone.areas) (n : height) (g : codes) :
    {u : unit | kinds_together z a n g = Laws.below z a g n} =
  kinds_together_def z a n g;
  kind_area_def z a n 0 g; kind_area_def z a n 1 g; kind_area_def z a n 2 g;
  kind_area_def z a n 3 g; kind_area_def z a n 4 g; kind_area_def z a n (-1) g;
  if g = 0 then Laws.none z a n else begin
    kinds_add_up z a n (g - 1); kinds_together_def z a n (g - 1); Laws.step z a (g - 1) n;
    terrain_is (g - 1);
    let t : {t : int | t = terrain (g - 1) && -1 <= t && t <= 4} = terrain (g - 1) in
    let x = Zone.area z a (g - 1) n in
    one_kind t x;
    regroup (kind_area z a n 0 (g - 1)) (kind_area z a n 1 (g - 1)) (kind_area z a n 2 (g - 1))
      (kind_area z a n 3 (g - 1)) (kind_area z a n 4 (g - 1)) (kind_area z a n (-1) (g - 1))
      (if t = 0 then x else 0) (if t = 1 then x else 0) (if t = 2 then x else 0)
      (if t = 3 then x else 0) (if t = 4 then x else 0) (if t = -1 then x else 0)
  end
[@@decreases let g : int = g in g]

(* The areas of the five kinds are real areas, add up to the divisor and are at most the
   watershed. What is missing from it is land without a landform. *)
let (terrain_fits @ total) (z : Zone.rows) (a : Zone.areas) (p : int iarray)
    (w : {w : int | terrain_parts z a p w && Laws.below z a 15 (Iarray.length z) <= 400_000_000_000_000}) :
    {u : unit | 0 <= item p 0 && 0 <= item p 1 && 0 <= item p 2 && 0 <= item p 3 && 0 <= item p 4
      && item p 0 <= w && item p 1 <= w && item p 2 <= w && item p 3 <= w && item p 4 <= w
      && w <= Laws.below z a 15 (Iarray.length z)
      && w + kind_area z a (Iarray.length z) (-1) 15 = Laws.below z a 15 (Iarray.length z)} =
  let n : {n : int | n = Iarray.length z && 0 <= n && n <= 40_000} = Iarray.length z in
  terrain_parts_def z a p w; kinds_add_up z a n 15; kinds_together_def z a n 15;
  kind_range z a n 0 15; kind_range z a n 1 15; kind_range z a n 2 15; kind_range z a n 3 15;
  kind_range z a n 4 15; kind_range z a n (-1) 15

(* What codes [g] and above up to [h] hold is real ground: the area below [h] only grows. *)
let rec (grows @ total) (z : Zone.rows) (a : Zone.areas) (n : height) (g : codes) (h : {h : codes | g <= h}) :
    {u : unit | 0 <= Laws.below z a g n && Laws.below z a g n <= Laws.below z a h n} =
  Laws.below_range z a g n; Laws.below_range z a h n;
  if g = h then () else begin
    grows z a n g (h - 1); Laws.step z a (h - 1) n; Zone.area_range z a (h - 1) n;
    Laws.below_range z a (h - 1) n
  end
[@@decreases let h : int = h in h]

let (one_fits @ total) (z : Zone.rows) (a : Zone.areas) (n : height) (g : {g : int | 0 <= g && g <= 14}) :
    {u : unit | 0 <= Zone.area z a g n && Zone.area z a g n <= Laws.below z a 15 n
      && Laws.below z a (g + 1) n = Laws.below z a g n + Zone.area z a g n} =
  Laws.step z a g n; grows z a n 0 g; grows z a n (g + 1) 15; Laws.below_range z a 15 n; Zone.area_range z a g n

(* The areas of the seven groups are real areas, and they and all else that is in the divisor are
   at most the watershed. *)
let (side_fits @ total) (own : bool) (empty : bool) (z : Zone.rows) (a : Zone.areas) (p : int iarray)
    (w : {w : int | side_parts own empty z a p w && Laws.below z a 15 (Iarray.length z) <= 400_000_000_000_000}) :
    {u : unit | 0 <= item p 0 && 0 <= item p 1 && 0 <= item p 2 && 0 <= item p 3 && 0 <= item p 4
      && 0 <= item p 5 && 0 <= item p 6
      && item p 0 <= w && item p 1 <= w && item p 2 <= w && item p 3 <= w && item p 4 <= w
      && item p 5 <= w && item p 6 <= w
      && item p 0 + item p 1 + item p 2 + item p 3 + item p 4 + item p 5 + item p 6 <= w
      && w <= Laws.below z a 15 (Iarray.length z)} =
  let n : {n : int | n = Iarray.length z && 0 <= n && n <= 40_000} = Iarray.length z in
  side_parts_def own empty z a p w; grows z a n 0 1; grows z a n 14 15;
  one_fits z a n 1; one_fits z a n 2; one_fits z a n 3; one_fits z a n 4; one_fits z a n 5; one_fits z a n 6;
  one_fits z a n 7; one_fits z a n 8; one_fits z a n 9; one_fits z a n 10; one_fits z a n 11;
  one_fits z a n 12; one_fits z a n 13

(* The divisor is the watershed without other terrain (10), land without a landform (14) and,
   by choice, the other side (9 and 13) and land without a class (12 and 13). Code 0 is not used. *)
let (divisor_is @ total) (own : bool) (empty : bool) (z : Zone.rows) (a : Zone.areas) (p : int iarray)
    (w : {w : int | side_parts own empty z a p w && Laws.below z a 15 (Iarray.length z) <= 400_000_000_000_000}) :
    {u : unit | w + Zone.area z a 0 (Iarray.length z) + Zone.area z a 10 (Iarray.length z) + Zone.area z a 14 (Iarray.length z)
        + (if own then Zone.area z a 9 (Iarray.length z) else 0) + (if empty then 0
          else Zone.area z a 12 (Iarray.length z))
        + (if own || not empty then Zone.area z a 13 (Iarray.length z) else 0)
      = Laws.below z a 15 (Iarray.length z)} =
  let n : {n : int | n = Iarray.length z && 0 <= n && n <= 40_000} = Iarray.length z in
  side_parts_def own empty z a p w; Laws.none z a n; one_fits z a n 0;
  one_fits z a n 1; one_fits z a n 2; one_fits z a n 3; one_fits z a n 4; one_fits z a n 5; one_fits z a n 6;
  one_fits z a n 7; one_fits z a n 8; one_fits z a n 9; one_fits z a n 10; one_fits z a n 11;
  one_fits z a n 12; one_fits z a n 13; one_fits z a n 14

(* {1 Shares} *)

let[@def] rec added (a : int iarray) (n : int) = if 0 < n then added a (n - 1) + item a (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [n] numbers of [p] are parts that fit in the whole [w] together. *)
let[@def] rec parts_fit (p : int iarray) (w : int) (n : int) =
  if 0 < n then 0 <= item p (n - 1) && item p (n - 1) <= w && added p n <= w && parts_fit p w (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [x * w <= 10,000 * p], exactly. *)
module Product = struct
  open Bigint
  let[@def] at_most (x : int) (w : int) (p : int) = of_int x * of_int w <= of_int 10_000 * of_int p
end

type few = {n : int | 0 <= n && n <= 100}
type whole = {w : int | 0 < w && w <= 400_000_000_000_000}

let (one_share @ total) (p : {p : int | 0 <= p}) (w : {w : whole | p <= w}) (q : {q : int | share p w q}) :
    {u : unit | 0 <= q && q <= 10_000 && Product.at_most q w p} =
  share_def p w q; Shares.most_def Shares.Per_ten_thousand; Shares.full_def Shares.Per_ten_thousand;
  Shares.share_range Rounding.Down Shares.Per_ten_thousand p w (-1) q;
  Shares.is_share_def Rounding.Down Shares.Per_ten_thousand p w (-1) q; Shares.scaled_def Shares.Per_ten_thousand p;
  Rounding.rounds_def Rounding.Down (p * 10_000) w q; Rounding.Exact.down_def (p * 10_000) w q;
  Product.at_most_def q w p

let (join @ total) (x : {x : int | 0 <= x && x <= 1_000_000}) (y : {y : int | 0 <= y && y <= 10_000}) (w : whole)
    (p : {p : int | 0 <= p && p <= w && Product.at_most x w p})
    (q : {q : int | 0 <= q && q <= w && p + q <= w && Product.at_most y w q}) :
    {u : unit | Product.at_most (x + y) w (p + q) && x + y <= 10_000} =
  Product.at_most_def x w p; Product.at_most_def y w q; Product.at_most_def (x + y) w (p + q);
  if x + y <= 10_000 then () else ()

(* Each share lies between 0 and 10,000, and so does their sum. *)
let rec (shares_fit @ total) (p : int iarray) (w : whole) (x : int iarray)
    (n : {n : few | parts_fit p w n && all_shares p w x n}) :
    {u : unit | 0 <= added x n && added x n <= 10_000 && Product.at_most (added x n) w (added p n)
      && 0 <= added p n && added p n <= w} =
  parts_fit_def p w n; all_shares_def p w x n; added_def x n; added_def p n;
  if n = 0 then Product.at_most_def 0 w 0
  else begin
    shares_fit p w x (n - 1);
    one_share (item p (n - 1)) w (item x (n - 1));
    join (added x (n - 1)) (item x (n - 1)) w (added p (n - 1)) (item p (n - 1))
  end
[@@decreases let n : int = n in n]

(* The parts of the terrain and of a side fit in their whole. *)
let (terrain_parts_fit @ total) (z : Zone.rows) (a : Zone.areas) (p : int iarray)
    (w : {w : int | terrain_parts z a p w && Laws.below z a 15 (Iarray.length z) <= 400_000_000_000_000}) :
    {u : unit | parts_fit p w 5 && 0 <= w && w <= Laws.below z a 15 (Iarray.length z)
      && item p 0 <= w && item p 1 <= w && item p 2 <= w && item p 3 <= w && item p 4 <= w} =
  terrain_fits z a p w; terrain_parts_def z a p w;
  parts_fit_def p w 0; parts_fit_def p w 1; parts_fit_def p w 2; parts_fit_def p w 3; parts_fit_def p w 4;
    parts_fit_def p w 5;
  added_def p 0; added_def p 1; added_def p 2; added_def p 3; added_def p 4; added_def p 5

let (side_parts_fit @ total) (own : bool) (empty : bool) (z : Zone.rows) (a : Zone.areas) (p : int iarray)
    (w : {w : int | side_parts own empty z a p w && Laws.below z a 15 (Iarray.length z) <= 400_000_000_000_000}) :
    {u : unit | parts_fit p w 7 && 0 <= w && w <= Laws.below z a 15 (Iarray.length z)
      && item p 0 <= w && item p 1 <= w && item p 2 <= w && item p 3 <= w && item p 4 <= w
      && item p 5 <= w && item p 6 <= w} =
  side_fits own empty z a p w;
  parts_fit_def p w 0; parts_fit_def p w 1; parts_fit_def p w 2; parts_fit_def p w 3; parts_fit_def p w 4;
    parts_fit_def p w 5; parts_fit_def p w 6; parts_fit_def p w 7;
  added_def p 0; added_def p 1; added_def p 2; added_def p 3; added_def p 4; added_def p 5; added_def p 6;
    added_def p 7

let rec (each_share @ total) (p : int iarray) (w : whole) (x : int iarray)
    (n : {n : few | parts_fit p w n && all_shares p w x n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | 0 <= item x j && item x j <= 10_000 && share (item p j) w (item x j)} =
  parts_fit_def p w n; all_shares_def p w x n;
  one_share (item p (n - 1)) w (item x (n - 1));
  if j = n - 1 then () else each_share p w x (n - 1) j
[@@decreases let n : int = n in n]

(* {1 Distances} *)

module Square = struct
  open Bigint
  let[@def] product (x : int) (y : int) (t : int) = of_int t = of_int x * of_int y
end

type near = {x : int | 0 <= x && x <= 10_000}

let rec (times_exact @ total) (x : near) (y : near) : {u : unit | Square.product x y (Arith.times x y)
    && 0 <= Arith.times x y && Arith.times x y <= 10_000 * y} =
  Arith.times_def x y; Square.product_def x y (Arith.times x y);
  if y = 0 then () else begin times_exact x (y - 1); Square.product_def x (y - 1) (Arith.times x (y - 1)) end
[@@decreases let y : int = y in y]

(* [square] is the product of a number with itself, and does not overflow. *)
let (square_exact @ total) (x : {x : int | -10_000 <= x && x <= 10_000}) :
    {u : unit | Square.product x x (square x) && 0 <= square x && square x <= 100_000_000
      && (square x = 0) = (x = 0)} =
  square_def x; Square.product_def x x (square x);
  if x < 0 then begin times_exact (- x) (- x); Square.product_def (- x) (- x) (square x) end
  else times_exact x x

(* The coordinates on slopes are those of barren land, shrub and trees. *)
let (slopes_use @ total) (u : unit) :
    {u : unit | place true 0 = group 7 - 1 && place true 1 = group 12 - 1 && place true 2 = group 6 - 1} =
  place_def true 0; place_def true 1; place_def true 2; group_is 7; group_is 12; group_is 6

let rec (coordinate @ total) (c : int iarray) (n : {n : few | coordinates c n}) (j : {j : int | 0 <= j && j < n}) :
    {u : unit | 0 <= item c j && item c j <= 10_000} =
  coordinates_def c n;
  if j = n - 1 then () else coordinate c (n - 1) j
[@@decreases let n : int = n in n]

let rec (point @ total) (size : int) (cs : points) (n : {n : few | good_points size cs n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | good_point size cs i} =
  good_points_def size cs n;
  if i = n - 1 then () else point size cs (n - 1) i
[@@decreases let n : int = n in n]

(* [real] says that the shares that a centre is compared with are from 0 to 10,000. *)
let rec (distance_range @ total) (slopes : bool) (x : int iarray) (c : int iarray)
    (n : {n : int | 0 <= n && n <= 7 && coordinates c n})
    (real : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | 0 <= item x (place slopes j)
      && item x (place slopes j) <= 10_000}) @ total) :
    {u : unit | 0 <= distance slopes x c n && distance slopes x c n <= 100_000_000 * n} =
  distance_def slopes x c n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m && m <= 6 && coordinates c m} = coordinates_def c n; n - 1 in
    let (fewer @ total) (j : {j : int | 0 <= j && j < m}) :
        {u : unit | 0 <= item x (place slopes j) && item x (place slopes j) <= 10_000} = real j in
    distance_range slopes x c m fewer; real m; coordinate c n m;
    square_exact (item x (place slopes m) - item c m)
  end
[@@decreases let n : int = n in n]

(* A table that fits the shares [x]: every centre has a distance from 0 to 700,000,000. *)
let[@def] fits (slopes : bool) (size : int) = (slopes && size = 3) || (not slopes && (size = 5 || size = 7))

let (far_range @ total) (slopes : bool) (size : {s : int | fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) -> {u : unit | 0 <= item x j
      && item x j <= 10_000}) @ total)
    (i : {i : int | 0 <= i && i < Iarray.length cs}) :
    {u : unit | 0 <= far slopes x cs i && far slopes x cs i <= 700_000_000} =
  fits_def slopes size; good_table_def size cs; point size cs (Iarray.length cs) i; good_point_def size cs i;
  far_def slopes x cs i;
  let c : int iarray = Iarray.Refined.get cs i in
  let (there @ total) (j : {j : int | 0 <= j && j < size}) :
      {u : unit | 0 <= item x (place slopes j) && item x (place slopes j) <= 10_000} =
    place_def slopes j; real (place slopes j) in
  distance_range slopes x c size there

(* The chosen centre is no farther than any other, and it is the first of equals. *)
let (nearest_is @ total) (slopes : bool) (size : {s : int | fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) -> {u : unit | 0 <= item x j
      && item x j <= 10_000}) @ total)
    (i : {i : int | 0 <= i && i < Iarray.length cs}) :
    {u : unit | 0 <= nearest slopes x cs && nearest slopes x cs < Iarray.length cs
      && far slopes x cs (nearest slopes x cs) <= far slopes x cs i
      && (far slopes x cs (nearest slopes x cs) < far slopes x cs i || nearest slopes x cs <= i)} =
  let at = ((score slopes) x) cs in
  let n = Iarray.length cs in
  let k : {k : int | k = nearest slopes x cs} = nearest slopes x cs in
  nearest_def slopes x cs; far_range slopes size x cs real i; present_def smallest.range (at i);
    score_def slopes x cs i; score_def slopes x cs k;
  Best.best_range smallest at no_key n; Best.none_better smallest at no_key n i;
  Best.best_means smallest at no_key n i k

(* The gap is the smallest lead of centre [k] over another one: no other centre is nearer than
   that, and the returned one is exactly as near. Without another centre it is -1. *)
let (gap_is @ total) (slopes : bool) (size : {s : int | fits slopes s}) (x : int iarray)
    (cs : {cs : points | good_table size cs})
    (real : ((j : {j : int | 0 <= j && j < 7 && (slopes || j < size)}) -> {u : unit | 0 <= item x j
      && item x j <= 10_000}) @ total)
    (k : {k : int | k = nearest slopes x cs}) (i : {i : int | 0 <= i && i < Iarray.length cs}) :
    {s : int | s = second slopes x cs k
      && (if Iarray.length cs = 1 then s = -1 && gap slopes x cs k = -1
        else 0 <= s && s < Iarray.length cs && s <> k && 0 <= gap slopes x cs k
          && far slopes x cs s = far slopes x cs k + gap slopes x cs k)
      && (i = k || far slopes x cs k + gap slopes x cs k <= far slopes x cs i)} =
  let at = (((others slopes) x) cs) k in
  let n = Iarray.length cs in
  let r = smallest in
  let s : {s : int | s = Best.best r at no_key n} = Best.best r at no_key n in
  gap_def slopes x cs k; second_def slopes x cs k; good_table_def size cs; nearest_is slopes size x cs real 0;
  Best.best_range r at no_key n; present_def r.range (at s);
  let (seen @ total) (o : {o : int | 0 <= o && o < n}) :
      {u : unit | o = k || (0 <= s && s < n && s <> k && at s <= far slopes x cs o && 0 <= far slopes x cs o
        && at s = far slopes x cs s && far slopes x cs k <= far slopes x cs s)} =
    others_def slopes x cs k o; others_def slopes x cs k s;
    if o = k then () else begin
      far_range slopes size x cs real o; present_def r.range (at o);
      Best.none_better r at no_key n o; Best.best_means r at no_key n o s;
      nearest_is slopes size x cs real s
    end in
  others_def slopes x cs k s;
  far_range slopes size x cs real k;
  seen i; if n = 1 then () else seen (if k = 0 then 1 else 0);
  s

(* {1 Slack} *)

(* The slack does not overflow, and it is more than 0 for each share. *)
let rec (slack_range @ total) (slopes : bool) (x : int iarray) (c : int iarray) (d : int iarray)
    (n : {n : int | 0 <= n && n <= 7 && coordinates c n && coordinates d n})
    (real : ((j : {j : int | 0 <= j && j < n}) ->
      {u : unit | 0 <= item x (place slopes j) && item x (place slopes j) <= 10_000}) @ total) :
    {u : unit | 2 * n <= slack slopes x c d n && slack slopes x c d n <= 40_002 * n} =
  slack_def slopes x c d n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m && m <= 6 && coordinates c m && coordinates d m} =
      coordinates_def c n; coordinates_def d n; n - 1 in
    let (fewer @ total) (j : {j : int | 0 <= j && j < m}) :
        {u : unit | 0 <= item x (place slopes j) && item x (place slopes j) <= 10_000} = real j in
    slack_range slopes x c d m fewer; real m; coordinate c n m; coordinate d n m
  end
[@@decreases let n : int = n in n]

(* A safe centre leads over each other one by more than the slack. *)
let rec (each_lead @ total) (slopes : bool) (x : int iarray) (cs : points) (k : int)
    (n : {n : int | 0 <= n && safe slopes x cs k n}) (i : {i : int | 0 <= i && i < n && i <> k}) :
    {u : unit | slack_to slopes x cs k i < far slopes x cs i - far slopes x cs k} =
  safe_def slopes x cs k n;
  if i = n - 1 then () else each_lead slopes x cs k (n - 1) i
[@@decreases let n : int = n in n]
