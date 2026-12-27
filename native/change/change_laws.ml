(* What follows from [Change_spec]: about the groups, the choice of one group for three
   years, and the codes of change. *)
open Change_spec

type group_code = {g : int | 0 <= g && g <= 8}

let (group_range @ total) (t : theme) (kind : int) :
    {u : unit | 0 <= group t kind && group t kind <= 8} =
  group_def t kind

(* {1 No data} *)

(* Class 5, cropland before its season is known, counts as no data in every theme, and so
   does every number that is not a class. *)
let (unknown @ total) (t : theme) (kind : {k : int | k = 5 || k < 1 || 13 < k}) :
    {u : unit | group t kind = 0} =
  group_def t kind

(* Every other class has a group in every theme. *)
let (known @ total) (t : theme) (kind : {k : int | 1 <= k && k <= 13 && k <> 5}) :
    {u : unit | 0 < group t kind} =
  group_def t kind

(* {1 What the groups are} *)

(* In every theme group 1 is built-up land and nothing else, and group 2 is water. *)
let (built_and_water @ total) (t : theme) (kind : int) :
    {u : unit | (group t kind = 1) = (kind = 1) && (group t kind = 2) = (2 <= kind && kind <= 4)} =
  group_def t kind

(* Trees and plantation are one group in every theme. *)
let (trees_together @ total) (t : theme) : {u : unit | group t 6 = group t 13} =
  group_def t 6; group_def t 13

(* Only the theme of crops a year tells one, two and three crops apart. *)
let (crops_apart @ total) (u : unit) :
    {u : unit | group 4 8 = 5 && group 4 9 = 5 && group 4 10 = 6 && group 4 11 = 7} =
  group_def 4 8; group_def 4 9; group_def 4 10; group_def 4 11

let (crops_together @ total) (t : {t : theme | t <> 4}) (kind : {k : int | 8 <= k && k <= 11}) :
    {u : unit | group t kind = group t 8} =
  group_def t kind; group_def t 8

(* {1 One group for three years} *)

(* It is the group of one of the years. *)
let (usual_is_one @ total) (a : int) (b : int) (c : int) :
    {u : unit | usual a b c = a || usual a b c = b || usual a b c = c} =
  usual_def a b c; lower_def a b; lower_def (lower a b) c

(* The order of the years makes no difference. These two exchanges give every order. *)
let (usual_order @ total) (a : group_code) (b : group_code) (c : group_code) :
    {u : unit | usual a b c = usual b a c && usual a b c = usual a c b} =
  usual_def a b c; usual_def b a c; usual_def a c b;
  lower_def a b; lower_def b a; lower_def a c;
  lower_def (lower a b) c; lower_def (lower b a) c; lower_def (lower a c) b

(* A group with two years is chosen, whatever the third year is. *)
let (usual_two @ total) (a : {a : int | 0 < a}) (c : int) :
    {u : unit | usual a a c = a && usual a c a = a && usual c a a = a} =
  usual_def a a c; usual_def a c a; usual_def c a a

(* When all three years differ, the smallest number is chosen: how the groups happen to be
   numbered decides. *)
let (usual_smallest @ total) (a : {a : int | 0 < a}) (b : {b : int | 0 < b && b <> a})
    (c : {c : int | 0 < c && c <> a && c <> b}) :
    {u : unit | usual a b c <= a && usual a b c <= b && usual a b c <= c} =
  usual_def a b c; lower_def a b; lower_def (lower a b) c

(* A period has no data only when none of its years has. *)
let (usual_missing @ total) (a : group_code) (b : group_code) (c : group_code) :
    {u : unit | (usual a b c = 0) = (a = 0 && b = 0 && c = 0)} =
  usual_def a b c; lower_def a b; lower_def (lower a b) c

let (usual_range @ total) (a : group_code) (b : group_code) (c : group_code) :
    {u : unit | 0 <= usual a b c && usual a b c <= 8} =
  usual_is_one a b c

(* {1 What the numbers of the groups decide} *)

(* One year of built-up land among three different ones makes the period built-up. *)
let (built_wins @ total) (t : theme) (b : {b : int | 1 < b}) (c : {c : int | 1 < c && c <> b}) :
    {u : unit | group t 1 = 1 && usual 1 b c = 1} =
  group_def t 1; usual_def 1 b c; lower_def 1 b; lower_def (lower 1 b) c

(* Trees, one crop and shrub in three years are farmland for the theme of farmland and trees
   for the theme of trees. When the land is built-up in the three later years, the same
   ground is a loss of farmland and also a loss of trees. *)
let (lost_twice @ total) (u : unit) :
    {u : unit | code 1 true 6 8 12 1 1 1 = 2 && code 2 true 6 8 12 1 1 1 = 2} =
  code_def 1 true 6 8 12 1 1 1; code_def 2 true 6 8 12 1 1 1;
  group_def 1 6; group_def 1 8; group_def 1 12; group_def 1 1;
  group_def 2 6; group_def 2 8; group_def 2 12; group_def 2 1;
  usual_def 3 4 6; usual_def 4 3 6; usual_def 1 1 1;
  lower_def 3 4; lower_def 4 3; lower_def 3 6; change_def 1 3 1; change_def 2 3 1

(* One crop, two crops and trees in three years are trees for the theme of crops a year,
   although two of the years have crops. The theme of farmland calls the same years
   farmland. *)
let (cropped_twice @ total) (u : unit) :
    {u : unit | usual (group 4 8) (group 4 10) (group 4 6) = 3 && group 4 6 = 3
      && usual (group 1 8) (group 1 10) (group 1 6) = 3 && group 1 8 = 3} =
  group_def 4 8; group_def 4 10; group_def 4 6; group_def 1 8; group_def 1 10; group_def 1 6;
  usual_def 5 6 3; lower_def 5 6; lower_def 5 3; usual_def 3 3 4

(* {1 Codes} *)

(* A gain of trees is a loss of trees with the two periods exchanged, code by code. *)
let (gain_is_loss_back @ total) (before : int) (after : int) :
    {u : unit | change 3 before after = change 2 after before} =
  change_def 3 before after; change_def 2 after before

(* The nine pairs of the theme of crops a year. Fewer crops: 1 to 3. More: 4 to 6. *)
let (crop_pairs @ total) (u : unit) :
    {u : unit | change 4 6 5 = 1 && change 4 7 5 = 2 && change 4 7 6 = 3
      && change 4 5 6 = 4 && change 4 5 7 = 5 && change 4 6 7 = 6
      && change 4 5 5 = 7 && change 4 6 6 = 8 && change 4 7 7 = 9} =
  change_def 4 6 5; change_def 4 7 5; change_def 4 7 6;
  change_def 4 5 6; change_def 4 5 7; change_def 4 6 7;
  change_def 4 5 5; change_def 4 6 6; change_def 4 7 7

(* The theme of shrub counts whatever happens to it, the other groups being 1 to 5. *)
let (shrub_counts @ total) (after : {g : int | 1 <= g && g <= 6}) :
    {u : unit | 1 <= change 5 6 after} =
  change_def 5 6 after

let (change_range @ total) (t : theme) (before : int) (after : int) :
    {u : unit | 0 <= change t before after && change t before after <= 9
      && (t = 4 || change t before after <= 6)} =
  change_def t before after

(* A pixel has one of the codes 1 to 10, 14 and 15. So [Zone.code] can hold it, and the
   codes 0, 11, 12 and 13 stay without pixels. *)
let (code_range @ total) (t : theme) (inside : bool) (a : int) (b : int) (c : int)
    (d : int) (e : int) (f : int) :
    {u : unit | 1 <= code t inside a b c d e f && code t inside a b c d e f <= 15
      && (code t inside a b c d e f <= 10 || code t inside a b c d e f >= 14)
      && (code t inside a b c d e f = 15) = not inside} =
  code_def t inside a b c d e f;
  change_range t (usual (group t a) (group t b) (group t c)) (usual (group t d) (group t e) (group t f))

(* A pixel is without data exactly when one of its periods has no year with a group. *)
let (code_missing @ total) (t : theme) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) :
    {u : unit | (code t true a b c d e f = 14)
      = ((group t a = 0 && group t b = 0 && group t c = 0)
        || (group t d = 0 && group t e = 0 && group t f = 0))} =
  code_def t true a b c d e f;
  group_range t a; group_range t b; group_range t c;
  group_range t d; group_range t e; group_range t f;
  usual_missing (group t a) (group t b) (group t c);
  usual_missing (group t d) (group t e) (group t f);
  change_range t (usual (group t a) (group t b) (group t c)) (usual (group t d) (group t e) (group t f))

(* {1 Changed and unchanged} *)

(* The codes that stand for a change. The other codes from 1 to 9 stand for land that has
   the same group in both periods. 10, 14 and 15 are neither. *)
let[@def] changed (theme : int) (g : int) =
  if theme = 4 then 1 <= g && g <= 6 else 2 <= g && g <= 9

let[@def] unchanged (theme : int) (g : int) =
  if theme = 4 then 7 <= g && g <= 9 else g = 1

(* These two lists of codes agree with the groups: a code of change always joins two
   different groups, and a code of no change the same group twice. *)
let (changed_is_different @ total) (t : theme) (before : int) (after : int) :
    {u : unit | changed t (change t before after) = (change t before after <> 0 && before <> after)
      && unchanged t (change t before after) = (change t before after <> 0 && before = after)} =
  change_def t before after;
  changed_def t (change t before after); unchanged_def t (change t before after)

(* No code is both. *)
let (apart @ total) (t : theme) (g : int) :
    {u : unit | not (changed t g && unchanged t g)} =
  changed_def t g; unchanged_def t g

(* {1 Between themes} *)

(* Land that keeps its trees is the same land in the theme of losses and in that of gains. *)
let (trees_stay @ total) (inside : bool) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) :
    {u : unit | (code 2 inside a b c d e f = 1) = (code 3 inside a b c d e f = 1)} =
  code_def 2 inside a b c d e f; code_def 3 inside a b c d e f;
  group_def 2 a; group_def 3 a; group_def 2 b; group_def 3 b; group_def 2 c; group_def 3 c;
  group_def 2 d; group_def 3 d; group_def 2 e; group_def 3 e; group_def 2 f; group_def 3 f;
  let before = usual (group 2 a) (group 2 b) (group 2 c) in
  let after = usual (group 2 d) (group 2 e) (group 2 f) in
  change_def 2 before after; change_def 3 before after

(* {1 Values of the land cover map} *)

(* [Zone.meaning] turns a value into a class, 14 for no data or 15 for outside. The code of
   change is the same from these as from the values themselves. *)
let (group_meaning @ total) (t : theme) (v : int) :
    {u : unit | group t (Zone.meaning true v) = group t v} =
  Zone.meaning_def true v; group_def t v; group_def t (Zone.meaning true v)

let (code_meaning @ total) (t : theme) (inside : bool) (a : int) (b : int) (c : int)
    (d : int) (e : int) (f : int) :
    {u : unit | (Zone.meaning inside a <> 15) = inside
      && code t inside (Zone.meaning inside a) (Zone.meaning inside b) (Zone.meaning inside c)
           (Zone.meaning inside d) (Zone.meaning inside e) (Zone.meaning inside f)
         = code t inside a b c d e f} =
  Zone.meaning_def inside a;
  code_def t inside a b c d e f;
  code_def t inside (Zone.meaning inside a) (Zone.meaning inside b) (Zone.meaning inside c)
    (Zone.meaning inside d) (Zone.meaning inside e) (Zone.meaning inside f);
  if inside then begin
    group_meaning t a; group_meaning t b; group_meaning t c;
    group_meaning t d; group_meaning t e; group_meaning t f
  end else ()

(* [Zone.meaning] leaves a code of change as it is. *)
let (meaning_code @ total) (t : theme) (inside : bool) (a : int) (b : int) (c : int)
    (d : int) (e : int) (f : int) :
    {u : unit | Zone.meaning inside (code t inside a b c d e f) = code t inside a b c d e f} =
  code_range t inside a b c d e f;
  Zone.meaning_def inside (code t inside a b c d e f)
