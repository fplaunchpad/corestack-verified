(* Definitions of the project as instances of the general blocks, each proved equal to the
   definition that the project has. *)
open Values

(* {1 Levels}  The drought levels of the two indices, counted from the highest values: 0 is
   normal, 1 moderate, 2 severe. A negative number is missing and counts as normal. *)

let everything_from_0 : {r : range | r.low = 0 && r.high = 4_611_686_018_427_387_903} =
  { low = 0; high = 4_611_686_018_427_387_903 }

(* A scale with two cuts. *)
let (two_cuts @ total) (a : int) (b : {b : int | a < b}) (a_above : bool) (b_above : bool) :
    {s : Levels.scale | Iarray.length s.bounds = 2 && item s.bounds 0 = a && item s.bounds 1 = b
      && Levels.equal_above s 0 = a_above && Levels.equal_above s 1 = b_above
      && s.range.low = 0 && s.range.high = 4_611_686_018_427_387_903 && s.missing = 0} =
  let bounds = [: a; b :] in
  let above = [: a_above; b_above :] in
  let s = { Levels.bounds; above; range = everything_from_0; missing = 0 } in
  ghost_ (item_def bounds 0; item_def bounds 1; Levels.equal_above_def s 0; Levels.equal_above_def s 1;
          Levels.good_def s; Levels.ordered_def s 2; Levels.ordered_def s 1; Levels.edge_def s 0);
  s

(* The vegetation index: under 40% is severe, and under 60% moderate. *)
let vci_scale : {s : Levels.scale | Iarray.length s.bounds = 2 && item s.bounds 0 = 4_000
    && item s.bounds 1 = 6_000 && Levels.equal_above s 0 && Levels.equal_above s 1
    && s.range.low = 0 && s.range.high = 4_611_686_018_427_387_903 && s.missing = 0} =
  two_cuts 4_000 6_000 true true

(* The moisture index: up to and with 50% is severe, and up to and with 75% moderate. *)
let mai_scale : {s : Levels.scale | Iarray.length s.bounds = 2 && item s.bounds 0 = 5_000
    && item s.bounds 1 = 7_500 && not (Levels.equal_above s 0) && not (Levels.equal_above s 1)
    && s.range.low = 0 && s.range.high = 4_611_686_018_427_387_903 && s.missing = 0} =
  two_cuts 5_000 7_500 false false

let (level_of_two @ total) (s : {s : Levels.scale | Iarray.length s.bounds = 2}) (x : int) :
    {u : unit | Levels.level_down s x = (if s.range.low <= x && x <= s.range.high then
        2 - (if Levels.passes s x 0 then 1 else 0) - (if Levels.passes s x 1 then 1 else 0)
      else s.missing)} =
  Levels.level_down_def s x; present_def s.range x;
  Levels.passed_def s x 2; Levels.passed_def s x 1; Levels.passed_def s x 0

let (vci @ total) (x : int) : {l : int | l = Drought_spec.vci_level x} =
  ghost_ (Drought_spec.vci_level_def x; level_of_two vci_scale x;
          Levels.passes_def vci_scale x 0; Levels.passes_def vci_scale x 1);
  Levels.level_down_of vci_scale x

let (mai @ total) (x : int) : {l : int | l = Drought_spec.mai_level x} =
  ghost_ (Drought_spec.mai_level_def x; level_of_two mai_scale x;
          Levels.passes_def mai_scale x 0; Levels.passes_def mai_scale x 1);
  Levels.level_down_of mai_scale x

let (limits @ total) (u : unit) : {u : unit | vci 3_999 = 2 && vci 4_000 = 1 && vci 6_000 = 0 && vci (-1) = 0
    && mai 5_000 = 2 && mai 5_001 = 1 && mai 7_500 = 1 && mai 7_501 = 0 && mai (-1) = 0} =
  Drought_spec.vci_level_def 3_999; Drought_spec.vci_level_def 4_000; Drought_spec.vci_level_def 6_000;
  Drought_spec.vci_level_def (-1); Drought_spec.mai_level_def 5_000; Drought_spec.mai_level_def 5_001;
  Drought_spec.mai_level_def 7_500; Drought_spec.mai_level_def 7_501; Drought_spec.mai_level_def (-1)

(* {1 Code tables}  The cover of the runoff stage for each class of land, one table for
   each season, and the groups of classes of each theme of change. *)

(* The fourteen answers of the table of the codes 0 to 13. *)
let[@def] says (t : Codes.table) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) (g : int)
    (h : int) (i : int) (j : int) (k : int) (l : int) (m : int) (n : int) (other : int) =
  t.first = 0 && Iarray.length t.answers = 14 && t.other = other
  && item t.answers 0 = a && item t.answers 1 = b && item t.answers 2 = c && item t.answers 3 = d
  && item t.answers 4 = e && item t.answers 5 = f && item t.answers 6 = g && item t.answers 7 = h
  && item t.answers 8 = i && item t.answers 9 = j && item t.answers 10 = k && item t.answers 11 = l
  && item t.answers 12 = m && item t.answers 13 = n

let (fourteen @ total) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) (g : int)
    (h : int) (i : int) (j : int) (k : int) (l : int) (m : int) (n : int) (other : int) :
    {t : Codes.table | says t a b c d e f g h i j k l m n other} =
  let answers = [: a; b; c; d; e; f; g; h; i; j; k; l; m; n :] in
  let t = { Codes.first = 0; answers; other } in
  ghost_ (says_def t a b c d e f g h i j k l m n other;
          item_def answers 0; item_def answers 1; item_def answers 2; item_def answers 3;
          item_def answers 4; item_def answers 5; item_def answers 6; item_def answers 7;
          item_def answers 8; item_def answers 9; item_def answers 10; item_def answers 11;
          item_def answers 12; item_def answers 13);
  t

(* Classes: 1 built-up, 2 to 4 water, 5 crops without a season, 6 trees, 7 bare,
   8 to 11 crops, 12 shrub, 13 plantation. *)
let cover_kharif : {t : Codes.table | says t (-1) 5 7 7 7 2 0 3 4 2 4 4 2 0 (-1)} =
  fourteen (-1) 5 7 7 7 2 0 3 4 2 4 4 2 0 (-1)
let cover_rabi : {t : Codes.table | says t (-1) 5 7 7 7 2 0 3 2 4 4 4 2 0 (-1)} =
  fourteen (-1) 5 7 7 7 2 0 3 2 4 4 4 2 0 (-1)
let cover_zaid : {t : Codes.table | says t (-1) 5 7 7 7 2 0 3 2 2 2 4 2 0 (-1)} =
  fourteen (-1) 5 7 7 7 2 0 3 2 2 2 4 2 0 (-1)

let (cover @ total) (kind : int) (season : {s : int | 0 <= s && s <= 2}) :
    {c : int | c = Join_spec.cover kind season} =
  let t = if season = 0 then cover_kharif else if season = 1 then cover_rabi else cover_zaid in
  ghost_ (Join_spec.cover_def kind season; Codes.answer_def t kind; Codes.listed_def t kind;
          says_def cover_kharif (-1) 5 7 7 7 2 0 3 4 2 4 4 2 0 (-1);
          says_def cover_rabi (-1) 5 7 7 7 2 0 3 2 4 4 4 2 0 (-1);
          says_def cover_zaid (-1) 5 7 7 7 2 0 3 2 2 2 4 2 0 (-1));
  Codes.look_up t kind

let urban : {t : Codes.table | says t 0 1 2 2 2 0 3 4 3 3 3 3 4 3 0} = fourteen 0 1 2 2 2 0 3 4 3 3 3 3 4 3 0
let farms : {t : Codes.table | says t 0 1 2 2 2 0 4 5 3 3 3 3 6 4 0} = fourteen 0 1 2 2 2 0 4 5 3 3 3 3 6 4 0
let trees : {t : Codes.table | says t 0 1 2 2 2 0 3 5 4 4 4 4 6 3 0} = fourteen 0 1 2 2 2 0 3 5 4 4 4 4 6 3 0
let crops : {t : Codes.table | says t 0 1 2 2 2 0 3 4 5 5 6 7 8 3 0} = fourteen 0 1 2 2 2 0 3 4 5 5 6 7 8 3 0
let shrub : {t : Codes.table | says t 0 1 2 2 2 0 3 4 5 5 5 5 6 3 0} = fourteen 0 1 2 2 2 0 3 4 5 5 5 5 6 3 0

let (group @ total) (theme : Change_spec.theme) (kind : int) : {g : int | g = Change_spec.group theme kind} =
  let t = if theme = 0 then urban else if theme = 1 then farms else if theme <= 3 then trees
    else if theme = 4 then crops else shrub in
  ghost_ (Change_spec.group_def theme kind; Codes.answer_def t kind; Codes.listed_def t kind;
          says_def urban 0 1 2 2 2 0 3 4 3 3 3 3 4 3 0; says_def farms 0 1 2 2 2 0 4 5 3 3 3 3 6 4 0;
          says_def trees 0 1 2 2 2 0 3 5 4 4 4 4 6 3 0; says_def crops 0 1 2 2 2 0 3 4 5 5 6 7 8 3 0;
          says_def shrub 0 1 2 2 2 0 3 4 5 5 5 5 6 3 0);
  Codes.look_up t kind

(* {1 Sum that is missing when one value is}  The rain of four weeks. *)

let rain : {r : Means.small | r.low = 0 && r.high = 1_000_000_000} =
  let r = { low = 0; high = 1_000_000_000 } in
  ghost_ (Means.fits_def r);
  r

let (one_week @ total) (s : int iarray) (w : int) :
    {u : unit | known rain s w = (0 <= Drought_spec.rain_at s w)
      && (if known rain s w then item s w = Drought_spec.rain_at s w else Drought_spec.rain_at s w = -1)} =
  Drought_spec.rain_at_def s w; Drought_spec.at_def s 1_000_000_000 w;
  known_def rain s w; present_def rain (item s w); item_def s w

let (four @ total) (s : int iarray) (w : {w : int | -1_000_000_000 <= w && w <= 1_000_000_000}) :
    {t : int | t = Drought_spec.four s w} =
  ghost_ (Drought_spec.four_def s w; Means.total_def rain s w (w + 4) (-1);
          one_week s w; one_week s (w + 1); one_week s (w + 2); one_week s (w + 3);
          Means.count_def rain s w (w + 4); Means.count_def rain s w (w + 3); Means.count_def rain s w (w + 2);
          Means.count_def rain s w (w + 1); Means.count_def rain s w w;
          Means.sum_def rain s w (w + 4); Means.sum_def rain s w (w + 3); Means.sum_def rain s w (w + 2);
          Means.sum_def rain s w (w + 1); Means.sum_def rain s w w);
  Means.total_of rain s w (w + 4) (-1)

(* {1 Most frequent value}  The usual group of three years. The list of groups from 1 to 8
   says that the smallest number wins a tie, and leaves out 0, which is no data. *)

let[@def] one_to_eight (o : int iarray) =
  Iarray.length o = 8 && item o 0 = 1 && item o 1 = 2 && item o 2 = 3 && item o 3 = 4
  && item o 4 = 5 && item o 5 = 6 && item o 6 = 7 && item o 7 = 8

let smallest_first : {o : int iarray | one_to_eight o} =
  let o = [: 1; 2; 3; 4; 5; 6; 7; 8 :] in
  ghost_ (one_to_eight_def o; item_def o 0; item_def o 1; item_def o 2; item_def o 3;
          item_def o 4; item_def o 5; item_def o 6; item_def o 7);
  o

type group_code = {g : int | 0 <= g && g <= 8}

let[@def] holds_three (y : int iarray) (a : int) (b : int) (c : int) =
  Iarray.length y = 3 && item y 0 = a && item y 1 = b && item y 2 = c

(* The votes for the code [k + 1]. *)
let (votes_of_three @ total) (y : int iarray) (a : int) (b : int)
    (c : {c : int | holds_three y a b c}) (k : {k : int | 0 <= k && k < 8}) :
    {u : unit | Mode.votes_for y smallest_first k
      = (if a = k + 1 then 1 else 0) + (if b = k + 1 then 1 else 0) + (if c = k + 1 then 1 else 0)} =
  let o = smallest_first in
  holds_three_def y a b c; one_to_eight_def o;
  Mode.votes_for_def y o k;
  Mode.votes_def y (item o k) 3; Mode.votes_def y (item o k) 2;
  Mode.votes_def y (item o k) 1; Mode.votes_def y (item o k) 0

(* The result has votes, and no code has more. So it is the usual group. *)
let (usual @ total) (a : group_code) (b : group_code) (c : group_code) :
    {g : int | g = Change_spec.usual a b c} =
  let y = [: a; b; c :] in
  let o = smallest_first in
  ghost_ (
    item_def y 0; item_def y 1; item_def y 2; holds_three_def y a b c; one_to_eight_def o;
    Mode.mode_def y o 0; Mode.winner_range y o 8;
    let w : {w : int | w = Mode.winner y o 8} = Mode.winner y o 8 in
    if 0 <= w then votes_of_three y a b c w else ();
    let (seen @ total) (g : group_code) :
        {u : unit | g = 0 || Mode.votes_for y o (g - 1) <= 0
          || (0 <= w && Mode.votes_for y o (g - 1) <= Mode.votes_for y o w
            && (g - 1 >= w || Mode.votes_for y o (g - 1) < Mode.votes_for y o w))} =
      if g = 0 then () else if Mode.votes_for y o (g - 1) <= 0 then ()
      else Mode.most_frequent y o 0 (g - 1) in
    seen a; seen b; seen c;
    if 0 < a then votes_of_three y a b c (a - 1) else ();
    if 0 < b then votes_of_three y a b c (b - 1) else ();
    if 0 < c then votes_of_three y a b c (c - 1) else ();
    Change_spec.usual_def a b c; Change_spec.lower_def a b; Change_spec.lower_def (Change_spec.lower a b) c);
  Mode.mode_of y o 0

(* {1 Share}  The share of two areas of the stage of crops. *)

let (crop_share @ total) (part : {a : int | a <= 300_000_000_000_000})
    (of_ : {b : int | b <= 100_000_000_000_000}) : {q : int | Crops_spec.is_share part of_ q} =
  ghost_ (Shares.most_def Shares.Per_ten_thousand; Shares.scaled_def Shares.Per_ten_thousand part);
  let q = Shares.share_of Rounding.Down Shares.Per_ten_thousand part of_ (-1) in
  ghost_ (
    Shares.is_share_def Rounding.Down Shares.Per_ten_thousand part of_ (-1) q;
    Rounding.rounds_def Rounding.Down (part * 10_000) of_ q; Rounding.Exact.down_def (part * 10_000) of_ q;
    Crops_spec.is_share_def part of_ q; Crops_spec.Quotient.whole_def (part * 10_000) of_ q);
  q
