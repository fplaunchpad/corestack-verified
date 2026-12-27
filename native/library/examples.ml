(* Small examples with their results, all proved. They say in numbers what the definitions
   say in general, and a definition with another meaning does not pass them. *)
open Values

let[@def] holds (a : int iarray) (x : int) (y : int) (z : int) =
  Iarray.length a = 3 && item a 0 = x && item a 1 = y && item a 2 = z

let (three @ total) (x : int) (y : int) (z : int) : {a : int iarray | holds a x y z} =
  let a = [: x; y; z :] in
  ghost_ (holds_def a x y z; item_def a 0; item_def a 1; item_def a 2);
  a

let gap : {a : int iarray | holds a 1 2 (-1)} = three 1 2 (-1)
let below : {a : int iarray | holds a (-3) (-4) 0} = three (-3) (-4) 0
let scores : {a : int iarray | holds a 4 7 4} = three 4 7 4
let keys : {a : int iarray | holds a 2 0 1} = three 2 0 1

(* {1 Values} *)

let (places @ total) (u : unit) :
    {u : unit | item gap 0 = 1 && item gap 2 = -1 && item gap 3 = 0 && item gap (-1) = 0} =
  holds_def gap 1 2 (-1); item_def gap 3; item_def gap (-1)

(* {1 Levels}  Two cuts at 5, and 5 itself between them. *)

let (five_between @ total) (s : {s : Levels.cuts | Iarray.length s.bounds = 2 && Iarray.length s.above = 2
      && item s.bounds 0 = 5 && item s.bounds 1 = 5 && Levels.equal_above s 0 && not (Levels.equal_above s 1)
      && s.range.low = 0 && s.range.high = 9 && s.missing = 99}) :
    {u : unit | Levels.good s && Levels.level s 4 = 0 && Levels.level s 5 = 1 && Levels.level s 6 = 2
      && Levels.level_down s 4 = 2 && Levels.level_down s 5 = 1 && Levels.level_down s 6 = 0
      && Levels.level s 0 = 0 && Levels.level s 9 = 2 && Levels.level s (-1) = 99 && Levels.level_down s 10 = 99} =
  Levels.good_def s; Levels.ordered_def s 2; Levels.ordered_def s 1; Levels.edge_def s 0;
  let (at @ total) (x : int) : {u : unit | Levels.passed s x 2 = (if x < 5 then 0 else if x = 5 then 1 else 2)} =
    Levels.passed_def s x 2; Levels.passed_def s x 1; Levels.passed_def s x 0;
    Levels.passes_def s x 0; Levels.passes_def s x 1 in
  let (of_ @ total) (x : int) : {u : unit | Levels.level s x = (if 0 <= x && x <= 9 then Levels.passed s x 2 else 99)
      && Levels.level_down s x = (if 0 <= x && x <= 9 then 2 - Levels.passed s x 2 else 99)} =
    Levels.level_def s x; Levels.level_down_def s x; present_def s.range x in
  at 4; at 5; at 6; at 0; at 9; of_ 4; of_ 5; of_ 6; of_ 0; of_ 9; of_ (-1); of_ 10

(* {1 Code tables}  The codes 10, 11 and 12 have the answers 1, 2 and -1. *)

let (from_ten @ total) (t : {t : Codes.table | t.first = 10 && t.other = 77 && holds t.answers 1 2 (-1)}) :
    {u : unit | Codes.answer t 9 = 77 && Codes.answer t 10 = 1 && Codes.answer t 12 = -1 && Codes.answer t 13 = 77
      && Codes.answer t 0 = 77} =
  holds_def t.answers 1 2 (-1);
  Codes.answer_def t 9; Codes.answer_def t 10; Codes.answer_def t 12; Codes.answer_def t 13; Codes.answer_def t 0;
  Codes.listed_def t 9; Codes.listed_def t 10; Codes.listed_def t 12; Codes.listed_def t 13; Codes.listed_def t 0

(* The line of the first code 4 answers the second codes 7, 8 and 9. *)
let (pair @ total) (t : {t : Pairs.table | t.first_a = 4 && t.first_b = 7 && t.other = 77 && Iarray.length t.lines = 2})
    (l : {l : Codes.table | Pairs.line t 4 === Some l && holds l.answers 1 2 (-1)}) :
    {u : unit | Pairs.answer t 4 7 = 1 && Pairs.answer t 4 9 = -1 && Pairs.answer t 4 10 = 77
      && Pairs.answer t 4 6 = 77 && Pairs.answer t 3 10 = 77 && Pairs.answer t 6 7 = 77} =
  holds_def l.answers 1 2 (-1); Pairs.line_def t 4;
  Pairs.cell t 4 l 0; Pairs.cell t 4 l 2;
  Codes.listed_def l 10; Codes.listed_def l 6; Pairs.unknown_b t 4 l 10; Pairs.unknown_b t 4 l 6;
  Pairs.unknown_a t 3 10; Pairs.unknown_a t 6 7

(* {1 Means}  The values 1 and 2 and a gap. *)

let digits : {r : Means.small | r.low = 0 && r.high = 9} =
  let r = { low = 0; high = 9 } in ghost_ (Means.fits_def r); r
let signed : {r : Means.small | r.low = -9 && r.high = 9} =
  let r = { low = -9; high = 9 } in ghost_ (Means.fits_def r); r

let (tally @ total) (r : Means.small) (a : int iarray) (x : int) (y : int) (z : {z : int | holds a x y z}) :
    {u : unit | Means.count r a 0 0 = 0 && Means.sum r a 0 0 = 0
      && Means.count r a 0 1 = (if present r x then 1 else 0) && Means.sum r a 0 1 = (if present r x then x else 0)
      && Means.count r a 0 2 = Means.count r a 0 1 + (if present r y then 1 else 0)
      && Means.sum r a 0 2 = Means.sum r a 0 1 + (if present r y then y else 0)
      && Means.count r a 0 3 = Means.count r a 0 2 + (if present r z then 1 else 0)
      && Means.sum r a 0 3 = Means.sum r a 0 2 + (if present r z then z else 0)} =
  holds_def a x y z;
  Means.count_def r a 0 0; Means.count_def r a 0 1; Means.count_def r a 0 2; Means.count_def r a 0 3;
  Means.sum_def r a 0 0; Means.sum_def r a 0 1; Means.sum_def r a 0 2; Means.sum_def r a 0 3;
  known_def r a 0; known_def r a 1; known_def r a 2

let (totals @ total) (u : unit) :
    {u : unit | Means.total digits gap 0 3 (-5) = -5 && Means.total digits gap 0 2 (-5) = 3
      && Means.total digits gap 0 0 (-5) = 0} =
  tally digits gap 1 2 (-1); present_def digits 1; present_def digits 2; present_def digits (-1);
  Means.total_def digits gap 0 3 (-5); Means.total_def digits gap 0 2 (-5); Means.total_def digits gap 0 0 (-5)

(* Two values, 1 and 2: their mean counts when at least two are asked for, and not when three
   are. One value is enough for a mean when no more are asked for, but none is not. *)
let (means @ total) (u : unit) :
    {u : unit | Means.is_mean Rounding.Down digits gap 0 3 2 (-5) 1 && Means.is_mean Rounding.Nearest digits gap 0 3 2 (-5) 2
      && Means.is_mean Rounding.Nearest digits gap 0 3 3 (-5) (-5) && Means.is_mean Rounding.Down digits gap 0 1 1 (-5) 1
      && Means.is_mean Rounding.Down digits gap 0 1 (-1) (-5) 1 && Means.is_mean Rounding.Down digits gap 0 0 0 (-5) (-5)
      && Means.is_mean Rounding.Down signed below 0 2 1 99 (-4) && Means.is_mean Rounding.Nearest signed below 0 2 1 99 (-3)} =
  tally digits gap 1 2 (-1); present_def digits 1; present_def digits 2; present_def digits (-1);
  tally signed below (-3) (-4) 0; present_def signed (-3); present_def signed (-4);
  let down = Rounding.Down in
  let near = Rounding.Nearest in
  Means.is_mean_def down digits gap 0 3 2 (-5) 1; Means.is_mean_def near digits gap 0 3 2 (-5) 2;
  Means.is_mean_def near digits gap 0 3 3 (-5) (-5); Means.is_mean_def down digits gap 0 1 1 (-5) 1;
  Means.is_mean_def down digits gap 0 1 (-1) (-5) 1; Means.is_mean_def down digits gap 0 0 0 (-5) (-5);
  Means.is_mean_def down signed below 0 2 1 99 (-4); Means.is_mean_def near signed below 0 2 1 99 (-3);
  Rounding.rounds_def down 3 2 1; Rounding.rounds_def near 3 2 2; Rounding.rounds_def down 1 1 1;
  Rounding.rounds_def down (-7) 2 (-4); Rounding.rounds_def near (-7) 2 (-3);
  Rounding.Exact.down_def 3 2 1; Rounding.Exact.nearest_def 3 2 2; Rounding.Exact.down_def 1 1 1;
  Rounding.Exact.down_def (-7) 2 (-4); Rounding.Exact.nearest_def (-7) 2 (-3)

(* {1 Best}  The scores 4, 7, 4 with the keys 2, 0, 1. *)

let[@def] rule (largest : bool) (tie : Best.tie) (low : int) = { Best.largest; tie; range = { low; high = 9 } }

let (best @ total) (largest : bool) (tie : Best.tie) (low : int) :
    {u : unit | Best.best_in (rule largest tie low) scores keys
      = (if low <= 4 then (if largest then 1 else match tie with Best.First -> 0 | Best.Smallest_key -> 2)
         else if low <= 7 then 1 else -1)} =
  let u = rule largest tie low in
  let score = item scores in
  let key = item keys in
  holds_def scores 4 7 4; holds_def keys 2 0 1; rule_def largest tie low;
  Best.best_in_def u scores keys;
  Best.best_def u score key 3; Best.best_def u score key 2; Best.best_def u score key 1; Best.best_def u score key 0;
  present_def u.range 4; present_def u.range 7;
  Best.better_def u score key 1 0; Best.better_def u score key 2 0; Best.better_def u score key 2 1

(* {1 Most frequent}  *)

(* Of the codes 1, 2 and -1, the list 4, 7, 4 skips all, and the list 1, 2, -1 none. *)
let (skips @ total) (u : unit) :
    {u : unit | Mode.skipped gap scores 3 = 3 && Mode.skipped gap gap 3 = 0 && Mode.skipped gap below 3 = 3
      && Mode.skipped keys gap 3 = 1} =
  holds_def gap 1 2 (-1); holds_def scores 4 7 4; holds_def below (-3) (-4) 0; holds_def keys 2 0 1;
  let (on @ total) (o : int iarray) (c : int) :
      {u : unit | Iarray.length o <> 3 || Mode.listed o c 3 = (item o 0 = c || item o 1 = c || item o 2 = c)} =
    Mode.listed_def o c 3; Mode.listed_def o c 2; Mode.listed_def o c 1; Mode.listed_def o c 0 in
  let (all @ total) (a : int iarray) (o : int iarray) :
      {u : unit | Mode.skipped a o 3 = (if Mode.listed o (item a 0) (Iarray.length o) then 0 else 1)
        + (if Mode.listed o (item a 1) (Iarray.length o) then 0 else 1)
        + (if Mode.listed o (item a 2) (Iarray.length o) then 0 else 1)} =
    Mode.skipped_def a o 3; Mode.skipped_def a o 2; Mode.skipped_def a o 1; Mode.skipped_def a o 0 in
  all gap scores; all gap gap; all gap below; all keys gap;
  on scores 1; on scores 2; on scores (-1); on gap 1; on gap 2; on gap (-1);
  on below 1; on below 2; on below (-1); on gap 0

(* All three codes occur once, so the first in the list wins: with 2, 0, 1 it is 2. With the
   places in charge, the smallest key wins: the second place, which holds 2, or among the
   values from 0 to 1 the first place. *)
let (modes @ total) (u : unit) : {u : unit | Mode.mode gap keys (-5) = 2 && 0 <= Mode.occurs gap keys (-5) && Mode.mode_place digits gap keys = 1} =
  holds_def gap 1 2 (-1); holds_def keys 2 0 1;
  let (count @ total) (c : int) :
      {u : unit | Mode.votes gap c 3 = (if c = 1 then 1 else 0) + (if c = 2 then 1 else 0) + (if c = -1 then 1 else 0)} =
    Mode.votes_def gap c 3; Mode.votes_def gap c 2; Mode.votes_def gap c 1; Mode.votes_def gap c 0 in
  count 1; count 2; count (-1); count 0;
  Mode.votes_for_def gap keys 0; Mode.votes_for_def gap keys 2; Mode.votes_for_def gap keys 1;
  Mode.most_frequent gap keys (-5) 0; Mode.winner_range gap keys 3; Mode.mode_def gap keys (-5);
  known_def digits gap 0; known_def digits gap 1; known_def digits gap 2;
  present_def digits 1; present_def digits 2; present_def digits (-1);
  Mode.support_def digits gap 0; Mode.support_def digits gap 1; Mode.support_def digits gap 2;
  let p : {p : int | p = Mode.mode_place digits gap keys} = Mode.mode_place digits gap keys in
  Mode.place_means digits gap keys 1 p; Mode.place_means digits gap keys 0 p;
  ()

(* {1 Shares}  1 in 8, 3 in 2, and no share. *)

let (shares @ total) (u : unit) :
    {u : unit | Shares.is_share Rounding.Down Shares.Percent 1 8 (-1) 12 && Shares.is_share Rounding.Nearest Shares.Percent 1 8 (-1) 13
      && Shares.is_share Rounding.Down Shares.Per_thousand 1 8 (-1) 125
      && Shares.is_share Rounding.Down Shares.Per_ten_thousand 1 8 (-1) 1_250
      && Shares.is_share Rounding.Down Shares.Per_million 1 8 (-1) 125_000
      && Shares.is_share Rounding.Down Shares.Percent 3 2 (-1) 150 && Shares.is_share Rounding.Down Shares.Percent 0 8 (-1) 0
      && Shares.is_share Rounding.Down Shares.Percent (-1) 8 (-5) (-5) && Shares.is_share Rounding.Down Shares.Percent 3 0 (-5) (-5)} =
  let (is @ total) (how : Rounding.rounding) (u : Shares.units) (part : int) (whole : int) (missing : int) (q : int) :
      {t : unit | Shares.is_share how u part whole missing q
        = (if 0 <= part && 0 < whole then
            (match how with
             | Rounding.Down -> Rounding.Exact.down (Shares.scaled u part) whole q
             | Rounding.Nearest -> Rounding.Exact.nearest (Shares.scaled u part) whole q)
          else q = missing)} =
    Shares.is_share_def how u part whole missing q; Rounding.rounds_def how (Shares.scaled u part) whole q in
  let down = Rounding.Down in
  let near = Rounding.Nearest in
  is down Shares.Percent 1 8 (-1) 12; is near Shares.Percent 1 8 (-1) 13; is down Shares.Per_thousand 1 8 (-1) 125;
  is down Shares.Per_ten_thousand 1 8 (-1) 1_250; is down Shares.Per_million 1 8 (-1) 125_000;
  is down Shares.Percent 3 2 (-1) 150; is down Shares.Percent 0 8 (-1) 0;
  is down Shares.Percent (-1) 8 (-5) (-5); is down Shares.Percent 3 0 (-5) (-5);
  Shares.scaled_def Shares.Percent 1; Shares.scaled_def Shares.Per_thousand 1; Shares.scaled_def Shares.Per_ten_thousand 1;
  Shares.scaled_def Shares.Per_million 1; Shares.scaled_def Shares.Percent 3; Shares.scaled_def Shares.Percent 0;
  Rounding.Exact.down_def 100 8 12; Rounding.Exact.nearest_def 100 8 13; Rounding.Exact.down_def 1_000 8 125;
  Rounding.Exact.down_def 10_000 8 1_250; Rounding.Exact.down_def 1_000_000 8 125_000;
  Rounding.Exact.down_def 300 2 150; Rounding.Exact.down_def 0 8 0

(* {1 Quotients of sums}  4 and 7 over 1 and 2: 11 in 3, without the pair 4 and -1. *)

let (quotients @ total) (r : {r : Ratios.ranges | r.top.low = 0 && r.top.high = 9 && r.bottom.low = 0 && r.bottom.high = 9}) :
    {u : unit | Ratios.is_mean Rounding.Down r scores gap 0 3 (-5) 3 && Ratios.is_mean Rounding.Nearest r scores gap 0 3 (-5) 4
      && Ratios.is_share Rounding.Nearest Shares.Percent r gap scores 0 3 (-5) 27
      && Ratios.is_mean Rounding.Down r scores gap 2 3 (-5) (-5)} =
  holds_def gap 1 2 (-1); holds_def scores 4 7 4;
  Ratios.sum_def r scores gap scores 0 3; Ratios.sum_def r scores gap scores 0 2; Ratios.sum_def r scores gap scores 0 1;
  Ratios.sum_def r scores gap scores 0 0; Ratios.sum_def r scores gap gap 0 3; Ratios.sum_def r scores gap gap 0 2;
  Ratios.sum_def r scores gap gap 0 1; Ratios.sum_def r scores gap gap 0 0;
  Ratios.sum_def r scores gap gap 2 3; Ratios.sum_def r scores gap gap 2 2;
  Ratios.sum_def r gap scores gap 0 3; Ratios.sum_def r gap scores gap 0 2; Ratios.sum_def r gap scores gap 0 1;
  Ratios.sum_def r gap scores gap 0 0; Ratios.sum_def r gap scores scores 0 3; Ratios.sum_def r gap scores scores 0 2;
  Ratios.sum_def r gap scores scores 0 1; Ratios.sum_def r gap scores scores 0 0;
  let (b @ total) (k : int) : {u : unit | Ratios.both r scores gap k = Ratios.both r gap scores k
      && Ratios.both r scores gap k = (k = 0 || k = 1)} =
    Ratios.both_def r scores gap k; Ratios.both_def r gap scores k;
    known_def r.top scores k; known_def r.bottom gap k; known_def r.top gap k; known_def r.bottom scores k;
    item_def scores k; item_def gap k;
    present_def r.top (item scores k); present_def r.bottom (item gap k);
    present_def r.top (item gap k); present_def r.bottom (item scores k) in
  b 0; b 1; b 2;
  let down = Rounding.Down in
  let near = Rounding.Nearest in
  Ratios.is_mean_def down r scores gap 0 3 (-5) 3; Ratios.is_mean_def near r scores gap 0 3 (-5) 4;
  Ratios.is_mean_def down r scores gap 2 3 (-5) (-5);
  Ratios.is_share_def near Shares.Percent r gap scores 0 3 (-5) 27; Shares.is_share_def near Shares.Percent 3 11 (-5) 27;
  Shares.scaled_def Shares.Percent 3;
  Rounding.rounds_def down 11 3 3; Rounding.rounds_def near 11 3 4; Rounding.rounds_def near 300 11 27;
  Rounding.Exact.down_def 11 3 3; Rounding.Exact.nearest_def 11 3 4; Rounding.Exact.nearest_def 300 11 27
