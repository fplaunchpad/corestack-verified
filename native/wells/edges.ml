(* Worked examples of the rule, proved in its own numbers. All 13 of them, those of section 5 and the ends of
   all ranges also run through the program: see edges.py. f is a flux of 34,722,222, or 3 mm a day. *)
open Values
open Exact
open Rule

let[@def transparent] m = -1_000_000_000_000

(* R(1, 2), R(-1, 2) and R(-5, 2), and example 13: a half goes up on both sides of 0. *)
let (halves @ total) () : {u : unit | R.r 1Z 2Z = 1Z && R.r (-1Z) 2Z = 0Z && R.r (-5Z) 2Z = (-2Z) && R.r 1_000_000_000Z 666_666_667Z = 1Z && R.r 1_000_000_000Z 400_000_000Z = 3Z && R.r (-1_000_000_000Z) 400_000_000Z = (-2Z)} =
  R.r_def 1Z 2Z; R.r_def (-1Z) 2Z; R.r_def (-5Z) 2Z; R.r_def 1_000_000_000Z 666_666_667Z; R.r_def 1_000_000_000Z 400_000_000Z; R.r_def (-1_000_000_000Z) 400_000_000Z

(* {1 Examples 1 to 3: rain}  A day of 24 images with the rates 1,000, and the same day without hour 5. *)

let one : column = [: 1_000 :]
let day_hours : column = [: 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23 :]
let day_rates : rows = [: one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one :]
let lost_hours : column = [: 0; 1; 2; 3; 4; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23 :]
let lost_rates : rows = [: one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one; one :]

(* [n] images of the hours of day 0 with the rate 1,000. *)
let rec (alike @ total) (h : Rain.hourly) (n : {n : int | 0 <= n && n <= 24})
    (fact : ((k : {k : int | 0 <= k && k < n}) -> {u : unit | h.start <= item h.hours k && item h.hours k <= h.start + 23 && Rain.rate h k 0 = 1_000}) @ total) :
    {u : unit | Rain.number h 0 0 n = n && Rain.total h 0 0 n = Bigint.of_int (1_000 * n)} =
  Rain.number_def h 0 0 n; Rain.total_def h 0 0 n;
  if n = 0 then () else begin fact (n - 1); Rain.counts_def h 0 0 (n - 1); Rain.in_day_def h.start 0 (item h.hours (n - 1)); alike h (n - 1) (fun k -> fact k) end
[@@decreases let n : int = n in n]

let (rain @ total) (need : {n : int | 20 <= n && n <= 23}) :
    {u : unit | Rain.rain { Rain.hours = day_hours; rates = day_rates; need = 24; start = 0 } 0 0 = 24_000
      && Rain.rain { Rain.hours = lost_hours; rates = lost_rates; need = 24; start = 0 } 0 0 = m && Rain.rain { Rain.hours = lost_hours; rates = lost_rates; need; start = 0 } 0 0 = 24_000} =
  let whole_day = { Rain.hours = day_hours; rates = day_rates; need = 24; start = 0 } in
  let lost = { Rain.hours = lost_hours; rates = lost_rates; need = 24; start = 0 } in let kept = { Rain.hours = lost_hours; rates = lost_rates; need; start = 0 } in
  item_def one 0;
  alike whole_day 24 (fun k -> item_def day_hours k; Rain.rate_def whole_day k 0; Vox_iarray.at_get day_rates k);
  alike lost 23 (fun k -> item_def lost_hours k; Rain.rate_def lost k 0; Vox_iarray.at_get lost_rates k);
  alike kept 23 (fun k -> item_def lost_hours k; Rain.rate_def kept k 0; Vox_iarray.at_get lost_rates k);
  Rain.rain_def whole_day 0 0; Rain.rain_def lost 0 0; Rain.rain_def kept 0 0; R.r_def 576_000Z 24Z; R.r_def 552_000Z 23Z; whole_def 24_000Z

(* {1 Example 5: a mean}  The ids of the pixels, and their values. Pixel 5 has no watershed, and no pixel is in watershed 4. *)

let ids : column = [: 1; 1; 1; 2; 0; 3 :]
let values : column = [: 10_000; -1_000_000_000_000; 20_001; 0; 99; -1_000_000_000_000 :]
let filled : column = [: 10_000; 0; 20_001; 0; 99; 0 :]

let (sums @ total) (v : column) (k : int) :
    {u : unit | Front.lines (item ids) (item v) k 0 6 = (if k = 1 && item v 0 <> m then 1 else 0) + (if k = 1 && item v 1 <> m then 1 else 0) + (if k = 1 && item v 2 <> m then 1 else 0) + (if k = 2 && item v 3 <> m then 1 else 0)
        + (if k = 0 && item v 4 <> m then 1 else 0) + (if k = 3 && item v 5 <> m then 1 else 0)
      && (k <> 1 || Front.summed (item ids) (item v) k 0 6 = Bigint.add (if item v 0 = m then 0Z else Bigint.of_int (item v 0)) (Bigint.add (if item v 1 = m then 0Z else Bigint.of_int (item v 1)) (if item v 2 = m then 0Z else Bigint.of_int (item v 2))))
      && (k <> 2 || Front.summed (item ids) (item v) k 0 6 = (if item v 3 = m then 0Z else Bigint.of_int (item v 3))) && (k <> 3 || Front.summed (item ids) (item v) k 0 6 = (if item v 5 = m then 0Z else Bigint.of_int (item v 5)))} =
  let key = item ids in let v = item v in
  item_def ids 0; item_def ids 1; item_def ids 2; item_def ids 3; item_def ids 4; item_def ids 5;
  Front.lines_def key v k 0 6; Front.lines_def key v k 1 6; Front.lines_def key v k 2 6; Front.lines_def key v k 3 6; Front.lines_def key v k 4 6; Front.lines_def key v k 5 6; Front.lines_def key v k 6 6;
  Front.summed_def key v k 0 6; Front.summed_def key v k 1 6; Front.summed_def key v k 2 6; Front.summed_def key v k 3 6; Front.summed_def key v k 4 6; Front.summed_def key v k 5 6; Front.summed_def key v k 6 6

let (means @ total) () :
    {u : unit | Lines.mean (item ids) (item values) 1 6 = 15_001 && Lines.mean (item ids) (item values) 2 6 = 0 && Lines.mean (item ids) (item values) 3 6 = m && Lines.mean (item ids) (item values) 4 6 = m
      && Lines.mean (item ids) (item filled) 1 6 = 10_000 && Lines.mean (item ids) (item filled) 2 6 = 0 && Lines.mean (item ids) (item filled) 3 6 = 0 && Lines.mean (item ids) (item filled) 4 6 = m} =
  item_def values 0; item_def values 1; item_def values 2; item_def values 3; item_def values 4; item_def values 5; item_def filled 0; item_def filled 1; item_def filled 2; item_def filled 3; item_def filled 4; item_def filled 5;
  let (one @ total) (k : int) : {u : unit | Lines.mean (item ids) (item values) k 6 = (if Front.lines (item ids) (item values) k 0 6 = 0 then m else whole (R.r (Front.summed (item ids) (item values) k 0 6) (Bigint.of_int (Front.lines (item ids) (item values) k 0 6))))
      && Lines.mean (item ids) (item filled) k 6 = (if Front.lines (item ids) (item filled) k 0 6 = 0 then m else whole (R.r (Front.summed (item ids) (item filled) k 0 6) (Bigint.of_int (Front.lines (item ids) (item filled) k 0 6))))} =
    Front.from_front (item ids) (item values) k 6; Front.from_front (item ids) (item filled) k 6; Lines.mean_def (item ids) (item values) k 6; Lines.mean_def (item ids) (item filled) k 6 in
  one 1; one 2; one 3; one 4; sums values 1; sums values 2; sums values 3; sums values 4; sums filled 1; sums filled 2; sums filled 3; sums filled 4;
  R.r_def 30_001Z 2Z; R.r_def 30_001Z 3Z; R.r_def 0Z 1Z; whole_def 15_001Z; whole_def 10_000Z; whole_def 0Z

(* {1 Example 10: a zone}  14 days of July with f, 2f and M in the cells 0, 1 and 2. *)

let[@def] sum_of (c : int) = if c = 0 then 486_111_108 else if c = 1 then 972_222_216 else -1_000_000_000_000

(* What cell [k] of a list adds, if it has a sum. *)
let[@def transparent] counted (z : Zone_mean.zone) (centre : bool) (cells : column) (k : int) =
  if k < Iarray.length cells && present (sum_of (item cells k)) then Bigint.of_int (if not centre && z.by_share then item z.share k else 1) else 0Z
let[@def transparent] water (z : Zone_mean.zone) (centre : bool) (cells : column) (k : int) =
  if k < Iarray.length cells && present (sum_of (item cells k)) then Bigint.mul (Bigint.of_int (sum_of (item cells k))) (Bigint.of_int (if not centre && z.by_share then item z.share k else 1)) else 0Z

(* A list of at most two cells, written out. *)
let (two @ total) (z : Zone_mean.zone) (centre : bool) (cells : column) :
    {u : unit | let n = Iarray.length cells in 2 < n || (Zone_mean.some sum_of cells n = ((0 < n && present (sum_of (item cells 0))) || (1 < n && present (sum_of (item cells 1))))
      && Zone_mean.weight z centre sum_of cells n = Bigint.add (counted z centre cells 0) (counted z centre cells 1)
      && Zone_mean.amount z centre sum_of cells n = Bigint.add (water z centre cells 0) (water z centre cells 1))} =
  Zone_mean.some_def sum_of cells 0; Zone_mean.some_def sum_of cells 1; Zone_mean.some_def sum_of cells 2; Zone_mean.factor_def z centre 0; Zone_mean.factor_def z centre 1;
  Zone_mean.weight_def z centre sum_of cells 0; Zone_mean.weight_def z centre sum_of cells 1; Zone_mean.weight_def z centre sum_of cells 2;
  Zone_mean.amount_def z centre sum_of cells 0; Zone_mean.amount_def z centre sum_of cells 1; Zone_mean.amount_def z centre sum_of cells 2

let[@def transparent] mean_of (centre : column) (touched : column) (share : column) (by_share : bool) = Zone_mean.mean { Zone_mean.centre; touched; share; by_share } sum_of 86_400Z 1_000_000_000Z

let (written_out @ total) (centre : column) (touched : column) (share : column) (by_share : bool) :
      {u : unit | let z = { Zone_mean.centre; touched; share; by_share } in let part (inside : bool) (cells : column) =
          let n = Iarray.length cells in whole (R.r (Bigint.mul 86_400Z (Zone_mean.amount z inside sum_of cells n)) (Bigint.mul 1_000_000_000Z (Zone_mean.weight z inside sum_of cells n))) in
        mean_of centre touched share by_share = (if Zone_mean.some sum_of centre (Iarray.length centre) then part true centre else if Zone_mean.some sum_of touched (Iarray.length touched) then part false touched else m)} =
    let z = { Zone_mean.centre; touched; share; by_share } in
    Zone_mean.mean_def z sum_of 86_400Z 1_000_000_000Z; Zone_mean.mean_of_def z true sum_of centre 86_400Z 1_000_000_000Z; Zone_mean.mean_of_def z false sum_of touched 86_400Z 1_000_000_000Z

(* Any lists of these cells and shares. *)
let (centres @ total) (at_0 : {c : column | Iarray.length c = 1 && item c 0 = 0}) (at_0_1 : {c : column | Iarray.length c = 2 && item c 0 = 0 && item c 1 = 1}) (share : column) (at_2 : {c : column | Iarray.length c = 1 && item c 0 = 2}) (at_0_2 : {c : column | Iarray.length c = 2 && item c 0 = 0 && item c 1 = 2}) :
    {u : unit | mean_of at_0 at_0_1 share false = 42_000 && mean_of at_2 at_0_2 share false = 42_000 && mean_of at_2 at_2 share false = m} =
  sum_of_def 0; sum_of_def 1; sum_of_def 2;
  written_out at_0 at_0_1 share false; two { Zone_mean.centre = at_0; touched = at_0_1; share = share; by_share = false } true at_0; two { Zone_mean.centre = at_0; touched = at_0_1; share = share; by_share = false } false at_0_1;
  written_out at_2 at_0_2 share false; two { Zone_mean.centre = at_2; touched = at_0_2; share = share; by_share = false } true at_2; two { Zone_mean.centre = at_2; touched = at_0_2; share = share; by_share = false } false at_0_2;
  written_out at_2 at_2 share false; two { Zone_mean.centre = at_2; touched = at_2; share = share; by_share = false } true at_2; two { Zone_mean.centre = at_2; touched = at_2; share = share; by_share = false } false at_2;
  R.r_def 41_999_999_731_200Z 1_000_000_000Z; whole_def 42_000Z

let (only_touched @ total) (none : {c : column | Iarray.length c = 0}) (at_0_1 : {c : column | Iarray.length c = 2 && item c 0 = 0 && item c 1 = 1}) (share : column) :
    {u : unit | mean_of none at_0_1 share false = 63_000} =
  sum_of_def 0; sum_of_def 1; sum_of_def 2;
  written_out none at_0_1 share false; two { Zone_mean.centre = none; touched = at_0_1; share = share; by_share = false } true none; two { Zone_mean.centre = none; touched = at_0_1; share = share; by_share = false } false at_0_1;
  R.r_def 125_999_999_193_600Z 2_000_000_000Z; whole_def 63_000Z

let (by_share @ total) (none : {c : column | Iarray.length c = 0}) (at_0_1 : {c : column | Iarray.length c = 2 && item c 0 = 0 && item c 1 = 1}) (unlike : {c : column | Iarray.length c = 2 && item c 0 = 900_000 && item c 1 = 100_000}) :
    {u : unit | mean_of none at_0_1 unlike true = 46_200 && mean_of none at_0_1 unlike false = 63_000} =
  sum_of_def 0; sum_of_def 1; sum_of_def 2;
  written_out none at_0_1 unlike true; two { Zone_mean.centre = none; touched = at_0_1; share = unlike; by_share = true } true none; two { Zone_mean.centre = none; touched = at_0_1; share = unlike; by_share = true } false at_0_1;
  written_out none at_0_1 unlike false; two { Zone_mean.centre = none; touched = at_0_1; share = unlike; by_share = false } true none; two { Zone_mean.centre = none; touched = at_0_1; share = unlike; by_share = false } false at_0_1;
  R.r_def 46_199_999_704_320_000_000Z 1_000_000_000_000_000Z; R.r_def 125_999_999_193_600Z 2_000_000_000Z; whole_def 46_200Z; whole_def 63_000Z

(* {1 Examples 11 to 13, and point 1 of section 5}  The three depend on [yield], [known] and [part] of the input. *)

let (balances @ total) () : {u : unit | balance 937_060 112_350 732_776 = 91_934 && balance 937_060 m 732_776 = m && balance m 0 0 = m && balance 0 0 m = m && balance 0 91_934 0 = -91_934} =
  balance_def 937_060 112_350 732_776; balance_def 937_060 m 732_776; balance_def m 0 0; balance_def 0 0 m; balance_def 0 91_934 0

let (depths @ total) (i : {i : input | i.part = 5_000 && 0 <= Iarray.length i.yield}) (w : int) :
    {u : unit | let y = item i.yield w in let k = item i.known w in
      (not (y = 20_000_000 && 5_000 <= k) || (well_depth i w 91_934 = 4_596_700 && well_depth i w (-91_934) = -4_596_700 && well_depth i w 0 = 0 && well_depth i w m = m))
      && (not (k = 4_999 || k = m || y = 0 || y = m) || well_depth i w 91_934 = m)
      && (not (y = 666_666_667 && 5_000 <= k) || well_depth i w 1 = 1) && (not (y = 400_000_000 && 5_000 <= k) || (well_depth i w 1 = 3 && well_depth i w (-1) = -2))
      && (not (y = 1 && 5_000 <= k) || well_depth i w (-1_000) = m)
      && (not (y = 1_000 && 5_000 <= k) || (well_depth i w 10_000 = 10_000_000_000 && well_depth i w 10_001 = m && well_depth i w (-10_000) = -10_000_000_000 && well_depth i w (-10_001) = m))} =
  halves ();
  well_depth_def i w 91_934; well_depth_def i w (-91_934); well_depth_def i w 0; well_depth_def i w m; well_depth_def i w 1; well_depth_def i w (-1); well_depth_def i w (-1_000);
  well_depth_def i w 10_000; well_depth_def i w 10_001; well_depth_def i w (-10_000); well_depth_def i w (-10_001);
  R.r_def 91_934_000_000_000Z 20_000_000Z; R.r_def (-91_934_000_000_000Z) 20_000_000Z; R.r_def 0Z 20_000_000Z; R.r_def (-1_000_000_000_000Z) 1Z;
  R.r_def 10_000_000_000_000Z 1_000Z; R.r_def 10_001_000_000_000Z 1_000Z; R.r_def (-10_000_000_000_000Z) 1_000Z; R.r_def (-10_001_000_000_000Z) 1_000Z;
  whole_def 4_596_700Z; whole_def (-4_596_700Z); whole_def 0Z; whole_def 1Z; whole_def 3Z; whole_def (-2Z); whole_def 10_000_000_000Z; whole_def (-10_000_000_000Z)

let[@def] seven (y : int) = match y with 0 -> 4_596_700 | 1 -> -2_326_450 | 2 -> -5_352_750 | 3 -> 7_507_500 | 4 -> 10_318_200 | 5 -> -10_526_750 | _ -> -1_000_000_000_000

let (nets @ total) () : {u : unit | plus seven 0 5 = 14_743_200 && plus seven 1 6 = -380_250 && plus seven 2 7 = m && plus seven 3 3 = 0} =
  seven_def 0; seven_def 1; seven_def 2; seven_def 3; seven_def 4; seven_def 5; seven_def 6;
  let (go @ total) (a : {a : int | 0 <= a && a <= 2}) : {u : unit | gaps seven a (a + 5) = (if a = 2 then 1 else 0)
      && (a = 2 || sum seven a (a + 5) = Bigint.of_int (seven a + seven (a + 1) + seven (a + 2) + seven (a + 3) + seven (a + 4)))} =
    gaps_def seven a a; gaps_def seven a (a + 1); gaps_def seven a (a + 2); gaps_def seven a (a + 3); gaps_def seven a (a + 4); gaps_def seven a (a + 5);
    sum_def seven a a; sum_def seven a (a + 1); sum_def seven a (a + 2); sum_def seven a (a + 3); sum_def seven a (a + 4); sum_def seven a (a + 5) in
  go 0; go 1; go 2; gaps_def seven 3 3; sum_def seven 3 3;
  plus_def seven 0 5; plus_def seven 1 6; plus_def seven 2 7; plus_def seven 3 3; whole_def 14_743_200Z; whole_def (-380_250Z); whole_def 0Z

(* {1 Limits} *)

let (limits @ total) () : {u : unit | not (above 100_000_000) && above 100_000_001 && not (above m)} = above_def 100_000_000; above_def 100_000_001; above_def m
