(* One watershed in words that all differ, in the order of the README: whatever input stands there has
   each number in its field. And one report whose results all differ. *)
open Values
open Spelled
open Report_spec
open Format

let empty_row : int iarray = [: :]

let words : int iarray = [:
  1; 2;                                     (* n k *)
  3; 4; 5; 6; 7; 8; 9; 10; 11;              (* least drop crit level weeks sure peak by dates *)
  12;                                       (* farmland *)
  1; 101; 1; 102; 1; 103; 1; 104; 1; 105;   (* rain kharif runoff storage intensity *)
  1; 106; 1; 107; 1; 108;                   (* one two three *)
  1; 1; 109;                                (* labels *)
  1; 110; 1; 111; 1; 112; 1; 113 :]         (* spell onset ndvi season *)

let (in_its_place @ total) (i : input) (e : {e : int | stand words 0 (pieces i) e}) :
    {u : unit | i.n = 1 && i.k = 2 && i.least = 3 && i.drop = 4 && i.crit = 5 && i.level = 6 && i.weeks = 7 && i.sure = 8 && i.peak = 9 && i.by = 10 && i.dates = 11 && i.farmland = 12
      && item i.rain 0 = 101 && item i.kharif 0 = 102 && item i.runoff 0 = 103 && item i.storage 0 = 104 && item i.intensity 0 = 105 && item i.one 0 = 106 && item i.two 0 = 107
      && item i.three 0 = 108 && (match Vox_iarray.at i.labels 0 with Some l -> item l 0 = 109 | None -> false) && item i.spell 0 = 110 && item i.onset 0 = 111 && item i.ndvi 0 = 112
      && item i.season 0 = 113 && e = 39} =
  let w = words in
  item_def w 0; item_def w 1; item_def w 2; item_def w 3; item_def w 4; item_def w 5; item_def w 6; item_def w 7; item_def w 8; item_def w 9;
  item_def w 10; item_def w 11; item_def w 12; item_def w 13; item_def w 14; item_def w 15; item_def w 16; item_def w 17; item_def w 18;
  item_def w 19; item_def w 20; item_def w 21; item_def w 22; item_def w 23; item_def w 24; item_def w 25; item_def w 26; item_def w 27;
  item_def w 28; item_def w 29; item_def w 30; item_def w 31; item_def w 32; item_def w 33; item_def w 34; item_def w 35; item_def w 36;
  item_def w 37; item_def w 38;
  Format_facts.same_place w 0 i e; Format_facts.all_starts w 0; is_input_def w 0 i; next_def w 0 12;
  let (list @ total) (k : {k : int | 12 <= k && k <= 37 && item w k = 1}) (r : int iarray) : {u : unit | row_end w k = k + 2 && (not (row_is w k r) || item r 0 = item w (k + 1))} =
    row_ends_at w k; if row_is w k r then begin row_is_def w k r; row_at w k r 0 end else () in
  list 12 i.rain; list 14 i.kharif; list 16 i.runoff; list 18 i.storage; list 20 i.intensity; list 22 i.one; list 24 i.two; list 26 i.three;
  let one = row_end w in let is = row_is w in
  not_too_long 1_000_000_000_000_000 one w 28; things_end_def one 1 29; things_end_def one 0 29; list 29 empty_row; things_end_def one 0 31;
  list_is_def is one w 28 i.labels; list_at 1_000_000_000_000_000 is one w 28 i.labels 0; Vox_iarray.at_get i.labels 0; list 29 (Iarray.Refined.get i.labels 0);
  list 31 i.spell; list 33 i.onset; list 35 i.ndvi; list 37 i.season

let report : report = {
  rain_mean = 1; runoff_mean = 2; storage_mean = 3; rain_trend = 4; intensity_trend = 5; ground_trend = 6; ndvi_trend = 7; intensity_mean = 8; intensity_slope = 9; kharif_share = 10;
  one_share = 11Z; two_share = 12Z; three_share = 13Z; drought_category = 14; drought_weeks = 15; spell_mean = 16; spell_max = 17; onset_range = 18; onset_first = 19; onset_last = 20;
  ndvi_mean = 21; ndvi_slope = 22; running = empty_row; yearly = empty_row }

(* The first watershed has this report, and the second one is refused. *)
let (two_pages @ total) (c : {c : Program.case | c.Program.report === Some report}) (d : {d : Program.case | d.Program.report === None}) :
    {u : unit | Program.all_pages [c; d] === [
      [ { name = "watershed"; value = Some 1Z };
        { name = "rain_mean"; value = Some 1Z }; { name = "runoff_mean"; value = Some 2Z }; { name = "storage_mean"; value = Some 3Z }; { name = "rain_trend"; value = Some 4Z };
        { name = "intensity_trend"; value = Some 5Z }; { name = "ground_trend"; value = Some 6Z }; { name = "ndvi_trend"; value = Some 7Z }; { name = "intensity_mean"; value = Some 8Z };
        { name = "intensity_slope"; value = Some 9Z }; { name = "kharif_share"; value = Some 10Z }; { name = "one_share"; value = Some 11Z }; { name = "two_share"; value = Some 12Z };
        { name = "three_share"; value = Some 13Z }; { name = "drought_category"; value = Some 14Z }; { name = "drought_weeks"; value = Some 15Z }; { name = "spell_mean"; value = Some 16Z };
        { name = "spell_max"; value = Some 17Z }; { name = "onset_range"; value = Some 18Z }; { name = "onset_first"; value = Some 19Z }; { name = "onset_last"; value = Some 20Z };
        { name = "ndvi_mean"; value = Some 21Z }; { name = "ndvi_slope"; value = Some 22Z } ];
      [ { name = "watershed"; value = Some 2Z }; { name = "refused"; value = None } ] ]} =
  let _ = report in
  Program.all_pages_def [c; d]; Program.pages_def 1 [c; d]; Program.pages_def 2 [d]; Program.pages_def 3 []; lines_def 1 (Some report); lines_def 2 None;
  small_def "watershed" 1; small_def "watershed" 2;
  small_def "rain_mean" 1; small_def "runoff_mean" 2; small_def "storage_mean" 3; small_def "rain_trend" 4; small_def "intensity_trend" 5; small_def "ground_trend" 6;
  small_def "ndvi_trend" 7; small_def "intensity_mean" 8; small_def "intensity_slope" 9; small_def "kharif_share" 10; small_def "drought_category" 14;
  small_def "drought_weeks" 15; small_def "spell_mean" 16; small_def "spell_max" 17; small_def "onset_range" 18; small_def "onset_first" 19; small_def "onset_last" 20;
  small_def "ndvi_mean" 21; small_def "ndvi_slope" 22
