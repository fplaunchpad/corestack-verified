(* The two ways in which [format.ml] says where an input stands agree, one input stands at a place, and
   the results have their names. *)
open Values
open Spelled
open Report_spec
open Format

(* {1 Places} *)

(* A thing ends behind its first word and in the file, or not at all. *)
let (row_place @ total) (w : words) (k : int) : {u : unit | row_end w k = -1 || (0 <= k && k < row_end w k && row_end w k <= Iarray.length w)} =
  row_end_def w k; next_def w (k + 1) (item w k)

let rec (rows_place @ total) (w : words) (n : int) (k : {k : int | k <= Iarray.length w}) :
    {u : unit | things_end (row_end w) n k = -1 || (0 <= k && k <= things_end (row_end w) n k && things_end (row_end w) n k <= Iarray.length w)} =
  things_end_def (row_end w) n k; row_place w k;
  if k < 0 || n <= 0 then () else rows_place w (n - 1) (row_end w k)
[@@decreases let n : int = n in if 0 < n then n else 0]

let (labels_place @ total) (w : words) (k : int) :
    {u : unit | list_end 1_000_000_000_000_000 (row_end w) w k = -1 || (0 <= k && k < list_end 1_000_000_000_000_000 (row_end w) w k && list_end 1_000_000_000_000_000 (row_end w) w k <= Iarray.length w)} =
  list_end_def 1_000_000_000_000_000 (row_end w) w k; if there w k then rows_place w (item w k) (k + 1) else ()

let rec (start_place @ total) (w : words) (k : int) (list : {l : int | 0 <= l && l <= 13}) :
    {u : unit | start w k list = -1 || (0 <= k && k < start w k list && 12 + list <= start w k list - k && start w k list <= Iarray.length w)} =
  start_def w k list; next_def w k 12;
  if list = 0 then () else begin
    start_place w k (list - 1); row_place w (start w k (list - 1)); labels_place w (start w k (list - 1))
  end
[@@decreases let list : int = list in list]

(* {1 Both ways agree} *)

let (all_starts @ total) (w : words) (k : int) :
    {u : unit | start w k 0 = next w k 12 && start w k 1 = row_end w (start w k 0) && start w k 2 = row_end w (start w k 1) && start w k 3 = row_end w (start w k 2)
      && start w k 4 = row_end w (start w k 3) && start w k 5 = row_end w (start w k 4) && start w k 6 = row_end w (start w k 5) && start w k 7 = row_end w (start w k 6)
      && start w k 8 = row_end w (start w k 7) && start w k 9 = list_end 1_000_000_000_000_000 (row_end w) w (start w k 8) && start w k 10 = row_end w (start w k 9)
      && start w k 11 = row_end w (start w k 10) && start w k 12 = row_end w (start w k 11) && start w k 13 = row_end w (start w k 12)} =
  start_def w k 0; start_def w k 1; start_def w k 2; start_def w k 3; start_def w k 4; start_def w k 5; start_def w k 6; start_def w k 7; start_def w k 8; start_def w k 9;
  start_def w k 10; start_def w k 11; start_def w k 12; start_def w k 13

(* When the last list ends, all of them begin in the file. *)
let (inside @ total) (w : words) (k : {k : int | 0 <= start w k 13}) :
    {u : unit | 0 <= start w k 0 && 0 <= start w k 1 && 0 <= start w k 2 && 0 <= start w k 3 && 0 <= start w k 4 && 0 <= start w k 5 && 0 <= start w k 6 && 0 <= start w k 7
      && 0 <= start w k 8 && 0 <= start w k 9 && 0 <= start w k 10 && 0 <= start w k 11 && 0 <= start w k 12} =
  all_starts w k; row_place w (start w k 12); row_place w (start w k 11); row_place w (start w k 10); row_place w (start w k 9); labels_place w (start w k 8);
  row_place w (start w k 7); row_place w (start w k 6); row_place w (start w k 5); row_place w (start w k 4); row_place w (start w k 3); row_place w (start w k 2);
  row_place w (start w k 1); row_place w (start w k 0)

let (same_place @ total) (w : words) (k : int) (i : input) (e : int) :
    {u : unit | stand w k (pieces i) e = (is_input w k i && start w k 13 = e && 0 <= e)} =
  all_starts w k; next_def w k 12; pieces_def i; is_input_def w k i; row_is_def w (start w k 0) i.rain; row_place w (start w k 12);
  let l12 = [Row i.season] in let l11 = Row i.ndvi :: l12 in let l10 = Row i.onset :: l11 in let l9 = Row i.spell :: l10 in let l8 = Rows i.labels :: l9 in
  let l7 = Row i.three :: l8 in let l6 = Row i.two :: l7 in let l5 = Row i.one :: l6 in let l4 = Row i.intensity :: l5 in let l3 = Row i.storage :: l4 in
  let l2 = Row i.runoff :: l3 in let l1 = Row i.kharif :: l2 in let l0 = Row i.rain :: l1 in
  let m11 = One i.farmland :: l0 in let m10 = One i.dates :: m11 in let m9 = One i.by :: m10 in let m8 = One i.peak :: m9 in let m7 = One i.sure :: m8 in
  let m6 = One i.weeks :: m7 in let m5 = One i.level :: m6 in let m4 = One i.crit :: m5 in let m3 = One i.drop :: m4 in let m2 = One i.least :: m3 in let m1 = One i.k :: m2 in
  stand_def w k (One i.n :: m1) e; stand_def w (k + 1) m1 e; stand_def w (k + 2) m2 e; stand_def w (k + 3) m3 e; stand_def w (k + 4) m4 e; stand_def w (k + 5) m5 e;
  stand_def w (k + 6) m6 e; stand_def w (k + 7) m7 e; stand_def w (k + 8) m8 e; stand_def w (k + 9) m9 e; stand_def w (k + 10) m10 e; stand_def w (k + 11) m11 e;
  stand_def w (k + 12) l0 e; stand_def w (start w k 1) l1 e; stand_def w (start w k 2) l2 e; stand_def w (start w k 3) l3 e; stand_def w (start w k 4) l4 e;
  stand_def w (start w k 5) l5 e; stand_def w (start w k 6) l6 e; stand_def w (start w k 7) l7 e; stand_def w (start w k 8) l8 e; stand_def w (start w k 9) l9 e;
  stand_def w (start w k 10) l10 e; stand_def w (start w k 11) l11 e; stand_def w (start w k 12) l12 e; stand_def w (start w k 13) [] e

(* At most one input stands at a place, and it ends at one place. *)
let (one_input @ total) (w : words) (k : int) (i : input) (e : {e : int | stand w k (pieces i) e}) (j : input) (f : {f : int | stand w k (pieces j) f}) :
    {u : unit | i === j && e = f} =
  same_place w k i e; same_place w k j f; is_input_def w k i; is_input_def w k j;
  row_same w (start w k 0) i.rain j.rain; row_same w (start w k 1) i.kharif j.kharif; row_same w (start w k 2) i.runoff j.runoff; row_same w (start w k 3) i.storage j.storage;
  row_same w (start w k 4) i.intensity j.intensity; row_same w (start w k 5) i.one j.one; row_same w (start w k 6) i.two j.two; row_same w (start w k 7) i.three j.three;
  list_same (row_is w) (row_end w) (fun k a b -> row_same w k a b) w (start w k 8) i.labels j.labels;
  row_same w (start w k 9) i.spell j.spell; row_same w (start w k 10) i.onset j.onset; row_same w (start w k 11) i.ndvi j.ndvi; row_same w (start w k 12) i.season j.season

(* Where the reader finds no end, no input stands, whatever it is and wherever it would end. *)
let (nothing_stands @ total) (w : words) (k : {k : int | start w k 13 = -1}) (i : input) (e : int) : {u : unit | not (stand w k (pieces i) e)} = same_place w k i e

(* {1 The results by name} *)

let[@def] result (r : report) (name : string) : Bigint.t option =
  let small (v : int) = Some (Bigint.of_int v) in
  match name with
  | "rain_mean" -> small r.rain_mean | "rain_trend" -> small r.rain_trend
  | "runoff_mean" -> small r.runoff_mean
  | "storage_mean" -> small r.storage_mean | "ground_trend" -> small r.ground_trend
  | "intensity_mean" -> small r.intensity_mean | "intensity_trend" -> small r.intensity_trend | "intensity_slope" -> small r.intensity_slope
  | "ndvi_mean" -> small r.ndvi_mean | "ndvi_trend" -> small r.ndvi_trend | "ndvi_slope" -> small r.ndvi_slope
  | "kharif_share" -> small r.kharif_share
  | "one_share" -> Some r.one_share | "two_share" -> Some r.two_share | "three_share" -> Some r.three_share
  | "drought_category" -> small r.drought_category | "drought_weeks" -> small r.drought_weeks
  | "spell_mean" -> small r.spell_mean | "spell_max" -> small r.spell_max
  | "onset_range" -> small r.onset_range | "onset_first" -> small r.onset_first | "onset_last" -> small r.onset_last
  | _ -> None

(* Each of the names has a line, and its value is the result of that name. *)
let[@def] rec named (r : report) (names : string list) : line list =
  match names with [] -> [] | name :: later -> { name; value = result r name } :: named r later

let (next_name @ total) (r : report) (name : string) (later : string list) : {l : string list | l === name :: later && named r l === { name; value = result r name } :: named r later} =
  ghost_ (named_def r (name :: later)); name :: later

let (lines_named @ total) (number : int) (r : report) :
    {u : unit | lines number (Some r) === { name = "watershed"; value = Some (Bigint.of_int number) } :: named r
      ["rain_mean"; "runoff_mean"; "storage_mean"; "rain_trend"; "intensity_trend"; "ground_trend"; "ndvi_trend"; "intensity_mean"; "intensity_slope"; "kharif_share";
       "one_share"; "two_share"; "three_share"; "drought_category"; "drought_weeks"; "spell_mean"; "spell_max"; "onset_range"; "onset_first"; "onset_last"; "ndvi_mean"; "ndvi_slope"]
     && lines number None === [{ name = "watershed"; value = Some (Bigint.of_int number) }; { name = "refused"; value = None }]} =
  lines_def number (Some r); lines_def number None; small_def "watershed" number; named_def r [];
  result_def r "rain_mean"; small_def "rain_mean" r.rain_mean; result_def r "runoff_mean"; small_def "runoff_mean" r.runoff_mean;
  result_def r "storage_mean"; small_def "storage_mean" r.storage_mean; result_def r "rain_trend"; small_def "rain_trend" r.rain_trend;
  result_def r "intensity_trend"; small_def "intensity_trend" r.intensity_trend; result_def r "ground_trend"; small_def "ground_trend" r.ground_trend;
  result_def r "ndvi_trend"; small_def "ndvi_trend" r.ndvi_trend; result_def r "intensity_mean"; small_def "intensity_mean" r.intensity_mean;
  result_def r "intensity_slope"; small_def "intensity_slope" r.intensity_slope; result_def r "kharif_share"; small_def "kharif_share" r.kharif_share;
  result_def r "one_share"; result_def r "two_share"; result_def r "three_share"; result_def r "drought_category"; small_def "drought_category" r.drought_category;
  result_def r "drought_weeks"; small_def "drought_weeks" r.drought_weeks; result_def r "spell_mean"; small_def "spell_mean" r.spell_mean;
  result_def r "spell_max"; small_def "spell_max" r.spell_max; result_def r "onset_range"; small_def "onset_range" r.onset_range;
  result_def r "onset_first"; small_def "onset_first" r.onset_first; result_def r "onset_last"; small_def "onset_last" r.onset_last;
  result_def r "ndvi_mean"; small_def "ndvi_mean" r.ndvi_mean; result_def r "ndvi_slope"; small_def "ndvi_slope" r.ndvi_slope;
  let l = next_name r "ndvi_slope" [] in let l = next_name r "ndvi_mean" l in let l = next_name r "onset_last" l in let l = next_name r "onset_first" l in
  let l = next_name r "onset_range" l in let l = next_name r "spell_max" l in let l = next_name r "spell_mean" l in let l = next_name r "drought_weeks" l in
  let l = next_name r "drought_category" l in let l = next_name r "three_share" l in let l = next_name r "two_share" l in let l = next_name r "one_share" l in
  let l = next_name r "kharif_share" l in let l = next_name r "intensity_slope" l in let l = next_name r "intensity_mean" l in let l = next_name r "ndvi_trend" l in
  let l = next_name r "ground_trend" l in let l = next_name r "intensity_trend" l in let l = next_name r "rain_trend" l in let l = next_name r "storage_mean" l in
  let l = next_name r "runoff_mean" l in let l = next_name r "rain_mean" l in
  let _ = l in ()
