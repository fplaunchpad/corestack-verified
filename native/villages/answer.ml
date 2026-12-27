(* The whole program, from the numbers that are read to the numbers that are written. *)
open Values
open Tables
open Results
open Format
open Reading

(* It ends for all words, and does not raise. *)
let (answer_in @ total) (w : {w : short | well_formed w}) (p : {p : rooms | have_rooms w p}) : {a : answer | is_answer w a} =
  let tables = read w p in
  ghost_ (have_rooms_def w p; is_tables_def w tables;
    table_in w 0; table_in w 1; table_in w 2; table_in w 3; table_in w 4; table_in w 5; table_in w 6; table_in w 7; table_in w 8; table_in w 9; table_in w 10;
    numbers_are_def w (start w 0) tables.watersheds; numbers_are_def w (start w 1) tables.villages; numbers_are_def w (start w 6) tables.bodies;
    pairs_are_def w (start w 5) tables.work_villages; pairs_are_def w (start w 7) tables.body_watersheds; pairs_are_def w (start w 8) tables.body_villages;
    pairs_are_def w (start w 10) tables.near);
  let outcome = Whole.run_in tables
    { Whole.numbers = p.numbers; watersheds = p.watersheds; villages = p.villages; regions = p.regions; bodies = p.bodies } in
  let a = Answered { tables; outcome; lines = Writing.write tables outcome p.numbers p.lines } in
  ghost_ (is_answer_def w a); a

(* {1 The arrays}  How long each has to be, and nothing else. *)

type sizes = { watersheds : int; villages : int; rows : int; overlaps : int; works : int; pairs : int; bodies : int; points : int; numbers : int; regions : int }

let[@def] are_sizes (w : words) (s : sizes) =
  s.watersheds = item w (start w 0) && s.villages = item w (start w 1) && s.rows = item w (start w 2) && s.overlaps = item w (start w 3) && s.works = item w (start w 4)
  && s.bodies = item w (start w 6) && s.points = item w (start w 9)
  && item w (start w 5) <= s.pairs && item w (start w 7) <= s.pairs && item w (start w 8) <= s.pairs && item w (start w 10) <= s.pairs
  && Iarray.length w < s.numbers && wide s.watersheds s.numbers && wide s.villages s.numbers && s.watersheds <= s.regions && s.villages <= s.regions
  && 0 <= s.watersheds && 0 <= s.villages && 0 <= s.rows && 0 <= s.overlaps && 0 <= s.works && 0 <= s.pairs && 0 <= s.bodies && 0 <= s.points && 0 <= s.numbers && 0 <= s.regions

let[@inline] (most @ total) (a : int) (b : int) : {m : int | a <= m && b <= m && (m = a || m = b)} = if a < b then b else a

let (sizes_of @ total) (w : {w : short | well_formed w}) : {s : sizes | are_sizes w s} =
  ghost_ (table_in w 0; table_in w 1; table_in w 2; table_in w 3; table_in w 4; table_in w 5; table_in w 6; table_in w 7; table_in w 8; table_in w 9; table_in w 10);
  let size (table : {i : int | 0 <= i && i <= 10}) : {n : int | n = item w (start w table)} = get w (start_of w table) in
  let watersheds = size 0 in let villages = size 1 in
  let wide (k : {k : int | 0 <= k && k <= 1_000_000_000_000}) : {m : int | Reading.wide k m && 0 <= m && m <= 8_000_800} = if 10_000 < k then 0 else 800 * k + 800 in
  let s = { watersheds; villages; rows = size 2; overlaps = size 3; works = size 4; pairs = most (most (size 5) (size 7)) (most (size 8) (size 10)); bodies = size 6;
    points = size 9; numbers = most (Iarray.length w + 1) (most (wide watersheds) (wide villages)); regions = most watersheds villages } in
  ghost_ (are_sizes_def w s); s

(* {1 The program} *)

(* What is not proved to end. [Fill.blank] stops the program when there is no memory. *)
let rooms (w : words) (s : {s : sizes | are_sizes w s}) : {p : rooms | have_rooms w p} =
  ghost_ (are_sizes_def w s);
  let none = Fill.blank 0 0 in
  let folk = { people = 0; literate = 0; sc = 0; st = 0; literate_share = 0; sc_share = 0; st_share = 0 } in
  let p = {
    numbers = Fill.blank s.numbers 0;
    rows = Fill.blank s.rows { r_village = 0; r_people = 0; r_literate = 0; r_sc = 0; r_st = 0 };
    overlaps = Fill.blank s.overlaps { o_watershed = 0; o_village = 0; o_area = 0 };
    works = Fill.blank s.works { w_watershed = 0; w_year = 0; w_category = 0 };
    pairs = Fill.blank s.pairs { one = 0; two = 0 };
    points = Fill.blank s.points { spread = 0; capacity = 0; depth = 0 };
    watersheds = Fill.blank s.watersheds { main = 0; opened = 0; doubled = 0; folk; gaps = 0 };
    villages = Fill.blank s.villages { home = 0; living = folk; both_share = 0; rest = 0 };
    regions = Fill.blank s.regions { cells = none; total = 0; shares = none };
    bodies = Fill.blank s.bodies { in_watersheds = 0; in_villages = 0; point = 0 };
    lines = Fill.blank 36 none } in
  ghost_ (have_rooms_def w p); p

type first = Answer of answer | Go_on of sizes

(* Whether there is anything to calculate. *)
let[@def] is_first (w : words) (f : first) =
  match f with Answer a -> is_answer w a | Go_on s -> Iarray.length w <= 1_000_000_000_000 && well_formed w && are_sizes w s

let (look @ total) (w : words) : {f : first | is_first w f} =
  let f =
    if 1_000_000_000_000 < Iarray.length w then begin ghost_ (is_answer_def w Too_long); Answer Too_long end
    else begin
      ghost_ (well_formed_def w);
      if start_of w 11 <> Iarray.length w then begin ghost_ (is_answer_def w Malformed); Answer Malformed end else Go_on (sizes_of w)
    end in
  ghost_ (is_first_def w f); f

let run (w : words) : {a : answer | is_answer w a} =
  let f = look w in
  ghost_ (is_first_def w f);
  match f with Answer a -> a | Go_on s -> answer_in w (rooms w s)
