(* The code that reads the tables from the words. *)
open Values
open Tables
open Format

(* {1 Places} *)

type short = {w : words | Iarray.length w <= 1_000_000_000_000}

let (table_end_in @ total) (w : short) (width : int) (k : int) :
    {u : unit | table_end w width k = -1 || (0 <= k && k < Iarray.length w && 0 <= item w k && item w k < Iarray.length w - k
      && 0 <= times width (item w k) && item w k <= times width (item w k)
      && k < table_end w width k && table_end w width k <= Iarray.length w && table_end w width k = k + 1 + times width (item w k))} =
  table_end_def w width k; times_def width (item w k)

let rec (start_from_12 @ total) (w : short) (table : {i : int | 0 <= i && i <= 11}) : {u : unit | start w table = -1 || 12 <= start w table} =
  start_def w table; if table = 0 then () else begin start_from_12 w (table - 1); table_end_in w (width (table - 1)) (start w (table - 1)) end
[@@decreases let i : int = table in i]

(* Table [table] of well-formed words lies in them. *)
let rec (table_in @ total) (w : {w : short | well_formed w}) (table : {i : int | 0 <= i && i <= 10}) :
    {u : unit | (let k = start w table in let e = start w (table + 1) in
      12 <= k && k < Iarray.length w && 0 <= item w k && item w k < Iarray.length w - k
      && e = k + 1 + times (width table) (item w k) && e <= Iarray.length w)} =
  well_formed_def w; start_def w (table + 1); table_end_in w (width table) (start w table); start_from_12 w table;
  if table = 10 then () else table_in w (table + 1)
[@@decreases let i : int = table in 10 - i]

(* {1 Arrays to write in}  Nothing of what they hold is left. *)

type rooms = {
  numbers : int iarray; rows : village_row iarray; overlaps : overlap iarray; works : work iarray; pairs : pair iarray; points : census_point iarray;
  watersheds : Results.watershed iarray; villages : Results.village iarray; regions : Results.region iarray; bodies : Results.body iarray;
  lines : int iarray iarray }

(* Long enough for the words and, for up to 10,000 regions, for 100 years of each. *)
let[@def transparent] wide (regions : int) (n : int) = 10_000 < regions || 800 * regions + 800 <= n

let[@def] have_rooms (w : words) (p : rooms) =
  Iarray.length w < Iarray.length p.numbers && wide (item w (start w 0)) (Iarray.length p.numbers) && wide (item w (start w 1)) (Iarray.length p.numbers)
  && Iarray.length p.rows = item w (start w 2) && Iarray.length p.overlaps = item w (start w 3) && Iarray.length p.works = item w (start w 4)
  && item w (start w 5) <= Iarray.length p.pairs && item w (start w 7) <= Iarray.length p.pairs && item w (start w 8) <= Iarray.length p.pairs
  && item w (start w 10) <= Iarray.length p.pairs && Iarray.length p.points = item w (start w 9)
  && Iarray.length p.watersheds = item w (start w 0) && Iarray.length p.villages = item w (start w 1)
  && item w (start w 0) <= Iarray.length p.regions && item w (start w 1) <= Iarray.length p.regions
  && Iarray.length p.bodies = item w (start w 6) && Iarray.length p.lines = 36

(* {1 Reading} *)

let rec (start_of @ total) (w : words) (table : {i : int | 0 <= i && i <= 11}) : {k : int | k = start w table} =
  ghost_ (start_def w table);
  if table = 0 then 12
  else begin
    let k = start_of w (table - 1) in
    let c = match table - 1 with 0 | 1 | 6 -> 1 | 2 -> 5 | 3 | 4 | 9 -> 3 | _ -> 2 in
    ghost_ (width_def (table - 1); table_end_def w c k);
    if 0 <= k && k < Iarray.length w then begin
      let n = get w k in
      if 0 <= n && n < Iarray.length w - k then begin
        ghost_ (times_def c n);
        let m = match c with 1 -> n | 2 -> 2 * n | 3 -> 3 * n | _ -> 5 * n in
        if m < Iarray.length w - k then k + 1 + m else -1
      end else -1
    end else -1
  end
[@@decreases let i : int = table in i]

let (read_numbers @ total) (w : {w : short | well_formed w}) (room : {p : int iarray | Iarray.length w < Iarray.length p}) (table : {i : int | 0 <= i && i <= 10}) :
    {a : int iarray | numbers_are w (start w table) a} =
  ghost_ (table_in w table);
  let k = start_of w table in let n = get w k in
  let a = Fill.tabulate ((number_is w) k) n (fun i -> let v = get w (k + 1 + i) in ghost_ (number_is_def w k i v); v) (Keyed.space room n) in
  ghost_ (numbers_are_def w k a); a

let (read_pairs @ total) (w : {w : short | well_formed w}) (table : {i : int | 0 <= i && i <= 10}) (room : {p : pair iarray | item w (start w table) <= Iarray.length p}) :
    {a : pair iarray | pairs_are w (start w table) a} =
  ghost_ (table_in w table);
  let k = start_of w table in let n = get w k in
  let a = Fill.tabulate ((pair_is w) k) n (fun i ->
    let j = k + 1 + 2 * i in let v = { one = get w j; two = get w (j + 1) } in ghost_ (pair_is_def w k i v); v) (Vox_iarray.sub room 0 n) in
  ghost_ (pairs_are_def w k a); a

let (read @ total) (w : {w : short | well_formed w}) (p : {p : rooms | have_rooms w p}) : {t : tables | is_tables w t} =
  ghost_ (have_rooms_def w p; table_in w 2; table_in w 3; table_in w 4; table_in w 9);
  let a = { slack = get w 0; parts = get w 1; carry = get w 2; first_year = get w 3; last_year = get w 4; unknown = get w 5; shared = get w 6;
    have = get w 7; least = get w 8; unit = get w 9; noarea = get w 10; keep = get w 11 } in
  let k = start_of w 2 in
  let rows = Fill.tabulate ((row_is w) k) (get w k) (fun i ->
    let j = k + 1 + 5 * i in
    let v = { r_village = get w j; r_people = get w (j + 1); r_literate = get w (j + 2); r_sc = get w (j + 3); r_st = get w (j + 4) } in
    ghost_ (row_is_def w k i v); v) p.rows in
  let k = start_of w 3 in
  let overlaps = Fill.tabulate ((overlap_is w) k) (get w k) (fun i ->
    let j = k + 1 + 3 * i in let v = { o_watershed = get w j; o_village = get w (j + 1); o_area = get w (j + 2) } in ghost_ (overlap_is_def w k i v); v) p.overlaps in
  let k = start_of w 4 in
  let works = Fill.tabulate ((work_is w) k) (get w k) (fun i ->
    let j = k + 1 + 3 * i in let v = { w_watershed = get w j; w_year = get w (j + 1); w_category = get w (j + 2) } in ghost_ (work_is_def w k i v); v) p.works in
  let k = start_of w 9 in
  let points = Fill.tabulate ((point_is w) k) (get w k) (fun i ->
    let j = k + 1 + 3 * i in let v = { spread = get w j; capacity = get w (j + 1); depth = get w (j + 2) } in ghost_ (point_is_def w k i v); v) p.points in
  let t = {
    a; watersheds = read_numbers w p.numbers 0; villages = read_numbers w p.numbers 1; rows; overlaps; works; work_villages = read_pairs w 5 p.pairs;
    bodies = read_numbers w p.numbers 6; body_watersheds = read_pairs w 7 p.pairs; body_villages = read_pairs w 8 p.pairs; points; near = read_pairs w 10 p.pairs } in
  ghost_ (is_tables_def w t; args_are_def w a);
  t
