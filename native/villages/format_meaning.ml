(* The numbers of the input and output once more, from the side of the numbers. [Format] says for
   each field at which place it stands; here a table says for each place what stands there, and the
   places are sums of the lengths. *)
open Values
open Tables
open Results
open Format
open Reading

(* {1 Input} *)

(* The argument at each of the first 12 places. *)
let[@def] argument (a : args) (place : int) =
  match place with
  | 0 -> a.slack | 1 -> a.parts | 2 -> a.carry | 3 -> a.first_year | 4 -> a.last_year | 5 -> a.unknown
  | 6 -> a.shared | 7 -> a.have | 8 -> a.least | 9 -> a.unit | 10 -> a.noarea | _ -> a.keep

(* How many lines a table has. *)
let[@def] lines_in (t : tables) (table : int) =
  match table with
  | 0 -> Iarray.length t.watersheds | 1 -> Iarray.length t.villages | 2 -> Iarray.length t.rows | 3 -> Iarray.length t.overlaps
  | 4 -> Iarray.length t.works | 5 -> Iarray.length t.work_villages | 6 -> Iarray.length t.bodies | 7 -> Iarray.length t.body_watersheds
  | 8 -> Iarray.length t.body_villages | 9 -> Iarray.length t.points | _ -> Iarray.length t.near

(* How many numbers the lines of a table have. *)
let[@def] numbers_in (t : tables) (table : int) =
  match table with
  | 0 -> Iarray.length t.watersheds | 1 -> Iarray.length t.villages | 2 -> 5 * Iarray.length t.rows | 3 -> 3 * Iarray.length t.overlaps
  | 4 -> 3 * Iarray.length t.works | 5 -> 2 * Iarray.length t.work_villages | 6 -> Iarray.length t.bodies | 7 -> 2 * Iarray.length t.body_watersheds
  | 8 -> 2 * Iarray.length t.body_villages | 9 -> 3 * Iarray.length t.points | _ -> 2 * Iarray.length t.near

(* The place of the length of a table: after the 12 arguments, and the lengths and numbers of the
   tables before it. For 11, how many numbers there are in all. *)
let[@def] rec begins (t : tables) (table : int) =
  if 0 < table then begins t (table - 1) + 1 + numbers_in t (table - 1) else 12
[@@decreases let i : int = table in if 0 < i then i else 0]

(* The number in a line and column of a table, both counted from 0. *)
let[@def] in_pair (l : pair iarray) (line : int) (column : int) (v : int) =
  match Vox_iarray.at l line with Some p -> v = (if column = 0 then p.one else p.two) | None -> false
let[@def] in_numbers (l : int iarray) (line : int) (v : int) = match Vox_iarray.at l line with Some x -> v = x | None -> false

let[@def] stands_in (t : tables) (table : int) (line : int) (column : int) (v : int) =
  match table with
  | 0 -> in_numbers t.watersheds line v
  | 1 -> in_numbers t.villages line v
  | 2 -> (match Vox_iarray.at t.rows line with
    | Some r -> v = (match column with 0 -> r.r_village | 1 -> r.r_people | 2 -> r.r_literate | 3 -> r.r_sc | _ -> r.r_st) | None -> false)
  | 3 -> (match Vox_iarray.at t.overlaps line with Some o -> v = (match column with 0 -> o.o_watershed | 1 -> o.o_village | _ -> o.o_area) | None -> false)
  | 4 -> (match Vox_iarray.at t.works line with Some w -> v = (match column with 0 -> w.w_watershed | 1 -> w.w_year | _ -> w.w_category) | None -> false)
  | 5 -> in_pair t.work_villages line column v
  | 6 -> in_numbers t.bodies line v
  | 7 -> in_pair t.body_watersheds line column v
  | 8 -> in_pair t.body_villages line column v
  | 9 -> (match Vox_iarray.at t.points line with Some p -> v = (match column with 0 -> p.spread | 1 -> p.capacity | _ -> p.depth) | None -> false)
  | _ -> in_pair t.near line column v

(* How many numbers a line has, and the place of a line after the length. *)
let[@def] columns (table : int) =
  match table with 0 -> 1 | 1 -> 1 | 2 -> 5 | 3 -> 3 | 4 -> 3 | 5 -> 2 | 6 -> 1 | 7 -> 2 | 8 -> 2 | 9 -> 3 | _ -> 2
let[@def] offset (table : int) (line : int) =
  match table with 0 -> line | 1 -> line | 2 -> 5 * line | 3 -> 3 * line | 4 -> 3 * line | 5 -> 2 * line | 6 -> line | 7 -> 2 * line | 8 -> 2 * line | 9 -> 3 * line | _ -> 2 * line

let (lengths @ total) (w : {w : short | well_formed w}) (t : {t : tables | is_tables w t}) :
    {u : unit | Iarray.length t.watersheds = item w (start w 0) && Iarray.length t.villages = item w (start w 1) && Iarray.length t.rows = item w (start w 2)
      && Iarray.length t.overlaps = item w (start w 3) && Iarray.length t.works = item w (start w 4) && Iarray.length t.work_villages = item w (start w 5)
      && Iarray.length t.bodies = item w (start w 6) && Iarray.length t.body_watersheds = item w (start w 7)
      && Iarray.length t.body_villages = item w (start w 8) && Iarray.length t.points = item w (start w 9) && Iarray.length t.near = item w (start w 10)} =
  is_tables_def w t; numbers_are_def w (start w 0) t.watersheds; numbers_are_def w (start w 1) t.villages; numbers_are_def w (start w 6) t.bodies;
  pairs_are_def w (start w 5) t.work_villages; pairs_are_def w (start w 7) t.body_watersheds; pairs_are_def w (start w 8) t.body_villages;
  pairs_are_def w (start w 10) t.near

let (next @ total) (w : {w : short | well_formed w}) (t : {t : tables | is_tables w t}) (table : {i : int | 0 <= i && i <= 10}) :
    {u : unit | start w (table + 1) = start w table + 1 + numbers_in t table && 0 <= numbers_in t table && 12 <= start w table && start w (table + 1) <= Iarray.length w} =
  table_in w table; width_def table; times_def (width table) (item w (start w table)); lengths w t; numbers_in_def t table

(* The tables stand where the sums say, and the last word is that of the last table. *)
let rec (placed @ total) (w : {w : short | well_formed w}) (t : {t : tables | is_tables w t}) (table : {i : int | 0 <= i && i <= 11}) :
    {u : unit | start w table = begins t table} =
  begins_def t table; start_def w 0; if table = 0 then () else begin placed w t (table - 1); next w t (table - 1) end
[@@decreases let i : int = table in i]

let (places @ total) (w : {w : short | well_formed w}) (t : {t : tables | is_tables w t}) (table : {i : int | 0 <= i && i <= 11}) :
    {u : unit | start w table = begins t table && Iarray.length w = begins t 11} = placed w t table; placed w t 11; well_formed_def w

(* Each word is an argument, the length of a table, or a number of one of its lines. *)
let (argument_at @ total) (w : words) (t : {t : tables | is_tables w t}) (place : {p : int | 0 <= p && p <= 11}) : {u : unit | item w place = argument t.a place} =
  is_tables_def w t; args_are_def w t.a; argument_def t.a place

let (length_at @ total) (w : {w : short | well_formed w}) (t : {t : tables | is_tables w t}) (table : {i : int | 0 <= i && i <= 10}) :
    {u : unit | item w (begins t table) = lines_in t table} =
  places w t table; lengths w t; lines_in_def t table

let (numbers_at @ total) (w : words) (k : int) (a : {a : int iarray | numbers_are w k a}) (line : {j : int | 0 <= j && j < Iarray.length a}) :
    {u : unit | in_numbers a line (item w (k + 1 + line))} =
  let v = Iarray.Refined.get a line in
  numbers_are_def w k a; Fill.every_at ((number_is w) k) a line 0 (Iarray.length a); number_is_def w k line v; Vox_iarray.at_get a line; in_numbers_def a line (item w (k + 1 + line))

let (pairs_at @ total) (w : words) (k : int) (a : {a : pair iarray | pairs_are w k a}) (line : {j : int | 0 <= j && j < Iarray.length a}) (column : {c : int | c = 0 || c = 1}) :
    {u : unit | in_pair a line column (item w (k + 1 + 2 * line + column))} =
  let v = Iarray.Refined.get a line in
  pairs_are_def w k a; Fill.every_at ((pair_is w) k) a line 0 (Iarray.length a); pair_is_def w k line v; Vox_iarray.at_get a line;
  in_pair_def a line column (item w (k + 1 + 2 * line + column))

let (number_at @ total) (w : {w : short | well_formed w}) (t : {t : tables | is_tables w t}) (table : {i : int | 0 <= i && i <= 10})
    (line : {j : int | 0 <= j && j < lines_in t table}) (column : {c : int | 0 <= c && c < columns table}) :
    {u : unit | stands_in t table line column (item w (begins t table + 1 + offset table line + column))} =
  let k = start_of w table in let v = get w (k + 1 + (match table with 0 | 1 | 6 -> line | 2 -> 5 * line | 3 | 4 | 9 -> 3 * line | _ -> 2 * line) + column) in
  places w t table; is_tables_def w t; lines_in_def t table; columns_def table; offset_def table line; stands_in_def t table line column v;
  match table with
  | 0 -> numbers_at w k t.watersheds line
  | 1 -> numbers_at w k t.villages line
  | 2 -> Fill.every_at ((row_is w) k) t.rows line 0 (Iarray.length t.rows); Vox_iarray.at_get t.rows line; row_is_def w k line (Iarray.Refined.get t.rows line)
  | 3 -> Fill.every_at ((overlap_is w) k) t.overlaps line 0 (Iarray.length t.overlaps); Vox_iarray.at_get t.overlaps line; overlap_is_def w k line (Iarray.Refined.get t.overlaps line)
  | 4 -> Fill.every_at ((work_is w) k) t.works line 0 (Iarray.length t.works); Vox_iarray.at_get t.works line; work_is_def w k line (Iarray.Refined.get t.works line)
  | 5 -> pairs_at w k t.work_villages line column
  | 6 -> numbers_at w k t.bodies line
  | 7 -> pairs_at w k t.body_watersheds line column
  | 8 -> pairs_at w k t.body_villages line column
  | 9 -> Fill.every_at ((point_is w) k) t.points line 0 (Iarray.length t.points); Vox_iarray.at_get t.points line; point_is_def w k line (Iarray.Refined.get t.points line)
  | _ -> pairs_at w k t.near line column

(* The lengths of the tables, none of them above 10^12. *)
let (small @ total) (t : tables) (table : {i : int | 0 <= i && i <= 10 && lines_in t i <= 1_000_000_000_000}) :
    {u : unit | 0 <= lines_in t table && lines_in t table <= numbers_in t table && numbers_in t table <= 5_000_000_000_000
      && numbers_in t table = (match table with 0 | 1 | 6 -> lines_in t table | 2 -> 5 * lines_in t table | 3 | 4 | 9 -> 3 * lines_in t table | _ -> 2 * lines_in t table)} =
  lines_in_def t table; numbers_in_def t table

let rec (grow @ total) (t : tables) (length : ((table : {i : int | 0 <= i && i <= 10}) -> {u : unit | lines_in t table <= 1_000_000_000_000}) @ total)
    (i : {i : int | 0 <= i && i <= 11}) : {u : unit | 12 <= begins t i && begins t i <= 12 + 5_000_000_000_001 * i} =
  begins_def t i; if i = 0 then () else begin grow t (fun i -> length i) (i - 1); length (i - 1); small t (i - 1) end
[@@decreases let i : int = i in i]

let rec (up_to @ total) (t : tables) (length : ((table : {i : int | 0 <= i && i <= 10}) -> {u : unit | lines_in t table <= 1_000_000_000_000}) @ total)
    (i : {i : int | 0 <= i && i <= 11}) : {u : unit | begins t i <= begins t 11} =
  if i = 11 then () else begin begins_def t (i + 1); length i; small t i; grow t (fun i -> length i) i; up_to t (fun i -> length i) (i + 1) end
[@@decreases let i : int = i in 11 - i]

(* Words that have the lengths of some tables at the places of these sums, and no word after the
   last table, are well-formed. *)
let rec (starts @ total) (w : words) (t : {t : tables | Iarray.length w = begins t 11 && Iarray.length w <= 1_000_000_000_000})
    (length : ((table : {i : int | 0 <= i && i <= 10}) -> {u : unit | item w (begins t table) = lines_in t table && lines_in t table <= 1_000_000_000_000}) @ total)
    (i : {i : int | 0 <= i && i <= 11}) : {u : unit | start w i = begins t i} =
  start_def w i; begins_def t i;
  if i = 0 then () else begin
    let k = i - 1 in
    starts w t (fun i -> length i) k; length k; small t k; grow t (fun i -> length i) k; up_to t (fun i -> length i) i; width_def k;
    table_end_def w (width k) (start w k); times_def (width k) (item w (start w k))
  end
[@@decreases let i : int = i in i]

let (not_malformed @ total) (w : words) (t : {t : tables | Iarray.length w = begins t 11 && Iarray.length w <= 1_000_000_000_000})
    (length : ((table : {i : int | 0 <= i && i <= 10}) -> {u : unit | item w (begins t table) = lines_in t table && lines_in t table <= 1_000_000_000_000}) @ total)
    (a : {a : answer | is_answer w a}) : {u : unit | well_formed w && (match a with Answered _ -> true | Too_long | Malformed -> false)} =
  is_answer_def w a; well_formed_def w; starts w t (fun i -> length i) 11

(* {1 Output} *)

(* The number at place [i] of a line, both from 0. *)
let[@def] shows (lines : int iarray iarray) (line : int) (i : int) (v : int) =
  match Vox_iarray.at lines line with Some l -> (match Vox_iarray.at l i with Some x -> x = v | None -> false) | None -> false

let[@def] line_length (lines : int iarray iarray) (line : int) = match Vox_iarray.at lines line with Some l -> Iarray.length l | None -> -1

(* A refusal is one line with one number. *)
let (refusal @ total) (s : int) (lines : {l : int iarray iarray | is_output (Refused s) l}) :
    {u : unit | Iarray.length lines = 1 && line_length lines 0 = 1 && shows lines 0 0 s} =
  is_output_def (Refused s) lines; let l = Iarray.Refined.get lines 0 in
  Fill.every_at (is_line (Refused s)) lines 0 0 1; is_line_def (Refused s) 0 l; Vox_iarray.at_get lines 0;
  line_length_def lines 0; shows_def lines 0 0 s; Keyed.reads l 0

let (line_at @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (line : {i : int | 1 <= i && i <= 35}) :
    {u : unit | Iarray.length lines = 36 && (match Vox_iarray.at lines line with Some l -> is_result_line r line l && line_length lines line = Iarray.length l | None -> false)} =
  is_output_def (Accepted r) lines; let l = Iarray.Refined.get lines line in
  Fill.every_at (is_line (Accepted r)) lines line 0 36; is_line_def (Accepted r) line l; Vox_iarray.at_get lines line; line_length_def lines line

let (accepted_first @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) :
    {u : unit | Iarray.length lines = 36 && line_length lines 0 = 1 && shows lines 0 0 0} =
  is_output_def (Accepted r) lines; let l = Iarray.Refined.get lines 0 in
  Fill.every_at (is_line (Accepted r)) lines 0 0 36; is_line_def (Accepted r) 0 l; Vox_iarray.at_get lines 0;
  line_length_def lines 0; shows_def lines 0 0 0; Keyed.reads l 0

(* {2 One number for each thing} *)

let (watershed_at @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds})
    (line : {l : int | 1 <= l && l <= 11}) (v : {v : int | v = of_watershed line (Iarray.Refined.get r.watersheds i)}) :
    {u : unit | shows lines line i v} =
  line_at r lines line; let l = Iarray.Refined.get lines line in Vox_iarray.at_get lines line; is_result_line_def r line l;
  let x = Iarray.Refined.get l i in
  Fill.every_at ((watershed_cell r.watersheds) line) l i 0 (Iarray.length l); watershed_cell_def r.watersheds line i x; Vox_iarray.at_get r.watersheds i; Vox_iarray.at_get l i;
  shows_def lines line i v

let (watershed_shown @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (i : {i : int | 0 <= i && i < Iarray.length r.watersheds}) :
    {u : unit | (let w = Iarray.Refined.get r.watersheds i in
      shows lines 1 i w.main && shows lines 2 i w.opened && shows lines 3 i w.doubled
      && shows lines 4 i w.folk.people && shows lines 5 i w.folk.literate && shows lines 6 i w.folk.sc && shows lines 7 i w.folk.st
      && shows lines 8 i w.folk.literate_share && shows lines 9 i w.folk.sc_share && shows lines 10 i w.folk.st_share && shows lines 11 i w.gaps)} =
  let w = Iarray.Refined.get r.watersheds i in let f = w.folk in
  of_watershed_def 1 w; of_watershed_def 2 w; of_watershed_def 3 w; of_watershed_def 4 w; of_watershed_def 5 w; of_watershed_def 6 w; of_watershed_def 7 w;
  of_watershed_def 8 w; of_watershed_def 9 w; of_watershed_def 10 w; of_watershed_def 11 w;
  watershed_at r lines i 1 w.main; watershed_at r lines i 2 w.opened; watershed_at r lines i 3 w.doubled; watershed_at r lines i 4 f.people;
  watershed_at r lines i 5 f.literate; watershed_at r lines i 6 f.sc; watershed_at r lines i 7 f.st; watershed_at r lines i 8 f.literate_share;
  watershed_at r lines i 9 f.sc_share; watershed_at r lines i 10 f.st_share; watershed_at r lines i 11 w.gaps

let (village_at @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (i : {i : int | 0 <= i && i < Iarray.length r.villages})
    (line : {l : int | 17 <= l && l <= 26}) (v : {v : int | v = of_village line (Iarray.Refined.get r.villages i)}) :
    {u : unit | shows lines line i v} =
  line_at r lines line; let l = Iarray.Refined.get lines line in Vox_iarray.at_get lines line; is_result_line_def r line l;
  let x = Iarray.Refined.get l i in
  Fill.every_at ((village_cell r.villages) line) l i 0 (Iarray.length l); village_cell_def r.villages line i x; Vox_iarray.at_get r.villages i; Vox_iarray.at_get l i;
  shows_def lines line i v

let (village_shown @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (i : {i : int | 0 <= i && i < Iarray.length r.villages}) :
    {u : unit | (let v = Iarray.Refined.get r.villages i in
      shows lines 17 i v.home && shows lines 18 i v.living.people && shows lines 19 i v.living.literate && shows lines 20 i v.living.sc && shows lines 21 i v.living.st
      && shows lines 22 i v.living.literate_share && shows lines 23 i v.living.sc_share && shows lines 24 i v.living.st_share
      && shows lines 25 i v.both_share && shows lines 26 i v.rest)} =
  let v = Iarray.Refined.get r.villages i in let f = v.living in
  of_village_def 17 v; of_village_def 18 v; of_village_def 19 v; of_village_def 20 v; of_village_def 21 v; of_village_def 22 v; of_village_def 23 v;
  of_village_def 24 v; of_village_def 25 v; of_village_def 26 v;
  village_at r lines i 17 v.home; village_at r lines i 18 f.people; village_at r lines i 19 f.literate; village_at r lines i 20 f.sc; village_at r lines i 21 f.st;
  village_at r lines i 22 f.literate_share; village_at r lines i 23 f.sc_share; village_at r lines i 24 f.st_share; village_at r lines i 25 v.both_share; village_at r lines i 26 v.rest

let (body_at @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (i : {i : int | 0 <= i && i < Iarray.length r.bodies})
    (line : {l : int | 32 <= l && l <= 34}) (v : {v : int | v = of_body line (Iarray.Refined.get r.bodies i)}) :
    {u : unit | shows lines line i v} =
  line_at r lines line; let l = Iarray.Refined.get lines line in Vox_iarray.at_get lines line; is_result_line_def r line l;
  let x = Iarray.Refined.get l i in
  Fill.every_at ((body_cell r.bodies) line) l i 0 (Iarray.length l); body_cell_def r.bodies line i x; Vox_iarray.at_get r.bodies i; Vox_iarray.at_get l i;
  shows_def lines line i v

let (body_shown @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (i : {i : int | 0 <= i && i < Iarray.length r.bodies}) :
    {u : unit | (let b = Iarray.Refined.get r.bodies i in shows lines 32 i b.in_watersheds && shows lines 33 i b.in_villages && shows lines 34 i b.point)} =
  let b = Iarray.Refined.get r.bodies i in
  of_body_def 32 b; of_body_def 33 b; of_body_def 34 b; body_at r lines i 32 b.in_watersheds; body_at r lines i 33 b.in_villages; body_at r lines i 34 b.point

(* The lines that are a list of the results as it is: low, the shares of the overlaps, the points. *)
let (list_shown @ total) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l}) (line : {l : int | l = 15 || l = 16 || l = 35})
    (a : {a : int iarray | a === (if line = 15 then r.low else if line = 16 then r.overlap_shares else r.points)}) (i : {i : int | 0 <= i && i < Iarray.length a}) :
    {u : unit | shows lines line i (Iarray.Refined.get a i)} =
  line_at r lines line; let l = Iarray.Refined.get lines line in Vox_iarray.at_get lines line; is_result_line_def r line l;
  let x = Iarray.Refined.get l i in
  Fill.every_at (same_cell a) l i 0 (Iarray.length l); same_cell_def a i x; item_def a i; Vox_iarray.at_get l i; shows_def lines line i (Iarray.Refined.get a i)

let (one_of_five @ total) (n : numbers) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l})
    (line : {l : int | (l = 30 && n === r.watershed_numbers) || (l = 31 && n === r.village_numbers)}) (i : {i : int | 0 <= i && i <= 4})
    (v : {v : int | v = (match i with 0 -> n.undated | 1 -> n.other_years | 2 -> n.left_out | 3 -> n.outside | _ -> n.counted)}) : {u : unit | shows lines line i v} =
  line_at r lines line; let l = Iarray.Refined.get lines line in Vox_iarray.at_get lines line; is_result_line_def r line l;
  let x = Iarray.Refined.get l i in
  Fill.every_at (numbers_cell n) l i 0 5; numbers_cell_def n i x; Vox_iarray.at_get l i; shows_def lines line i v

let (five_shown @ total) (n : numbers) (r : results) (lines : {l : int iarray iarray | is_output (Accepted r) l})
    (line : {l : int | (l = 30 && n === r.watershed_numbers) || (l = 31 && n === r.village_numbers)}) :
    {u : unit | shows lines line 0 n.undated && shows lines line 1 n.other_years && shows lines line 2 n.left_out && shows lines line 3 n.outside && shows lines line 4 n.counted} =
  one_of_five n r lines line 0 n.undated; one_of_five n r lines line 1 n.other_years; one_of_five n r lines line 2 n.left_out;
  one_of_five n r lines line 3 n.outside; one_of_five n r lines line 4 n.counted

(* {2 Regions one after another} *)

(* [n] times [m]. *)
let[@def] rec steps (m : int) (n : int) = if 0 < n then steps m (n - 1) + m else 0
[@@decreases let i : int = n in if 0 < i then i else 0]

let rec (region_from @ total) (a : region iarray) (shares : bool) (m : {m : int | 0 <= m && m <= 800}) (l : {l : int iarray | one_by_one a shares l 0 0})
    (each : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) = m | None -> false}) @ total)
    (i : {i : int | 0 <= i && i <= Iarray.length a}) :
    {u : unit | one_by_one a shares l i (steps m i) && 0 <= steps m i && steps m i <= Iarray.length l} =
  steps_def m i;
  if i = 0 then () else begin region_from a shares m l (fun i -> each i) (i - 1); each (i - 1); one_by_one_def a shares l (i - 1) (steps m (i - 1)) end
[@@decreases let i : int = i in i]

(* The number [c] of region [i] stands [i] times [m] places after the first of the line. *)
let (region_at @ total) (a : region iarray) (shares : bool) (m : {m : int | 0 <= m && m <= 800}) (l : {l : int iarray | one_by_one a shares l 0 0})
    (each : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) = m | None -> false}) @ total)
    (i : {i : int | 0 <= i && i < Iarray.length a}) (c : {c : int | 0 <= c && c < m}) :
    {u : unit | match Vox_iarray.at a i with
      | Some x -> (match Vox_iarray.at l (steps m i + c), Vox_iarray.at (part shares x) c with Some v, Some want -> v = want | _ -> false)
      | None -> false} =
  region_from a shares m l (fun i -> each i) i; each i; one_by_one_def a shares l i (steps m i); Vox_iarray.at_get a i;
  let k = steps m i in let x = Writing.part_of shares (Iarray.Refined.get a i) in let v = Iarray.Refined.get x c in
  Fill.every_at ((stands l) k) x c 0 (Iarray.length x); stands_def l k c v; Vox_iarray.at_get x c; Keyed.reads l (k + c)

type accepted = People_laws.accepted

let (years_few @ total) (t : accepted) : {u : unit | 1 <= years t && years t <= 100} =
  People_laws.opened t; years_def t; args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year

let[@def] regions (r : results) (line : int) = if line <= 14 then r.watershed_works else r.village_works

(* The works, total and shares of a region, in the lines 12 to 14 for watersheds and 27 to 29 for
   villages: 8 numbers for each year, one, and 8. *)
let (region_shown @ total) (t : accepted) (r : {r : results | is_results t r}) (lines : {l : int iarray iarray | is_output (Accepted r) l})
    (first : {l : int | l = 12 || l = 27}) (i : {i : int | 0 <= i && i < Iarray.length (regions r first)}) :
    (j : {j : int | 0 <= j && j < 8 * years t}) -> (c : {c : int | 0 <= c && c <= 7}) ->
    {u : unit | match Vox_iarray.at (regions r first) i with
      | Some x -> shows lines (first + 1) i x.total
        && (match Vox_iarray.at x.cells j with Some v -> shows lines first (steps (8 * years t) i + j) v | None -> false)
        && (match Vox_iarray.at x.shares c with Some v -> shows lines (first + 2) (steps 8 i + c) v | None -> false)
      | None -> false} = fun j c ->
  years_few t; regions_def r first; is_results_def t r; let a = if first = 12 then r.watershed_works else r.village_works in
  let s = if first = 12 then Figures.Watersheds else Figures.Villages in let n = Iarray.length a in
  let x = Iarray.Refined.get a i in Vox_iarray.at_get a i;
  let (each @ total) (shares : bool) (i : {i : int | 0 <= i && i < n}) :
      {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) = (if shares then 8 else 8 * years t) | None -> false} =
    let x = Iarray.Refined.get a i in Vox_iarray.at_get a i; Fill.every_at ((is_region t) s) a i 0 n; is_region_def t s i x; part_def shares x in
  each false i; each true i; part_def false x; part_def true x;
  line_at r lines first; let l = Iarray.Refined.get lines first in Vox_iarray.at_get lines first; is_result_line_def r first l;
  region_at a false (8 * years t) l (fun i -> each false i) i j; Vox_iarray.at_get x.cells j;
  shows_def lines first (steps (8 * years t) i + j) (Iarray.Refined.get x.cells j);
  let k = first + 2 in
  line_at r lines k; let l = Iarray.Refined.get lines k in Vox_iarray.at_get lines k; is_result_line_def r k l;
  region_at a true 8 l (fun i -> each true i) i c; Vox_iarray.at_get x.shares c; shows_def lines k (steps 8 i + c) (Iarray.Refined.get x.shares c);
  let k = first + 1 in
  line_at r lines k; let l = Iarray.Refined.get lines k in Vox_iarray.at_get lines k; is_result_line_def r k l;
  let v = Iarray.Refined.get l i in Fill.every_at (total_cell a) l i 0 (Iarray.length l); total_cell_def a i v; Vox_iarray.at_get l i; shows_def lines k i x.total

(* {1 Lengths} *)

(* Each table of results has a line for each line of its input. *)
let (results_lengths @ total) (t : tables) (r : {r : results | is_results t r}) :
    {u : unit | Iarray.length r.watersheds = Iarray.length t.watersheds && Iarray.length r.watershed_works = Iarray.length t.watersheds
      && Iarray.length r.low = Iarray.length t.watersheds && Iarray.length r.overlap_shares = Iarray.length t.overlaps
      && Iarray.length r.villages = Iarray.length t.villages && Iarray.length r.village_works = Iarray.length t.villages
      && Iarray.length r.bodies = Iarray.length t.bodies && Iarray.length r.points = Iarray.length t.points} = is_results_def t r

(* How many numbers each line of the output has. *)
let[@def] length_wanted (t : tables) (line : int) =
  let w : int = Iarray.length t.watersheds in let v : int = Iarray.length t.villages in
  match line with
  | 0 -> 1 | 12 -> steps (8 * years t) w | 14 -> steps 8 w | 16 -> Iarray.length t.overlaps
  | 27 -> steps (8 * years t) v | 29 -> steps 8 v | 30 | 31 -> 5 | 32 | 33 | 34 -> Iarray.length t.bodies | 35 -> Iarray.length t.points
  | _ -> if line <= 15 then w else v

let (output_lengths @ total) (t : accepted) (r : {r : results | is_results t r}) (lines : {l : int iarray iarray | is_output (Accepted r) l})
    (line : {l : int | 0 <= l && l <= 35}) : {u : unit | Iarray.length lines = 36 && line_length lines line = length_wanted t line} =
  years_few t; accepted_first r lines; results_lengths t r; length_wanted_def t line;
  if line = 0 then ()
  else begin
    line_at r lines line; let l = Iarray.Refined.get lines line in Vox_iarray.at_get lines line; is_result_line_def r line l;
    if line = 12 || line = 14 || line = 27 || line = 29 then begin
      let shares = line = 14 || line = 29 in let s = if line <= 14 then Figures.Watersheds else Figures.Villages in
      let a = if line <= 14 then r.watershed_works else r.village_works in let n = Iarray.length a in
      is_results_def t r;
      let (each @ total) (i : {i : int | 0 <= i && i < n}) :
          {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) = (if shares then 8 else 8 * years t) | None -> false} =
        let x = Iarray.Refined.get a i in Vox_iarray.at_get a i; Fill.every_at ((is_region t) s) a i 0 n; is_region_def t s i x; part_def shares x in
      let m = if shares then 8 else 8 * (t.a.last_year - t.a.first_year + 1) in
      years_def t;
      region_from a shares m l (fun i -> each i) n; one_by_one_def a shares l n (steps m n)
    end else ()
  end
