(* A joined table that is not refused has at most 10,000,000 lines, and so has what there is after each of its tables. The lines that are given out are counted,
   whether they met a line or not. *)
open Bigint
open Join_spec
open Plain
open Plain_join

let (lines_long @ total) (t : table) : {u : unit | is_long t || amount t.lines <= 1_000_000Z} = is_long_def t
let rec (first_absent @ total) (stays : bool) (k : t) (tables : table option list) (l : {l : row list | 1Z <= k && not (is_there k tables)}) :
    {u : unit | after_all stays l (first_ones k tables) === after_all stays l (first_ones (k - 1Z) tables)} =
  first_ones_def k tables; first_ones_def (k - 1Z) tables; is_there_def k tables; after_all_def stays l [];
  match tables with
  | [] -> ()
  | x :: rest ->
    after_all_def stays l (first_ones k tables); after_all_def stays l (first_ones (k - 1Z) tables); first_ones_def 0Z rest;
    if k = 1Z then after_all_def stays l [] else let next = (match x with None -> l | Some t -> replaced stays t l) in first_absent stays (k - 1Z) rest next
let rec (as_many_begun @ total) (columns : t list list) (l : table_line list) : {u : unit | amount (begun columns l) = amount l} =
  begun_def columns l; amount_def l; amount_def (begun columns l); match l with [] -> () | _ :: rest -> as_many_begun columns rest
let rec (all_first_ones @ total) (tables : table option list) : {u : unit | first_ones (amount tables) tables === tables && 0Z <= amount tables} =
  amount_def tables; first_ones_def (amount tables) tables; match tables with [] -> () | _ :: rest -> all_first_ones rest
let rec (few_after @ total) (stays : bool) (first : table) (tables : table option list) (k : {k : t | not (one_large stays first tables k)}) :
    {u : unit | is_long first || amount (lines_after stays first (first_ones k tables)) <= 10_000_000Z} =
  one_large_def stays first tables k; let l = begun first.columns first.lines in
  lines_after_def stays first (first_ones k tables); lines_after_def stays first (first_ones (k - 1Z) tables);
  if k <= 0Z then begin first_ones_def k tables; after_all_def stays l []; as_many_begun first.columns first.lines; lines_long first end
  else begin few_after stays first tables (k - 1Z); if is_there k tables then () else first_absent stays k tables l end
[@@decreases if k <= 0Z then 0Z else k]
let rec (none_before @ total) (stays : bool) (first : table) (tables : table option list) (k : {k : t | not (one_large stays first tables k)}) (j : {j : t | j <= k}) : {u : unit | not (one_large stays first tables j)} =
  one_large_def stays first tables k; if j = k then () else if k <= 0Z then one_large_def stays first tables j else none_before stays first tables (k - 1Z) j
[@@decreases if k <= 0Z then 0Z else k]
let (few_lines @ total) (stays : bool) (once : bool) (first : table) (tables : {l : table option list | first_reason (join_reasons stays once first l) === []}) (k : {k : t | k <= amount tables}) :
    {u : unit | amount (lines_after stays first (first_ones k tables)) <= 10_000_000Z && first_ones (amount tables) tables === tables} =
  let l = join_reasons stays once first tables in join_reasons_def stays once first tables;
  (match l with
   | a :: b :: c :: d :: e :: _ -> first_reason_def l; first_reason_def [ b; c; d; e ]; first_reason_def [ c; d; e ]; first_reason_def [ d; e ]; first_reason_def [ e ]
   | _ -> ());
  all_first_ones tables; none_before stays first tables (amount tables) k; few_after stays first tables k
