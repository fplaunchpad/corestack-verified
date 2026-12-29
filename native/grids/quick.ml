(* The reply of reading.ml, with quick functions where the definition goes through long lists again and again: sections 2 and 4. *)
open Bigint
open Basic_spec
open Join_spec
open Question_spec

let (quick_tables_refusal @ total) (j : joining) (p : {p : Quick_join.planted option list | p === Quick_join.plant j.others}) : {r : t list | r === tables_refusal j} =
  ghost_ (tables_refusal_def j);
  if 100Z < long_ j.others || table_long j.first_table || tables_long j.others then [ 40Z ]
  else if not (all_apart j.first_table.columns && tables_apart j.others) then [ 41Z ]
  else if not (lines_filled (long_ j.first_table.columns) j.first_table.lines && tables_filled j.others) then [ 42Z ]
  else
    let twice = if j.refuse then Quick_join.quick_twice 1Z (ghost_ j.others) p else 0Z in
    if twice <> 0Z then [ 43Z; twice ] else if Quick_join.quick_many j.outer (Quick_join.begin_ j.first_table.lines) (ghost_ j.others) p then [ 44Z ] else []
let (quick_tables @ total) (j : joining) (p : {p : Quick_join.planted option list | p === Quick_join.plant j.others}) : {r : t list | r === joined_answer j.outer j.latest j.first_table j.others} =
  ghost_ (joined_answer_def j.outer j.latest j.first_table j.others); let columns = all_columns j.first_table.columns j.others in
  let rows = Quick_join.quick_rows j.outer j.first_table.columns j.first_table.lines (ghost_ j.others) p in
  long_ columns :: texts_written columns (long_ rows :: rows_written j.latest columns rows (list_written (absent_from 1Z j.others) []))
(* 0 and the answer, or the reason. *)
let (quick_question @ total) (q : question) : {r : t list | r === (match refusal q with [] -> 0Z :: answer q | why -> why)} =
  ghost_ (Reading.question_itself q; refusal_def q; answer_def q);
  match q with
  | Cells g -> (match cells_refusal g with [] -> ghost_ (cells_refusal_def g; from_to_def 1Z g.side 1_000_000_000_000_000Z); 0Z :: Quick_grid.quick_grid g.by_parts g.fill g.side g.least_part g.land_ | why -> why)
  | Tables j -> let p = Quick_join.plant j.others in (match quick_tables_refusal j p with [] -> 0Z :: quick_tables j p | why -> why)
  | _ -> (match refusal q with [] -> 0Z :: answer q | why -> why)
let (quick_reply @ total) (l : t list option) : {r : t list | r === Reading.reply l && (match r with [] -> false | _ -> true)} =
  ghost_ (Reading.reply_def l; Reading.question_itself (Dry None));
  match l with None -> [ 1Z ] | Some l -> (match Reading.read l with None -> [ 2Z ] | Some q -> quick_question q)
