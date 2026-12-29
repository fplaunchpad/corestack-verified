(* The answer of question_spec.ml to an accepted question is what [answer_says] of plain_answers.ml says. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

let (answer_told @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z}) : {u : unit | answer_says l (0Z :: answer q)} =
  let a = 0Z :: answer q in let k = number_at l 0Z in let xs = lines_in q.table1 in
  stands_is l q; refusal_def q; arguments_right_def q; ranges_right_def q; answer_def q; answer_says_def l a; is_kind_def k; is_formed_def q; is_there_def q.table1; layer_stands_def l 6Z (numbers_in k 1Z) (bags_in k 1Z) q.table1;
  numbers_in_def k 1Z; bags_in_def k 1Z; numbers_in_def k 2Z; bags_in_def k 2Z; numbers_in_def k 3Z; bags_in_def k 3Z; has_texts_def k;
  tail_all a; one_told a 0Z 0Z (answer q); out_def a 0Z;
  if k = 4Z then begin from_to_def 0Z q.c 1Z; from_to_def 0Z q.d 1Z; Season_laws.right_told q.a xs l 8Z; Season_laws.seasons_told l q.a xs a 1Z end
  else if k = 5Z then begin from_to_def 0Z q.c 1Z; Village_laws.keys_are l 8Z xs; Village_laws.has_census_def l q.table2; Village_laws.groups_told l q.table2 (Rule_spec.keys_of xs) a 1Z end
  else if k = 6Z then begin
    Village_laws.keys_are l 8Z xs; let t = { Mark_laws.of_lists = q.table2; Mark_laws.of_marks = q.table3 } in Mark_laws.has_lists_def l q.table2; Mark_laws.has_marks_def l q.table3; Mark_laws.has_tables_def l t; Mark_laws.marks_said l t (Rule_spec.keys_of xs) a 1Z end
  else if k = 10Z then begin Group_laws.are_records_def l 8Z xs; Group_laws.all_records_def l xs; Group_laws.settlements_told l xs a 1Z end
  else if k = 11Z then begin Village_laws.keys_are l 8Z xs; Share_laws.keys_from_def l 8Z (Rule_spec.keys_of xs); Share_laws.all_keys_def l (Rule_spec.keys_of xs); Share_laws.rest_told l (Rule_spec.keys_of xs) a 1Z end
  else if k = 12Z then begin from_to_def 1Z q.a 100_000Z; Count_laws.has_patterns_def l q.table1; Count_laws.patterns_told l q.table1 a 1Z end
  else if k = 15Z then begin from_to_def 0Z q.a 2Z; Count_laws.works_right q.a xs l 8Z; Count_laws.are_all_works_def l xs; Count_laws.status_told l xs a 1Z end
  else Line_laws.blocks_told l q 8Z xs a 1Z
