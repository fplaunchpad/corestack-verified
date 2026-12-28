(* The answer of question_spec.ml to an accepted question is what [answer_says] of plain.ml says. *)
open Bigint
open Cell_spec
open Column_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws
open Cell_laws

let (answer_told @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z}) : {u : unit | answer_says l (0Z :: answer q)} =
  let a = 0Z :: answer q in let k = number_at l 0Z in let one = lines_in q.one in
  stands_is l q; refusal_def q; arguments_right_def q; sizes_right_def q; answer_def q; answer_says_def l a; is_kind_def k; first_shape_def k; second_shape_def k; is_formed_def q; is_there_def q.one; lines_in_def q.one; line_count_def l 5Z;
  tail_all a; one_told a 0Z 0Z (answer q); out_def a 0Z; layer_stands_def l 5Z (first_shape k) q.one;
  if k = 3Z then begin from_to_def 0Z q.a 1_000Z; keys_are l 7Z one; Matching_laws.records_at_def l q.a q.two; Matching_laws.matching_told l q.a q.two (keys_of one) a 1Z end
  else if k = 4Z then begin keys_are l 7Z one; Village_laws.villages_told l q.two 7Z (keys_of one) a 1Z end
  else if k = 51Z then begin limit_right_def q.a q.b; limit_right_def q.c q.d; Column_laws.numbers_told l q.one a 1Z end
  else if k = 52Z then begin names_fine_def one; from_to_def 1Z (how_many one) 100Z; is_column_def 52Z q.one; entries_at_def l 7Z one; Column_laws.names_told l one q.two a 1Z end
  else if k = 6Z then begin
    let all = Rule_spec.groups_in one in let gs = Rule_spec.sorted all in
    Group_laws.records_fine_def q.two; Group_laws.groups_true l 7Z one; kept_even { l; p = second l; f = 4Z; key = 0Z } q.two; kept_at_def { l; p = second l; f = 4Z; key = 0Z } 4Z q.two; Sort.sorted_rises all;
    Group_laws.groups_told l one q.two 0Z gs (fun h -> Sort.sorted_told all h; Rule_spec.before_def 0Z h; if is_in h all then Group_laws.true_one all h else ()) a 1Z end
  else if k = 7Z then begin from_to_def 0Z q.b 3Z; Shed_laws.own_is l q.one q.two 1Z q.a; Shed_laws.sheds_told l q.one q.two 1Z (Rule_spec.some_own (Rule_spec.sheds q.one q.two 1Z q.a)) a 1Z end
  else Height_laws.heights_told l q.one q.a a 1Z

(* The layers of an accepted question are in the ranges that heart_laws.ml asks for. *)
let (fine_told @ total) (l : word list) (q : {q : question | read l === Some q && refusal q = 0Z}) :
    {u : unit | (q.kind <> 4Z || Heart_laws.is_fine 4Z 2Z 10Z q.two) && (q.kind <> 6Z || Heart_laws.is_fine 6Z 2Z 4Z q.two) && (q.kind <> 8Z || lines_right 8Z 1Z (lines_in q.one))} =
  read_stands l; stands_is l q; refusal_def q; let k = q.kind in let f = second_shape k in second_shape_def k; Heart_laws.is_fine_def 4Z 2Z 10Z q.two; Heart_laws.is_fine_def 6Z 2Z 4Z q.two;
  if k = 4Z || k = 6Z then begin let v = { l; p = second l; f; key = 0Z } in kept_even v q.two; kept_at_def v f q.two end else ()
