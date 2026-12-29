(* The second statement and the definition agree in section 7, and so for every question. *)
open Bigint
open Shape_spec
open Meet_spec
open Question_spec
open Plain
open Plain_laws
open Plain_maps
open Plain_lists
open Maps_laws
open Lists_laws

let rec (group_told @ total) (g : t list) (v : t) : {u : unit | has g v === in_group g v} = has_def g v; in_group_def g v; match g with [] -> () | _ :: rest -> group_told rest v
let rec (bodies_agree @ total) (g : t list) (i : t) (n : t) : {u : unit | those_in g 1Z i n === bodies_in g i n} = those_in_def g 1Z i n; bodies_in_def g i n; if n < i then () else begin group_told g i; bodies_agree g (i + 1Z) n end
[@@decreases if n < i then 0Z else n - i + 1Z]
let rec (ponds_agree @ total) (g : t list) (j : t) (n : t) : {u : unit | those_in g (-1Z) j n === ponds_in g j n} = those_in_def g (-1Z) j n; ponds_in_def g j n; if n < j then () else begin group_told g (0Z - j); ponds_agree g (j + 1Z) n end
[@@decreases if n < j then 0Z else n - j + 1Z]
let rec (partner_told @ total) (l : pair list) (i : t) (j : t) : {u : unit | has (partners l i) (0Z - j) === tied_to l i j} = partners_def l i; tied_to_def l i j; has_def [] (0Z - j); has_def (partners l i) (0Z - j); match l with [] -> () | _ :: rest -> partner_told rest i j
let rec (partners_agree @ total) (l : pair list) (i : t) (j : t) (n : t) : {u : unit | those_in (partners l i) (-1Z) j n === ponds_tied l i j n} = those_in_def (partners l i) (-1Z) j n; ponds_tied_def l i j n; if n < j then () else begin partner_told l i j; partners_agree l i (j + 1Z) n end
[@@decreases if n < j then 0Z else n - j + 1Z]
let rec (free_told @ total) (l : pair list) (j : t) : {u : unit | has_pond l j === tied_at_all l j} = has_pond_def l j; tied_at_all_def l j; match l with [] -> () | _ :: rest -> free_told rest j
let rec (free_agree @ total) (l : pair list) (j : t) (n : t) : {u : unit | single_ponds l j n === free_ponds l j n} = single_ponds_def l j n; free_ponds_def l j n; if n < j then () else begin free_told l j; free_agree l (j + 1Z) n end
[@@decreases if n < j then 0Z else n - j + 1Z]
(* The first body of the group from [k] on is [i] exactly when none is lower. *)
let rec (first_is @ total) (g : t list) (k : t) (i : {i : t | k <= i && in_group g i}) (n : {n : t | i <= n}) : {u : unit | match bodies_in g k n with [] -> false | first :: _ -> first <= i && (first = i) === none_lower g k i} =
  bodies_in_def g k n; none_lower_def g k i; if i <= k then () else if in_group g k then () else first_is g (k + 1Z) i n
[@@decreases if i <= k then 0Z else i - k]
let rec (groups_agree @ total) (l : pair list) (i : {i : t | 1Z <= i}) (nb : t) (np : t) : {u : unit | groups l i nb np === group_lines l i nb np} =
  groups_def l i nb np; group_lines_def l i nb np;
  if nb < i then free_agree l 1Z np
  else begin
    let g = tied [ i ] l in Group_laws.tied_told [ i ] l; Group_laws.all_in_def [ i ] g; group_told g i; bodies_agree g 1Z nb; ponds_agree g 1Z np; first_is g 1Z i nb; groups_agree l (i + 1Z) nb np end
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let rec (each_agree @ total) (l : pair list) (i : t) (nb : t) (np : t) : {u : unit | each_body l i nb np === body_lines l i nb np} =
  each_body_def l i nb np; body_lines_def l i nb np; if nb < i then free_agree l 1Z np else begin partners_agree l i 1Z np; each_agree l (i + 1Z) nb np end
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let rec (group_number_told @ total) (l : outline list) : {u : unit | number_of_outlines l = amount l} = number_of_outlines_def l; amount_def l; match l with [] -> () | _ :: rest -> group_number_told rest
let rec (with_agrees @ total) (l : outline list) (i : t) : {u : unit | outline_no l i === outline_with l i} = outline_no_def l i; outline_with_def l i; match l with [] -> () | _ :: rest -> with_agrees rest (i - 1Z)
let rec (then_agrees @ total) (o : outline) (more : outline) : {u : unit | parts_and o more === parts_then o more} = parts_and_def o more; parts_then_def o more; match o with [] -> () | _ :: rest -> then_agrees rest more
let rec (parts_agree @ total) (l : outline list) (n : t list) (more : outline) : {u : unit | all_parts l n more === outlines_with l n more} = all_parts_def l n more; outlines_with_def l n more; match n with [] -> () | i :: rest -> parts_agree l rest more; with_agrees l i; then_agrees (outline_with l i) (outlines_with l rest more)
let rec (corners_agree @ total) (r : ring) (more : t list) : {u : unit | ring_written r more === corners_told r more && corners_count r = amount r} = ring_written_def r more; corners_told_def r more; corners_count_def r; amount_def r; match r with [] -> () | _ :: rest -> corners_agree rest more
let rec (rings_agree @ total) (p : part) (more : t list) : {u : unit | rings_written p more === rings_told p more && rings_count p = amount p} = rings_written_def p more; rings_told_def p more; rings_count_def p; amount_def p; match p with [] -> () | r :: rest -> rings_agree rest more; corners_agree r (rings_told rest more)
let rec (outline_agrees @ total) (o : outline) (more : t list) : {u : unit | parts_written o more === parts_told o more && parts_count o = amount o} = parts_written_def o more; parts_told_def o more; parts_count_def o; amount_def o; match o with [] -> () | p :: rest -> outline_agrees rest more; rings_agree p (parts_told rest more)
let rec (join_lines_told @ total) (b : outline list) (p : outline list) (l : line list) (more : t list) : {u : unit | lines_written b p l more === each_line b p l more && lines_count l = amount l} =
  lines_written_def b p l more; each_line_def b p l more; lines_count_def l; amount_def l;
  match l with [] -> () | k :: rest ->
    join_lines_told b p rest more; let later = each_line b p rest more in parts_agree p k.ponds []; let q = outlines_with p k.ponds [] in parts_agree b k.bodies q; let o = outlines_with b k.bodies q in outline_agrees o later; outline_written_def o later;
    let tail = amount o :: parts_told o later in counted_told k.ponds tail; counted_told k.bodies (behind (counted k.ponds) tail)
let rec (times_agree @ total) (l : line list) (j : t) : {u : unit | lines_with l j = times_there l j} = lines_with_def l j; times_there_def l j; match l with [] -> () | k :: rest -> group_told k.ponds j; times_agree rest j
let rec (two_agree @ total) (l : line list) (j : t) (n : t) : {u : unit | shared_ponds l j n === in_two_lines l j n} = shared_ponds_def l j n; in_two_lines_def l j n; if n < j then () else begin times_agree l j; two_agree l (j + 1Z) n end
[@@decreases if n < j then 0Z else n - j + 1Z]
let rec (behind_nil @ total) (l : t list) : {u : unit | behind l [] === l} = behind_def l []; match l with [] -> () | _ :: rest -> behind_nil rest
let (merge_agrees @ total) (how : meet) (join : join) (b : outline list) (p : outline list) : {u : unit | merged_answer how join b p === merge_told how join b p} =
  merged_answer_def how join b p; merge_told_def how join b p; lines_def how join b p; group_number_told b; group_number_told p; let l = pairs how b 1Z p in let k = lines how join b p in
  (match join with Groups -> groups_agree l 1Z (amount b) (amount p) | Each_body -> each_agree l 1Z (amount b) (amount p)); two_agree k 1Z (amount p); let s = in_two_lines k 1Z (amount p) in counted_told s []; behind_nil (counted s); join_lines_told b p k (counted s)

(* {1 Every question} *)

let (answer_told @ total) (q : question) : {u : unit | answer q === told q} =
  answer_def q; told_def q;
  match q with
  | Repair (fill, kx, ky, o, l) -> repair_agrees fill kx ky o l
  | Remain (source, limit, l) -> remain_agrees source limit l
  | Pixels (b, m, n, o) -> pixels_agree b m n o
  | Places (how, l, w, v) -> records_agree how w v l 0Z
  | Records c -> Census_laws.census_agrees c
  | Merge (how, join, b, p) -> merge_agrees how join b p
let (question_told @ total) (q : question) : {u : unit | said q === (if refusal q = 0Z then 0Z :: answer q else [ refusal q ])} = said_def q; refusal_told q; answer_told q
