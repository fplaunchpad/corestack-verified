(* Section 8: the answer of tree_spec.ml is right by tree_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec
open Tree_spec
open Plain
open Common_plain
open Row_plain
open Vote_plain
open Tree_plain
open Common_laws
open Row_laws

(* The words of the line give the question. *)
let[@def] same_trees (l : word list) (q : trees) : bool @ ghost = ghost_ (
  q === { y = number_at l 1Z; glc0 = value_at l 2Z; glc1 = value_at l 3Z; sat = value_at l 4Z; last_glc = number_at l 5Z; from_world = number_at l 6Z; from_sat = number_at l 7Z; a = number_at l 8Z; b = number_at l 9Z; c = number_at l 10Z;
          bands = number_at l 11Z; gap = number_at l 12Z }
  && 0Z <= q.bands && q.bands <= 3Z && 0Z <= q.gap && q.gap <= 3Z)

(* {1 The votes of the products} *)

let (vote_is @ total) (v : t option) (low : t) (high : t) (other : t) : {u : unit | votes_for_trees v low high other === (match v with None -> None | Some x -> Some (if x = other || (low <= x && x <= high) then 1Z else 0Z))} =
  votes_for_trees_def v low high other; match v with None -> () | Some x -> outside_def low x high; flag_def (x = other || not (outside low x high))
let (one_range @ total) (v : t option) (low : t) (high : t) : {u : unit | vote_of v [ { low; high } ] === (match v with None -> None | Some x -> Some (if low <= x && x <= high then 1Z else 0Z))} =
  vote_of_def v [ { low; high } ]; match v with None -> () | Some x -> in_some_def x [ { low; high } ]; in_some_def x []; from_to_def low x high
let (two_ranges @ total) (v : t option) (p : t) (q : t) : {u : unit | vote_of v [ { low = p; high = p }; { low = q; high = q } ] === (match v with None -> None | Some x -> Some (if x = p || x = q then 1Z else 0Z))} =
  let one = { low = p; high = p } in let two = { low = q; high = q } in vote_of_def v [ one; two ]; match v with None -> () | Some x -> in_some_def x [ one; two ]; in_some_def x [ two ]; in_some_def x []; from_to_def p x p; from_to_def q x q
let (glc_is @ total) (l : word list) (q : {q : trees | same_trees l q}) : {u : unit | glc_votes q === glc_there l} =
  same_trees_def l q; glc_votes_def q; glc_there_def l; one_range q.glc0 51Z 92Z; one_range q.glc1 51Z 92Z; vote_is q.glc0 51Z 92Z 51Z; vote_is q.glc1 51Z 92Z 51Z

(* {1 Lists of up to three votes} *)

let[@def] few_votes (v : t option list) (n : t) : bool = all_votes v && size v <= n
let (no_votes @ total) (n : {n : t | 0Z <= n}) : {u : unit | few_votes [] n && size [] = 0Z} = few_votes_def [] n; all_votes_def []; all_between_def 0Z 1Z []; size_def []
let (vote_more @ total) (v : {v : t option | is_between 0Z 1Z v}) (r : t option list) (n : {n : t | few_votes r n}) : {u : unit | few_votes (v :: r) (n + 1Z) && size (v :: r) = 1Z + size r && 0Z <= size r} =
  few_votes_def r n; few_votes_def (v :: r) (n + 1Z); all_votes_def r; all_votes_def (v :: r); all_between_def 0Z 1Z (v :: r); size_def (v :: r); values_up r
let (is_vote @ total) (v : t option) : {u : unit | is_between 0Z 1Z v === (match v with None -> true | Some x -> 0Z <= x && x <= 1Z)} = is_between_def 0Z 1Z v; match v with None -> () | Some x -> from_to_def 0Z x 1Z
let (verdict_vote @ total) (gap : t) (votes : t option list) (need : t) (v : {v : t option | verdict gap votes need v}) : {u : unit | is_between 0Z 1Z v} =
  verdict_def gap votes need v; is_vote v; is_gone_def v; is_value_def v (flag (need <= votes_like votes 1Z)); flag_def (need <= votes_like votes 1Z)
let (glc_told @ total) (l : word list) (q : {q : trees | same_trees l q}) :
    {u : unit | match glc q with Out -> glc_there l === [] | Says v -> (match glc_there l with [] -> false | _ :: _ -> true) && verdict q.bands (glc_there l) 1Z v && is_between 0Z 1Z v} =
  same_trees_def l q; glc_is l q; glc_def q; let votes = glc_votes q in glc_votes_def q; one_range q.glc0 51Z 92Z; one_range q.glc1 51Z 92Z; no_votes 0Z;
  let one = vote_of q.glc0 [ { low = 51Z; high = 92Z } ] in let two = vote_of q.glc1 [ { low = 51Z; high = 92Z } ] in is_vote one; is_vote two; vote_more two [] 0Z; vote_more one [ two ] 1Z; vote_more one [] 0Z;
  few_votes_def votes 2Z; few_votes_def votes 1Z;
  match votes with
  | [] -> ()
  | _ :: _ ->
    Vote_laws.turnout_is q.bands votes; Vote_laws.is_need_def q.bands [ 1Z; 1Z ] votes 1Z; let k = turnout q.bands votes in Figure_spec.number_in_def [ 1Z; 1Z ] k; Figure_spec.number_in_def [ 1Z ] (k - 1Z);
    Vote_laws.verdict_told q.bands [ 1Z; 1Z ] votes 1Z; verdict_vote q.bands votes 1Z (counted q.bands [ 1Z; 1Z ] votes).vote

(* {1 The answer} *)

let (part_first @ total) (x : product) (r : t option list) : {u : unit | match x with Says v -> not (is_between 0Z 1Z v) || taking_part (product_put x :: r) === said x (taking_part r) | Out -> taking_part (product_put x :: r) === said x (taking_part r)} =
  product_put_def x; taking_part_def (product_put x :: r); said_def x (taking_part r); is_value_def (product_put x) 2Z; match x with Says v -> is_vote v | Out -> ()
let[@def] fine_product (x : product) : bool = match x with Out -> true | Says v -> is_between 0Z 1Z v
let (said_more @ total) (x : {x : product | fine_product x}) (r : t option list) (n : {n : t | few_votes r n}) : {u : unit | few_votes (said x r) (n + 1Z)} =
  fine_product_def x; said_def x r; match x with Out -> few_votes_def r n; few_votes_def r (n + 1Z) | Says v -> vote_more v r n
let (trees_told @ total) (l : word list) (q : {q : trees | same_trees l q}) (world : t option) : {u : unit | trees_say l world (trees_answer q world)} =
  let a = trees_answer q world in same_trees_def l q; trees_answer_def q world; trees_say_def l world a; let one = glc q in let two = world_says q world in let three = sat_says q in
  glc_told l q; world_says_def q world; sat_says_def q; one_range world 1Z 1Z; two_ranges q.sat 6Z 13Z; vote_is world 1Z 1Z 1Z; vote_is q.sat 6Z 6Z 13Z; is_vote (vote_of world [ { low = 1Z; high = 1Z } ]); is_vote (vote_of q.sat [ { low = 6Z; high = 6Z }; { low = 13Z; high = 13Z } ]);
  fine_product_def one; fine_product_def two; fine_product_def three; product_put_def one; product_put_def two; product_put_def three; some_told 2Z; value_told (product_put two); value_told (product_put three);
  let v2 = product_put two in let v3 = product_put three in let votes = said one (said two (said three [])) in
  taking_part_def []; part_first three []; part_first two [ v3 ]; part_first one [ v2; v3 ]; no_votes 0Z; said_more three [] 0Z; said_more two (said three []) 1Z; said_more one (said two (said three [])) 2Z; few_votes_def votes 3Z;
  Vote_laws.turnout_is q.gap votes; let k = turnout q.gap votes in let needs = [ q.a; q.b; q.c ] in let need = number_at l (7Z + k) in Vote_laws.is_need_def q.gap needs votes need;
  Figure_spec.number_in_def needs k; Figure_spec.number_in_def [ q.b; q.c ] (k - 1Z); Figure_spec.number_in_def [ q.c ] (k - 2Z); Vote_laws.counted_told q.gap needs votes need
let (trees_one @ total) (l : word list) (world : t option) (r : {r : t option list | trees_say l world r}) (s : {s : t option list | trees_say l world s}) : {u : unit | r === s} =
  trees_say_def l world r; trees_say_def l world s;
  match r, s with
  | a :: b :: c :: more, a' :: b' :: c' :: more' ->
    (match glc_there l with [] -> value_same a a' 2Z | _ :: _ -> Vote_laws.verdict_one (number_at l 11Z) (glc_there l) 1Z a a');
    same_same b b' (if number_at l 1Z < number_at l 6Z then Some 2Z else votes_for_trees world 1Z 1Z 1Z); same_same c c' (if number_at l 1Z < number_at l 7Z then Some 2Z else votes_for_trees (value_at l 4Z) 6Z 6Z 13Z);
    let votes = taking_part [ a; b; c ] in Vote_laws.counted_one (number_at l 12Z) votes (number_at l (7Z + turnout (number_at l 12Z) votes)) more more'
  | _ -> ()

(* {1 The question} *)

let (words_three @ total) (l : word list) (i : t) (low : t) (high : t) :
    {u : unit | all_words l i 3Z === (is_word l i && is_word l (i + 1Z) && is_word l (i + 2Z)) && some_wrong l i 3Z low high === (wrong_at l i low high || wrong_at l (i + 1Z) low high || wrong_at l (i + 2Z) low high)} =
  all_words_def l i 3Z; all_words_def l (i + 1Z) 2Z; all_words_def l (i + 2Z) 1Z; all_words_def l (i + 3Z) 0Z; some_wrong_def l i 3Z low high; some_wrong_def l (i + 1Z) 2Z low high; some_wrong_def l (i + 2Z) 1Z low high; some_wrong_def l (i + 3Z) 0Z low high
let (eight_numbers @ total) (l : word list) : {u : unit | all_numbers l 5Z 8Z === (is_number l 5Z && is_number l 6Z && is_number l 7Z && is_number l 8Z && is_number l 9Z && is_number l 10Z && is_number l 11Z && is_number l 12Z)} =
  all_numbers_def l 5Z 8Z; all_numbers_def l 6Z 7Z; all_numbers_def l 7Z 6Z; all_numbers_def l 8Z 5Z; all_numbers_def l 9Z 4Z; all_numbers_def l 10Z 3Z; all_numbers_def l 11Z 2Z; all_numbers_def l 12Z 1Z; all_numbers_def l 13Z 0Z
(* The first twelve words behind the kind. *)
let (words_twelve @ total) (l : word list) : {u : unit | match trees_of (words_from l 1Z) with None -> not (trees_words l) | Some q -> trees_words l && same_trees l q && 13Z <= amount l} =
  let w = words_from l 1Z in trees_of_def w; trees_words_def l; words_three l 2Z 0Z 0Z; eight_numbers l; range_is 0Z (number_at l 11Z) 3Z; range_is 0Z (number_at l 12Z) 3Z; from_to_def 0Z (number_at l 11Z) 3Z; from_to_def 0Z (number_at l 12Z) 3Z;
  place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; place_is l 5Z; place_is l 6Z; place_is l 7Z; place_is l 8Z; place_is l 9Z; place_is l 10Z; place_is l 11Z; place_is l 12Z;
  match trees_of w with None -> () | Some q -> same_trees_def l q
let (wrong_number @ total) (l : word list) (i : {i : t | is_number l i}) (low : t) (high : t) : {u : unit | from_to low (number_at l i) high === not (wrong_at l i low high)} = wrong_at_def l i low high; range_is low (number_at l i) high
let (trees_fine @ total) (l : {l : word list | trees_words l}) (q : {q : trees | same_trees l q}) :
    {u : unit | good_year q === not (some_year l) && (is_class q.glc0 && is_class q.glc1 && is_class q.sat) === not (some_wrong l 2Z 3Z 0Z 255Z) && good_needs q === not (some_wrong l 8Z 3Z 1Z 3Z)} =
  same_trees_def l q; trees_words_def l; eight_numbers l; good_year_def q; some_year_def l; range_is 2_000Z q.y 2_199Z; words_three l 5Z 2_000Z 2_200Z; wrong_number l 5Z 2_000Z 2_200Z; wrong_number l 6Z 2_000Z 2_200Z; wrong_number l 7Z 2_000Z 2_200Z;
  words_three l 2Z 0Z 255Z; is_class_def q.glc0; is_class_def q.glc1; is_class_def q.sat; between_is l 2Z 0Z 255Z; between_is l 3Z 0Z 255Z; between_is l 4Z 0Z 255Z; good_needs_def q; words_three l 8Z 1Z 3Z; wrong_number l 8Z 1Z 3Z; wrong_number l 9Z 1Z 3Z; wrong_number l 10Z 1Z 3Z
let (trees_reply_told @ total) (l : word list) : {u : unit | trees_right l (trees_reply l)} =
  let a = trees_reply l in trees_right_def l a; trees_reply_def l; trees_question_def l; trees_checks_def l; let world = value_at l 13Z in
  Vote_laws.three_checks { code = 30Z; holds_ = some_year l } { code = 18Z; holds_ = some_wrong l 2Z 3Z 0Z 255Z || wrong_at l 13Z 0Z 255Z } { code = 25Z; holds_ = some_wrong l 8Z 3Z 1Z 3Z };
  ends_right_def (trees_question l) (trees_checks l) (match a with [] -> false | _ :: r -> trees_say l world r) a;
  alone_told 2Z; alone_told 30Z; alone_told 18Z; alone_told 25Z; words_from_def l 0Z; words_up l; place_is l 0Z; words_twelve l; past_is l 1Z 12Z; place_is l 13Z; Step_laws.nothing_left l (if 14Z <= amount l then 14Z else 0Z);
  match l with
  | _ :: rest ->
    (match trees_of rest with
     | Some q -> trees_fine l q; trees_refusal_def q world; is_class_def world; between_is l 13Z 0Z 255Z; begins_told (trees_answer q world); trees_told l q world
     | None -> ())
  | [] -> amount_def l
let (trees_reply_one @ total) (l : word list) (a : {a : t option list | trees_right l a}) (b : {b : t option list | trees_right l b}) : {u : unit | a === b} =
  let world = value_at l 13Z in trees_right_def l a; trees_right_def l b;
  ends_one (trees_question l) (trees_checks l) a b (match a with [] -> false | _ :: r -> trees_say l world r) (match b with [] -> false | _ :: r -> trees_say l world r) (fun _ ->
    Window_laws.first_same a b; match a, b with _ :: r, _ :: s -> trees_one l world r s | _ -> ())
