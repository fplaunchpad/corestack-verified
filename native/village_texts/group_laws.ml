(* Section 10: the groups of the records, sorted by insertion in the definition, are those that plain_answers.ml counts by going over the records. *)
open Bigint
open Cell_spec
open Words_spec
open Rule_spec
open Question_spec
open Sort
open Plain
open Plain_texts
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

(* {1 How many keys are before one} *)

let[@def] rec below (k : t list) (l : keys) : t = match l with [] -> 0Z | x :: r -> one_if (order x k = -1Z) + below k r
let rec (below_up @ total) (k : t list) (l : keys) : {u : unit | 0Z <= below k l} = below_def k l; match l with [] -> () | x :: r -> one_if_def (order x k = -1Z); below_up k r
(* One more key adds one exactly when it has not been there. *)
let rec (insert_below @ total) (r : t list) (l : {l : keys | rising l}) (k : t list) :
    {u : unit | below k (insert r l) = below k l + (if order r k = -1Z && not (has r l) then 1Z else 0Z) && Rule_spec.tally (insert r l) = Rule_spec.tally l + (if has r l then 0Z else 1Z)} =
  insert_def r l; below_def k l; below_def k (insert r l); below_def k []; has_def r l; rising_def l; one_if_def (order r k = -1Z); Rule_spec.tally_def l; Rule_spec.tally_def (insert r l); Rule_spec.tally_def [];
  match l with
  | [] -> ()
  | x :: rest -> one_of r x; order_back r x; before_def r x; before_def x r; insert_below r rest k; one_if_def (order x k = -1Z); if order r x < 0Z then (if has r rest then least x rest r else ()) else ()
let rec (none_below @ total) (x : t list) (l : {l : keys | rising (x :: l)}) : {u : unit | below x l = 0Z} =
  rising_def (x :: l); below_def x l;
  match l with [] -> () | y :: r -> rising_def l; order_back x y; before_def x y; one_if_def (order y x = -1Z); rising_def (x :: r); (match r with [] -> rising_def [] | z :: _ -> through x y z); none_below x r
(* The place of a key is one more than how many are before it. *)
let rec (place_is @ total) (k : t list) (i : t) (l : {l : keys | rising l}) : {u : unit | place_in k i l = (if has k l then i + below k l else 0Z)} =
  place_in_def k i l; has_def k l; below_def k l; rising_def l;
  match l with
  | [] -> ()
  | x :: r -> one_of k x; one_of x k; order_back k x; one_if_def (order x k = -1Z); before_def x k; place_is k (i + 1Z) r; if order k x = 0Z then none_below x r else if has k r then least x r k else ()
(* A key that is there has fewer in front of it than one behind it. *)
let rec (rank @ total) (a : t list) (b : {b : t list | before a b}) (l : keys) : {u : unit | below a l + (if has a l then 1Z else 0Z) <= below b l} =
  below_def a l; below_def b l; has_def a l;
  match l with
  | [] -> ()
  | x :: r -> rank a b r; one_if_def (order x a = -1Z); one_if_def (order x b = -1Z); one_of a x; one_of x a; before_def x a; before_def x b; before_def a b; if order x a = -1Z then through x a b else ()
let (same_place @ total) (a : t list) (b : t list) (l : {l : keys | has a l && has b l}) : {u : unit | (below a l = below b l) === (order a b = 0Z)} =
  one_of a b; if before a b then rank a b l else if before b a then rank b a l else ()

(* {1 The records in the line} *)

let[@def] are_records (l : word list) (p : t) (xs : line list) : bool @ ghost = ghost_ (lines_stand l p 0Z 2Z xs && are_texts xs)
let[@def] is_record (l : word list) (p : t) (x : line) : bool @ ghost = ghost_ (line_stands l p 0Z 2Z x && is_text x.one && is_text x.two)
let (record_first @ total) (l : word list) (p : t) (xs : {xs : line list | are_records l p xs}) :
    {u : unit | match xs with [] -> how_many xs = 0Z && record_keys xs === []
      | x :: r -> how_many xs = 1Z + how_many r && 0Z <= how_many r && is_record l p x && are_records l (behind_line l p 0Z 2Z) r && record_keys xs === record_key x :: record_keys r} =
  are_records_def l p xs; first_line l p 0Z 2Z xs; are_texts_def xs; record_keys_def xs; match xs with [] -> () | x :: r -> is_record_def l p x; are_records_def l (behind_line l p 0Z 2Z) r
let (compared_so @ total) (l : word list) (p : t) (x : {x : line | is_record l p x}) (q : t) (y : {y : line | is_record l q y}) : {u : unit | records_compared l p q = order (record_key x) (record_key y)} =
  is_record_def l p x; is_record_def l q y; Name_laws.records_are l p x q y
let rec (later_is @ total) (l : word list) (p : t) (x : {x : line | is_record l p x}) (q : t) (ys : {ys : line list | are_records l q ys}) : {u : unit | comes_later l p q (how_many ys) === has (record_key x) (record_keys ys)} =
  record_first l q ys; comes_later_def l p q (how_many ys); has_def (record_key x) (record_keys ys); match ys with [] -> () | y :: r -> compared_so l p x q y; later_is l p x (behind_line l q 0Z 2Z) r
let rec (all_are @ total) (l : word list) (q : t) (ys : {ys : line list | are_records l q ys}) : {u : unit | all_groups l q (how_many ys) = Rule_spec.tally (sorted (record_keys ys))} =
  let s = record_keys ys in record_first l q ys; all_groups_def l q (how_many ys); sorted_def s; Rule_spec.tally_def [];
  match ys with [] -> () | y :: r -> let k = record_key y in let next = behind_line l q 0Z 2Z in let t = record_keys r in all_are l next r; later_is l q y next r; sorted_told t k; insert_below k (sorted t) k
let rec (before_are @ total) (l : word list) (p : t) (x : {x : line | is_record l p x}) (q : t) (ys : {ys : line list | are_records l q ys}) : {u : unit | groups_before l p q (how_many ys) = below (record_key x) (sorted (record_keys ys))} =
  let s = record_keys ys in let me = record_key x in record_first l q ys; groups_before_def l p q (how_many ys); sorted_def s; below_def me [];
  match ys with
  | [] -> ()
  | y :: r -> let k = record_key y in let next = behind_line l q 0Z 2Z in let t = record_keys r in before_are l p x next r; compared_so l q y p x; later_is l q y next r; sorted_told t k; insert_below k (sorted t) me

(* {1 The answer} *)

(* All records of the line, and their groups. *)
let[@def] all_records (l : word list) (xs : line list) : bool @ ghost = ghost_ (are_records l 8Z xs && number_at l 7Z = how_many xs)
let (group_is @ total) (l : word list) (all : {xs : line list | all_records l xs}) (p : t) (x : {x : line | is_record l p x && has (record_key x) (record_keys all)}) :
    {u : unit | let gs = sorted (record_keys all) in has (record_key x) gs && group_of l p = 1Z + below (record_key x) gs && place_in (record_key x) 1Z gs = group_of l p} =
  let ks = record_keys all in all_records_def l all; group_of_def l p; before_are l p x 8Z all; sorted_told ks (record_key x); place_is (record_key x) 1Z (sorted ks)

(* What is said of the keys of a part of the records: they are among all. *)
let[@def] is_part (part : keys) (all : keys) (k : t list) : bool = not (has k part) || has k all
let rec (numbers_told @ total) (l : word list) (all : {xs : line list | all_records l xs}) (q : t) (ys : {ys : line list | are_records l q ys}) (know : (k : t list) -> {u : unit | is_part (record_keys ys) (record_keys all) k})
    (a : t list) (o : t) (rest : {rest : t list | is_tail a o (Rule_spec.ranks_in (sorted (record_keys all)) (record_keys ys) rest)}) : {u : unit | numbers_say l q (how_many ys) a o && is_tail a (o + how_many ys) rest} =
  let ks = record_keys all in let gs = sorted ks in let s = record_keys ys in record_first l q ys; numbers_say_def l q (how_many ys) a o; Rule_spec.ranks_in_def gs s rest;
  match ys with
  | [] -> ()
  | y :: r ->
    let k = record_key y in let t = record_keys r in know k; is_part_def s ks k; has_def k s; one_of k k; group_is l all q y; one_told a o (place_in k 1Z gs) (Rule_spec.ranks_in gs t rest);
    numbers_told l all (behind_line l q 0Z 2Z) r (fun h -> know h; is_part_def s ks h; is_part_def t ks h; has_def h s) a (o + 1Z) rest

let rec (first_is @ total) (l : word list) (all : {xs : line list | all_records l xs}) (g : {g : t list | has g (sorted (record_keys all))}) (n : {n : t | n = 1Z + below g (sorted (record_keys all))}) (q : t) (ys : {ys : line list | are_records l q ys})
    (know : (k : t list) -> {u : unit | is_part (record_keys ys) (record_keys all) k}) (i : t) : {u : unit | first_of_group l n q (how_many ys) i = place_in g i (record_keys ys)} =
  let ks = record_keys all in let gs = sorted ks in let s = record_keys ys in record_first l q ys; first_of_group_def l n q (how_many ys) i; place_in_def g i s;
  match ys with
  | [] -> ()
  | y :: r ->
    let k = record_key y in let t = record_keys r in know k; is_part_def s ks k; has_def k s; one_of k k; group_is l all q y; same_place g k gs;
    first_is l all g n (behind_line l q 0Z 2Z) r (fun h -> know h; is_part_def s ks h; is_part_def t ks h; has_def h s) (i + 1Z)

(* What is said of a key of the groups from number [n] on. *)
let[@def] is_behind (part : keys) (all : keys) (n : t) (k : t list) : bool = not (has k part) || (has k all && below k all = n - 1Z + below k part)
let rec (firsts_told @ total) (l : word list) (all : {xs : line list | all_records l xs}) (n : t) (part : {part : keys | rising part}) (know : (k : t list) -> {u : unit | is_behind part (sorted (record_keys all)) n k})
    (last : {last : t | last = n - 1Z + Rule_spec.tally part}) (a : t list) (o : {o : t | is_tail a o (Rule_spec.ranks_in (record_keys all) part [])}) : {u : unit | firsts_say l n last a o} =
  let ks = record_keys all in let gs = sorted ks in Rule_spec.ranks_in_def ks part []; Rule_spec.tally_def part; firsts_say_def l n last a o; is_tail_def a o []; rising_def part;
  match part with
  | [] -> ()
  | g :: r ->
    Sort.size_up r; know g; is_behind_def part gs n g; has_def g part; one_of g g; below_def g part; one_if_def (order g g = -1Z); none_below g r; all_records_def l all;
    first_is l all g n 8Z all (fun k -> is_part_def ks ks k) 1Z; one_told a o (place_in g 1Z ks) (Rule_spec.ranks_in ks r []);
    firsts_told l all (n + 1Z) r (fun k -> know k; is_behind_def part gs n k; is_behind_def r gs (n + 1Z) k; has_def k part; below_def k part; one_if_def (order g k = -1Z); before_def g k; if has k r then least g r k else ()) last a (o + 1Z)

let (settlements_told @ total) (l : word list) (all : {xs : line list | all_records l xs}) (a : t list) (o : {o : t | o = 1Z && is_tail a o (settlements (record_keys all) (sorted (record_keys all)))}) : {u : unit | settlements_say l a} =
  let ks = record_keys all in let gs = sorted ks in settlements_def ks gs; settlements_say_def l a; all_records_def l all; all_are l 8Z all; Sort.sorted_rises ks; let rest = Rule_spec.ranks_in ks gs [] in
  one_told a 1Z (Rule_spec.tally gs) (Rule_spec.ranks_in gs ks rest); numbers_told l all 8Z all (fun k -> is_part_def ks ks k) a 2Z rest; firsts_told l all 1Z gs (fun k -> is_behind_def gs gs 1Z k) (Rule_spec.tally gs) a (2Z + how_many all)
