(* Section 11: the shares sorted by their keys are those that plain_answers.ml finds by counting how many are in front of each; and what the rest is. *)
open Bigint
open Cell_spec
open Words_spec
open Rule_spec
open Question_spec
open Sort
open Plain
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws
open Group_laws

(* The key of the share at place [i] of the line. *)
let[@def] key_at (l : word list) (i : t) : t list = [ - number_at l i; i - 7Z ]
let (keys_so @ total) (l : word list) (i : t) (j : t) : {u : unit | let o = order (key_at l i) (key_at l j) in (o = -1Z) === is_in_front l i j && (o = 0Z) === (number_at l i = number_at l j && i = j)} =
  let a = number_at l i in let b = number_at l j in let x = i - 7Z in let y = j - 7Z in key_at_def l i; key_at_def l j; is_in_front_def l i j; order_def [ - a; x ] [ - b; y ]; order_def [ x ] [ y ]; order_def [] []
let[@def] keys_from (l : word list) (i : t) (xs : t list) : bool @ ghost = ghost_ (nums_at l i xs)
let (key_first @ total) (l : word list) (i : t) (xs : {xs : t list | keys_from l i xs}) :
    {u : unit | match xs with [] -> length xs = 0Z && share_keys (i - 7Z) xs === [] | v :: r -> length xs = 1Z + length r && 0Z <= length r && v = number_at l i && keys_from l (i + 1Z) r && share_keys (i - 7Z) xs === key_at l i :: share_keys (i + 1Z - 7Z) r} =
  keys_from_def l i xs; nums_at_def l i xs; length_def xs; share_keys_def (i - 7Z) xs; match xs with [] -> () | v :: r -> length_up r; keys_from_def l (i + 1Z) r; key_at_def l i; share_key_def v (i - 7Z)

(* The keys from a place on: none is that of a place in front, and so none comes twice. *)
let rec (not_there @ total) (l : word list) (j : t) (i : {i : t | j < i}) (xs : {xs : t list | keys_from l i xs}) : {u : unit | not (has (key_at l j) (share_keys (i - 7Z) xs))} =
  key_first l i xs; has_def (key_at l j) (share_keys (i - 7Z) xs); match xs with [] -> () | _ :: r -> keys_so l j i; not_there l j (i + 1Z) r
let rec (front_is @ total) (l : word list) (j : t) (i : t) (xs : {xs : t list | keys_from l i xs}) :
    {u : unit | let s = sorted (share_keys (i - 7Z) xs) in in_front l j i (i + length xs) = below (key_at l j) s && Rule_spec.tally s = length xs} =
  let s = share_keys (i - 7Z) xs in key_first l i xs; in_front_def l j i (i + length xs); sorted_def s; below_def (key_at l j) []; Rule_spec.tally_def [];
  match xs with [] -> () | _ :: r -> let t = share_keys (i + 1Z - 7Z) r in let k = key_at l i in front_is l j (i + 1Z) r; keys_so l i j; not_there l i (i + 1Z) r; sorted_told t k; insert_below k (sorted t) (key_at l j)

(* The place that is found is that of the key with as many in front. *)
let[@def] all_keys (l : word list) (all : t list) : bool @ ghost = ghost_ (keys_from l 8Z all && number_at l 7Z = length all)
let rec (finds @ total) (l : word list) (all : {a : t list | all_keys l a}) (g : {g : t list | has g (sorted (share_keys 1Z all))}) (i : {i : t | 8Z <= i}) (xs : {xs : t list | keys_from l i xs && i + length xs = 8Z + length all && has g (share_keys (i - 7Z) xs)})
    (know : (k : t list) -> {u : unit | is_part (share_keys (i - 7Z) xs) (share_keys 1Z all) k}) : {u : unit | g === key_at l (share_behind l (below g (sorted (share_keys 1Z all))) i (i + length xs))} =
  let ks = share_keys 1Z all in let gs = sorted ks in let s = share_keys (i - 7Z) xs in let r = below g gs in all_keys_def l all; key_first l i xs; share_behind_def l r i (i + length xs); has_def g s;
  match xs with
  | [] -> ()
  | _ :: rest ->
    let k = key_at l i in let t = share_keys (i + 1Z - 7Z) rest in know k; is_part_def s ks k; has_def k s; one_of k k; one_of g k; sorted_told ks k; front_is l i 8Z all; same_place g k gs; order_back g k;
    if order g k = 0Z then () else finds l all g (i + 1Z) rest (fun h -> know h; is_part_def s ks h; is_part_def t ks h; has_def h s)

let rec (shares_told @ total) (l : word list) (all : {a : t list | all_keys l a}) (r : {r : t | 0Z <= r}) (part : {part : keys | rising part && r + Rule_spec.tally part = length all}) (know : (k : t list) -> {u : unit | is_behind part (sorted (share_keys 1Z all)) (r + 1Z) k})
    (a : t list) (o : {o : t | is_tail a o (each_share part)}) : {u : unit | shares_say l r a o} =
  let ks = share_keys 1Z all in let gs = sorted ks in each_share_def part; Rule_spec.tally_def part; shares_say_def l r a o; is_tail_def a o []; rising_def part; all_keys_def l all;
  match part with
  | [] -> ()
  | g :: rest ->
    Sort.size_up rest; know g; is_behind_def part gs (r + 1Z) g; has_def g part; one_of g g; below_def g part; one_if_def (order g g = -1Z); none_below g rest; sorted_told ks g;
    finds l all g 8Z all (fun k -> is_part_def ks ks k); let i = share_behind l r 8Z (8Z + length all) in key_at_def l i; let v = number_at l i in field_def g 0Z; field_def g 1Z; field_def [ i - 7Z ] 0Z; percent_def v; nearest_is v 100Z;
    let more = each_share rest in let p = if v = m () then m () else percent v in one_told a o (i - 7Z) (p :: more); one_told a (o + 1Z) p more;
    shares_told l all (r + 1Z) rest (fun k -> know k; is_behind_def part gs (r + 1Z) k; is_behind_def rest gs (r + 2Z) k; has_def k part; below_def k part; one_if_def (order g k = -1Z); before_def g k; if has k rest then least g rest k else ()) a (o + 2Z)

(* {1 The rest} *)

let rec (total_is @ total) (l : word list) (i : t) (xs : {xs : t list | keys_from l i xs}) : {u : unit | all_shares l i (i + length xs) = total xs} =
  key_first l i xs; all_shares_def l i (i + length xs); total_def xs; match xs with [] -> () | _ :: r -> total_is l (i + 1Z) r
let (rest_told @ total) (l : word list) (all : {xs : t list | all_keys l xs}) (a : t list) (o : {o : t | o = 1Z && is_tail a o (shares_answer (number_at l 1Z) all)}) : {u : unit | rest_says l a} =
  let least = number_at l 1Z in let ks = share_keys 1Z all in all_keys_def l all; keys_from_def l 8Z all; shares_answer_def least all; rest_says_def l a; total_is l 8Z all; among_is l (m ()) 8Z all; length_def all; is_in_def (m ()) all; (match all with [] -> () | _ :: r -> length_up r);
  let why = (match all with [] -> 5Z | _ -> if is_in (m ()) all then 4Z else 0Z) in let left = 1_000_000Z - total all in percent_def left; nearest_is left 100Z; one_if_def (left > least); one_if_def (left < - least);
  over_is why (percent left); over_is why (one_if (left > least)); over_is why (one_if (left < - least)); Sort.sorted_rises ks; front_is l 8Z 8Z all;
  let rest = each_share (sorted ks) in let r2 = put (over why (one_if (left < - least))) rest in let r1 = put (over why (one_if (left > least))) r2 in
  quotient_told a 1Z (over why (percent left)) r1 why left 100Z; figure_told a 3Z (over why (one_if (left > least))) r2 why (one_if (left > least)); figure_told a 5Z (over why (one_if (left < - least))) rest why (one_if (left < - least));
  shares_told l all 0Z (sorted ks) (fun k -> is_behind_def (sorted ks) (sorted ks) 1Z k) a 7Z
