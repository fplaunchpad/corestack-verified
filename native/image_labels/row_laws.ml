(* Lists of words by their places, and ranges: the two statements say the same. *)
open Bigint
open Word_spec
open Window_spec
open Row_spec
open Plain
open Common_plain
open Row_plain
open Common_laws

(* {1 Places}  [w] are the words from place [i] on. *)

let rec (past_is @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) : {u : unit | words_from l (i + n) === past n (words_from l i)} =
  let w = words_from l i in past_def n w; step_on l i; if n = 0Z then () else begin past_is l (i + 1Z) (n - 1Z); match w with [] -> past_def (n - 1Z) [] | _ -> () end
[@@decreases n]
let (none_left @ total) (n : t) : {u : unit | past n [] === []} = past_def n []
(* What word stands at a place, for both statements. *)
let (place_is @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match words_from l i with
      | [] -> amount l <= i && words_from l (i + 1Z) === [] && not (is_word l i) && not (is_number l i) && number_at l i = 0Z
      | w :: r -> i < amount l && words_from l (i + 1Z) === r
        && (match w with
            | Word v -> is_word l i && value_at l i === v && is_mark l i === (match v with None -> true | Some _ -> false) && (match v with Some v -> is_number l i && number_at l i = v | None -> not (is_number l i) && number_at l i = 0Z)
            | Odd -> not (is_word l i) && not (is_number l i) && number_at l i = 0Z)} =
  step_on l i; word_told l i; is_word_def l i; value_at_def l i

let rec (numbers_are @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) : {u : unit | are_numbers n (words_from l i) === all_numbers l i n} =
  let w = words_from l i in are_numbers_def n w; all_numbers_def l i n; place_is l i; if n = 0Z then () else numbers_are l (i + 1Z) (n - 1Z)
[@@decreases n]
let rec (figures_are @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) : {u : unit | are_figures n (words_from l i) === all_words l i n && (not (all_words l i n) || figures_of n (words_from l i) === values_at l i n)} =
  let w = words_from l i in are_figures_def n w; all_words_def l i n; figures_of_def n w; values_at_def l i n; place_is l i; if n = 0Z then () else figures_are l (i + 1Z) (n - 1Z)
[@@decreases n]
let rec (words_enough @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) (n : {n : t | 0Z <= n && (all_words l i n || all_numbers l i n)}) : {u : unit | i + n <= amount l} =
  all_words_def l i n; all_numbers_def l i n; place_is l i; if n = 0Z then () else words_enough l (i + 1Z) (n - 1Z)
[@@decreases n]

(* {1 What the numbers of a list are} *)

let rec (numbers_say @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n && all_numbers l i n}) (low : t) (high : t) (v : t) :
    {u : unit | let r = numbers_of n (words_from l i) in all_from_to low high r === not (some_wrong l i n low high) && Class_spec.is_among v r === one_of l i n v && Figure_spec.long_ r = n} =
  let w = words_from l i in let r = numbers_of n w in all_numbers_def l i n; numbers_of_def n w; all_from_to_def low high r; some_wrong_def l i n low high; Class_spec.is_among_def v r; one_of_def l i n v; Figure_spec.long__def r;
  place_is l i; wrong_at_def l i low high; range_is low (number_at l i) high; if n = 0Z then () else numbers_say l (i + 1Z) (n - 1Z) low high v
[@@decreases n]
let (between_is @ total) (l : word list) (i : t) (low : t) (high : t) : {u : unit | is_between low high (value_at l i) === not (wrong_at l i low high)} =
  is_between_def low high (value_at l i); wrong_at_def l i low high; value_at_def l i; range_is low (number_at l i) high
let rec (all_between_is @ total) (l : word list) (i : t) (n : {n : t | 0Z <= n}) (low : t) (high : t) : {u : unit | all_between low high (values_at l i n) === not (some_wrong l i n low high)} =
  let r = values_at l i n in values_at_def l i n; all_between_def low high r; some_wrong_def l i n low high; between_is l i low high; if n = 0Z then () else all_between_is l (i + 1Z) (n - 1Z) low high
[@@decreases n]
(* The place [n] of a list of numbers, the first is number 1. *)
let rec (number_in_is @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n && all_numbers l i n}) (k : {k : t | 1Z <= k && k <= n}) : {u : unit | Figure_spec.number_in (numbers_of n (words_from l i)) k = number_at l (i + k - 1Z)} =
  let w = words_from l i in let r = numbers_of n w in all_numbers_def l i n; numbers_of_def n w; Figure_spec.number_in_def r k; place_is l i; if k = 1Z then () else number_in_is l (i + 1Z) (n - 1Z) (k - 1Z)
[@@decreases n]
let rec (values_size @ total) (l : word list) (i : t) (n : {n : t | 0Z <= n}) : {u : unit | size (values_at l i n) = n} = values_at_def l i n; size_def (values_at l i n); if n = 0Z then () else values_size l (i + 1Z) (n - 1Z)
[@@decreases n]

(* {1 Values of an answer} *)

let (value_told @ total) (v : t option) : {u : unit | is_same v v && is_gone v === (v === None) && (match v with Some x -> is_value v x | None -> true)} = is_same_def v v; is_gone_def v; match v with Some x -> is_value_def v x | None -> ()
let (some_told @ total) (x : t) : {u : unit | is_value (Some x) x && is_gone None} = is_value_def (Some x) x; is_gone_def None
let (value_same @ total) (v : t option) (w : t option) (x : {x : t | is_value v x && is_value w x}) : {u : unit | v === w} = is_value_def v x; is_value_def w x
let (gone_same @ total) (v : {v : t option | is_gone v}) (w : {w : t option | is_gone w}) : {u : unit | v === w} = is_gone_def v; is_gone_def w
let (same_same @ total) (v : t option) (w : t option) (x : {x : t option | is_same v x && is_same w x}) : {u : unit | v === w} = is_same_def v x; is_same_def w x; match x with None -> gone_same v w | Some y -> value_same v w y
