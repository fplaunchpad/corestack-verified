(* Section 6: the answers of value_spec.ml are right by value_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Value_spec
open Plain
open Common_plain
open Value_plain
open Common_laws

(* {1 The root} *)

let (root_ends @ total) (s : t) (low : t) (high : {h : t | low < h && s <= h * h && (low = -1Z || (0Z <= low && low * low < s))}) :
    {u : unit | high - low > 1Z || (0Z <= high && s <= high * high && (high = 0Z || (high - 1Z) * (high - 1Z) < s))} = ()
let rec (root_is @ total) (s : t) (low : t) (high : {h : t | low < h && s <= h * h && (low = -1Z || (0Z <= low && low * low < s))}) :
    {u : unit | let r = root_between s low high in 0Z <= r && s <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < s)} =
  root_between_def s low high; root_ends s low high;
  if high - low <= 1Z then () else begin let middle = (low + high) / 2Z in if s <= middle * middle then root_is s low middle else root_is s middle high end
[@@decreases if high - low <= 1Z then 0Z else high - low]
let (squares @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) : {u : unit | x * x <= y * y} = let _ : {u : unit | y * y = x * x + (y - x) * (y + x) && 0Z <= (y - x) * (y + x)} = () in ()
let (none_lower @ total) (s : t) (r : {r : t | 0Z <= r && s <= r * r}) (q : {q : t | q = 0Z || (q - 1Z) * (q - 1Z) < s}) : {u : unit | q <= r} = if r < q then squares r (q - 1Z) else ()
let (one_root @ total) (s : t) (r : {r : t | 0Z <= r && s <= r * r && (r = 0Z || (r - 1Z) * (r - 1Z) < s)}) (q : {q : t | 0Z <= q && s <= q * q && (q = 0Z || (q - 1Z) * (q - 1Z) < s)}) : {u : unit | r = q} = none_lower s r q; none_lower s q r
let (square_turned @ total) (u : t) : {w : unit | (0Z - u) * (0Z - u) = u * u} = ()
let (square_small @ total) (u : {u : t | -500_000_000Z <= u && u <= 500_000_000Z}) : {w : unit | u * u <= 250_000_000_000_000_000Z} =
  if u < 0Z then begin square_turned u; squares (0Z - u) 500_000_000Z end else squares u 500_000_000Z

(* {1 Words} *)

let (up_to_is @ total) (l : word list) (i : t) (most_ : t) (v : {v : t option | word_at l i === Word v}) : {u : unit | is_word l i && is_up_to most_ v === not (too_far l i most_) && (match v with Some x -> is_number l i && not (is_mark l i) && number_at l i = x | None -> is_mark l i && not (is_number l i) && number_at l i = 0Z)} =
  word_told l i; is_word_def l i; too_far_def l i most_; is_up_to_def most_ v; match v with Some x -> from_to_def (0Z - most_) x most_ | None -> ()
let (odd_word @ total) (l : word list) (i : t) : {u : unit | is_word l i === (match word_at l i with Odd -> false | Word _ -> true)} = word_told l i; is_word_def l i
let (one_check @ total) (holds_ : bool) : {u : unit | first_reason [ { code = 15Z; holds_ } ] = (if holds_ then 15Z else 0Z)} = first_reason_def [ { code = 15Z; holds_ } ]; first_reason_def []
(* The first four words by their places. *)
let (four_words @ total) (l : word list) :
    {u : unit | match l with
      | [ _; a; b ] -> amount l = 3Z && word_at l 1Z === a && word_at l 2Z === b
      | [ _; a; b; c ] -> amount l = 4Z && word_at l 1Z === a && word_at l 2Z === b && word_at l 3Z === c
      | _ -> amount l <> 3Z && amount l <> 4Z} =
  amount_def []; words_from_def l 0Z; words_up l; step_on l 0Z; step_on l 1Z; step_on l 2Z; step_on l 3Z; step_on l 4Z; amount_def l;
  match l with [] -> () | _ :: r -> amount_def r; words_up r; (match r with [] -> () | _ :: r -> amount_def r; words_up r; (match r with [] -> () | _ :: r -> amount_def r; words_up r; (match r with [] -> () | _ :: r -> amount_def r; words_up r; (match r with [] -> () | _ :: r -> words_up r))))

let (difference_told @ total) (l : word list) : {u : unit | difference_right l (difference_reply l)} =
  let a = difference_reply l in difference_right_def l a; difference_reply_def l; difference_question_def l; four_words l; let bad = too_far l 2Z 1_000_000_000Z || too_far l 3Z 1_000_000_000Z in one_check bad;
  ends_right_def (difference_question l) [ { code = 15Z; holds_ = bad } ] (difference_say l a) a; alone_told 2Z; alone_told 15Z; odd_word l 2Z; odd_word l 3Z; word_told l 1Z; difference_say_def l a;
  match l with
  | [ _; Word (Some both); Word p; Word q ] ->
    is_choice_def both; from_to_def 0Z both 1Z; up_to_is l 2Z 1_000_000_000Z p; up_to_is l 3Z 1_000_000_000Z q; difference_def both p q; begins_told [ difference both p q ];
    (match p, q with Some p, Some q -> if 0Z <= p && 0Z <= q && 0Z < p + q then Place_laws.nearest_is (1_000_000Z * (p - q)) (p + q) else () | _ -> ())
  | _ -> ()
let (speed_told @ total) (l : word list) : {u : unit | speed_right l (speed_reply l)} =
  let a = speed_reply l in speed_right_def l a; speed_reply_def l; speed_question_def l; four_words l; let bad = too_far l 1Z 500_000_000Z || too_far l 2Z 500_000_000Z in one_check bad;
  ends_right_def (speed_question l) [ { code = 15Z; holds_ = bad } ] (speed_say l a) a; alone_told 2Z; alone_told 15Z; odd_word l 1Z; odd_word l 2Z; speed_say_def l a;
  match l with
  | [ _; Word u; Word v ] ->
    up_to_is l 1Z 500_000_000Z u; up_to_is l 2Z 500_000_000Z v; speed_def u v; begins_told [ speed u v ];
    (match u, v with Some x, Some y -> if bad then () else begin is_up_to_def 500_000_000Z u; is_up_to_def 500_000_000Z v; from_to_def (0Z - 500_000_000Z) x 500_000_000Z; from_to_def (0Z - 500_000_000Z) y 500_000_000Z; square_small x; square_small y; root_is (x * x + y * y) (-1Z) 1_000_000_000Z end | _ -> ())
  | _ -> ()
let (valid_told @ total) (l : word list) : {u : unit | valid_right l (valid_reply l)} =
  let a = valid_reply l in valid_right_def l a; valid_reply_def l; valid_question_def l; four_words l; let most_ = 1_000_000_000Z in let bad = too_far l 1Z most_ || too_far l 2Z most_ || number_at l 2Z < number_at l 1Z || too_far l 3Z most_ in one_check bad;
  ends_right_def (valid_question l) [ { code = 15Z; holds_ = bad } ] (valid_say l a) a; alone_told 2Z; alone_told 15Z; odd_word l 3Z; word_told l 1Z; word_told l 2Z; valid_say_def l a;
  match l with
  | [ _; Word (Some low); Word (Some high); Word v ] ->
    from_to_def (-1_000_000_000Z) low 1_000_000_000Z; from_to_def (-1_000_000_000Z) high 1_000_000_000Z; too_far_def l 1Z most_; too_far_def l 2Z most_; up_to_is l 3Z most_ v; valid_def low high v; begins_told [ valid low high v ]; outside_def low (number_at l 3Z) high
  | _ -> ()

(* {1 No other answers} *)

let (difference_one @ total) (l : word list) (a : {a : t option list | difference_right l a}) (b : {b : t option list | difference_right l b}) : {u : unit | a === b} =
  difference_right_def l a; difference_right_def l b; let bad = too_far l 2Z 1_000_000_000Z || too_far l 3Z 1_000_000_000Z in
  ends_one (difference_question l) [ { code = 15Z; holds_ = bad } ] a b (difference_say l a) (difference_say l b) (fun _ ->
    Window_laws.first_same a b; difference_say_def l a; difference_say_def l b; let p = number_at l 2Z in let q = number_at l 3Z in
    match a, b with [ _; Some r ], [ _; Some s ] -> if p = 0Z && q = 0Z then () else Place_laws.nearest_one (1_000_000Z * p - 1_000_000Z * q) (p + q) r s | _ -> ())
let (speed_one @ total) (l : word list) (a : {a : t option list | speed_right l a}) (b : {b : t option list | speed_right l b}) : {u : unit | a === b} =
  speed_right_def l a; speed_right_def l b; let bad = too_far l 1Z 500_000_000Z || too_far l 2Z 500_000_000Z in
  ends_one (speed_question l) [ { code = 15Z; holds_ = bad } ] a b (speed_say l a) (speed_say l b) (fun _ ->
    Window_laws.first_same a b; speed_say_def l a; speed_say_def l b; is_number_def l 1Z; is_number_def l 2Z; is_mark_def l 1Z; is_mark_def l 2Z;
    match a, b with [ _; Some r ], [ _; Some s ] -> one_root (number_at l 1Z * number_at l 1Z + number_at l 2Z * number_at l 2Z) r s | _ -> ())
let (valid_one @ total) (l : word list) (a : {a : t option list | valid_right l a}) (b : {b : t option list | valid_right l b}) : {u : unit | a === b} =
  valid_right_def l a; valid_right_def l b; let bad = too_far l 1Z 1_000_000_000Z || too_far l 2Z 1_000_000_000Z || number_at l 2Z < number_at l 1Z || too_far l 3Z 1_000_000_000Z in
  ends_one (valid_question l) [ { code = 15Z; holds_ = bad } ] a b (valid_say l a) (valid_say l b) (fun _ -> Window_laws.first_same a b; valid_say_def l a; valid_say_def l b)
