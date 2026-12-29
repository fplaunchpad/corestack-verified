(* The words of a line by their places, and the cells that stand there: what cell_spec.ml says of a list is what plain.ml says of places. [rest_at l i] are the
   words from place [i] on. *)
open Bigint
open Word_spec
open Cell_spec
open Plain

let[@def] rec rest_at (l : word list) (i : t) : word list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : word list) : {u : unit | 0Z <= amount l && words l = amount l} = amount_def l; words_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (step @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with [] -> amount l <= i && rest_at l (i + 1Z) === [] && word_at l i === Odd | w :: r -> i < amount l && word_at l i === w && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); word_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let rec (amount_rest @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (rest_at l i) = amount l - i} =
  rest_at_def l i; amount_def l; match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then () else amount_rest r (i - 1Z)

(* What the word at a place is. *)
let (word_is @ total) (l : word list) (i : t) :
    {u : unit | match word_at l i with
      | Word (Some v) -> is_number l i && not (is_mark l i) && number_at l i = v && number (word_at l i) = v
      | Word None -> not (is_number l i) && is_mark l i && number_at l i = 0Z
      | Odd -> not (is_number l i) && not (is_mark l i) && number_at l i = 0Z} =
  is_number_def l i; is_mark_def l i; number_at_def l i; number_def (word_at l i)
let (argument_is @ total) (l : word list) (i : t) (low : t) (high : t) : {u : unit | is_from_to low (word_at l i) high === not (bad_argument l i low high) && number (word_at l i) = number_at l i && (bad_argument l i low high || (low <= number_at l i && number_at l i <= high))} =
  word_is l i; is_from_to_def low (word_at l i) high; bad_argument_def l i low high; outside_def low (number_at l i) high; number_def (word_at l i)

(* {1 Cells} *)

(* The cell [c] is the one at place [p]. *)
let[@def] is_at (l : word list) (p : t) (c : cell) : bool @ ghost = ghost_ (c.why = why l p && c.v === (if why l p = 0Z then Some (number_at l p) else None))
let (cell_is @ total) (l : word list) (p : t) (low : t) (high : t) :
    {u : unit | let c = cell_of (word_at l p) (word_at l (p + 1Z)) in is_cell low high c === not (bad_cell l p low high) && (not (is_cell low high c) || is_at l p c)} =
  let c = cell_of (word_at l p) (word_at l (p + 1Z)) in
  cell_of_def (word_at l p) (word_at l (p + 1Z)); is_cell_def low high c; bad_cell_def l p low high; word_is l p; word_is l (p + 1Z); why_def l p; is_at_def l p c;
  bad_argument_def l (p + 1Z) 0Z 5Z; outside_def 0Z (number_at l (p + 1Z)) 5Z; bad_argument_def l p low high; outside_def low (number_at l p) high
(* The cells [c] are those from place [p] on. *)
let[@def] rec stand (l : word list) (p : t) (c : cell list) : bool @ ghost = ghost_ (match c with [] -> true | x :: r -> is_at l p x && stand l (p + 2Z) r)

let rec (count_up @ total) (c : cell list) : {u : unit | 0Z <= count c && 0Z <= knowns c && knowns c <= count c} =
  count_def c; knowns_def c; one_if_def true; one_if_def false; match c with [] -> () | _ :: r -> count_up r
let rec (cells_are @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n && amount l = p + 2Z * n}) (low : t) (high : t) :
    {u : unit | let c = cells_of (rest_at l p) in count c = n && are_cells low high c === not (some_bad l p (amount l) low high) && (not (are_cells low high c) || stand l p c)} =
  let r = rest_at l p in step l p; step l (p + 1Z); cells_of_def r; let c = cells_of r in count_def c; are_cells_def low high c; some_bad_def l p (amount l) low high; stand_def l p c;
  match r with
  | [] -> ()
  | [ _ ] -> ()
  | v :: w :: _ -> cell_is l p low high; cells_are l (p + 2Z) (n - 1Z) low high
[@@decreases n]

(* {1 What is worked out over them} *)

let (num_is @ total) (l : word list) (p : t) (c : {c : cell | is_at l p c}) : {u : unit | c.why = why l p && (c.why <> 0Z || num c = number_at l p) && (c.why = 0Z || num c = 0Z)} = is_at_def l p c; num_def c
let rec (folds_are @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | let stop = p + 2Z * count c in first_missing c = first_why l p stop && knowns c = known_count l p stop && sum c = known_total l p stop} =
  let stop = p + 2Z * count c in stand_def l p c; count_def c; count_up c; first_missing_def c; first_why_def l p stop; knowns_def c; known_count_def l p stop; sum_def c; known_total_def l p stop;
  one_if_def true; one_if_def false; match c with [] -> () | x :: r -> count_up r; num_is l p x; folds_are l (p + 2Z) r
let (gaps_are @ total) (l : word list) (gaps : t) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | gap_reason gaps c = why_list l gaps p (p + 2Z * count c) && (gap_reason gaps c <> 0Z || 1Z <= knowns c)} =
  let stop = p + 2Z * count c in folds_are l p c; count_up c; gap_reason_def gaps c; why_list_def l gaps p stop; count_def c; first_missing_def c; knowns_def c; one_if_def true; one_if_def false; match c with [] -> () | _ :: r -> count_up r

(* {1 Conditions, quotients and answers} *)

let (holds_is @ total) (op : {op : t | 1Z <= op && op <= 6Z}) (x : t) (y : t) : {u : unit | holds op x y === satisfies op x y} = holds_def op x y; satisfies_def op x y
let (flag_is @ total) (b : bool) : {u : unit | one_if b = flag b} = one_if_def b; flag_def b
let (nearest_is @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | is_nearest p q (nearest p q)} = nearest_def p q; is_nearest_def p q (nearest p q)

(* The values of [b] stand in [a] from place [o] on, and nothing is behind them. *)
let[@def] rec tail (a : t option list) (o : t) : t option list = if o <= 0Z then a else match a with [] -> [] | _ :: r -> tail r (o - 1Z)
let rec (tail_step @ total) (a : t option list) (o : {o : t | 0Z <= o}) : {u : unit | match tail a o with [] -> out a o === None | v :: r -> out a o === v && tail a (o + 1Z) === r} =
  tail_def a o; tail_def a (o + 1Z); out_def a o; match a with [] -> () | _ :: r -> if o = 0Z then tail_def r 0Z else tail_step r (o - 1Z)
let rec (size_up @ total) (a : t option list) : {u : unit | 0Z <= size a} = size_def a; match a with [] -> () | _ :: r -> size_up r
let rec (tail_size @ total) (a : t option list) (o : {o : t | 0Z <= o}) : {u : unit | match tail a o with [] -> size a <= o | _ :: _ -> size a = o + size (tail a o)} =
  tail_def a o; size_def a; size_up a; match a with [] -> () | _ :: r -> size_up r; if o = 0Z then () else tail_size r (o - 1Z)
(* A figure that is put at place [o]. *)
let (put_told @ total) (a : t option list) (o : {o : t | 0Z <= o}) (f : cell) (more : {r : t option list | tail a o === put f r}) :
    {u : unit | tail a (o + 2Z) === more && out a o === f.v && out a (o + 1Z) === Some f.why} = put_def f more; tail_step a o; tail_step a (o + 1Z)
let (one_told @ total) (a : t option list) (o : {o : t | 0Z <= o}) (v : t) (more : {r : t option list | tail a o === Some v :: r}) : {u : unit | tail a (o + 1Z) === more && gives a o v} =
  tail_step a o; gives_def a o v
let (over_told @ total) (a : t option list) (o : t) (reason : t) (v : {v : t | let f = over reason v in out a o === f.v && out a (o + 1Z) === Some f.why}) : {u : unit | is_figure a o reason v} =
  over_def reason v; missing_def reason; known_def v; is_figure_def a o reason v; gives_def a (o + 1Z) reason; gives_def a o v; is_none_def a o
(* A quotient, whose divisor is above 0 when there is no reason. *)
let (quotient_told @ total) (a : t option list) (o : t) (reason : t) (p : t) (q : {q : t | (reason <> 0Z || 0Z < q) && (let f = over reason (nearest p q) in out a o === f.v && out a (o + 1Z) === Some f.why)}) :
    {u : unit | is_quotient a o reason p q} =
  over_def reason (nearest p q); missing_def reason; known_def (nearest p q); is_quotient_def a o reason p q; gives_def a (o + 1Z) reason; if reason = 0Z then nearest_is p q else ()

(* {1 An answer as a whole} *)

let (answer_is @ total) (a : t option list) :
    {u : unit | (not (a === refuse 2Z) || alone a 2Z) && (not (a === refuse 11Z) || alone a 11Z) && (not (a === refuse 12Z) || alone a 12Z) && (not (a === refuse 13Z) || alone a 13Z)
      && (match a with [] -> true | v :: r -> (not (v === Some 0Z) || gives a 0Z 0Z) && tail a 1Z === r)} =
  alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z; gives_def a 0Z 2Z; gives_def a 0Z 11Z; gives_def a 0Z 12Z; gives_def a 0Z 13Z; gives_def a 0Z 0Z;
  refuse_def 2Z; refuse_def 11Z; refuse_def 12Z; refuse_def 13Z; out_def a 0Z; size_def a; size_def []; tail_def a 1Z; match a with [] -> () | _ :: r -> tail_def r 0Z

(* The values of two answers are the same in front of place [o]. *)
let[@def] rec same_before (a : t option list) (b : t option list) (o : t) : bool @ ghost = ghost_ (o <= 0Z || (out a (o - 1Z) === out b (o - 1Z) && same_before a b (o - 1Z)))
[@@decreases if o <= 0Z then 0Z else o]
let rec (shifted @ total) (x : t option) (y : t option) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before (x :: a) (y :: b) (o + 1Z)}) : {u : unit | same_before a b o && x === y} =
  same_before_def (x :: a) (y :: b) (o + 1Z); same_before_def a b o; out_def (x :: a) o; out_def (y :: b) o; if o = 0Z then () else shifted x y a b (o - 1Z)
[@@decreases if o <= 0Z then 0Z else o]
let rec (same_list @ total) (a : t option list) (b : {b : t option list | size a = size b && same_before a b (size a)}) : {u : unit | a === b} =
  size_def a; size_def b; size_up a; size_up b; same_before_def a b 0Z;
  match a, b with x :: a, y :: b -> size_up a; size_up b; shifted x y a b (size a); same_list a b | [], [] -> () | [], _ :: r -> size_up r | _ :: r, [] -> size_up r
let (one_more @ total) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o}) (v : {v : t | gives a o v && gives b o v}) : {u : unit | same_before a b (o + 1Z)} =
  gives_def a o v; gives_def b o v; same_before_def a b (o + 1Z)
let (figure_more @ total) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o}) (reason : t) (v : {v : t | is_figure a o reason v && is_figure b o reason v}) : {u : unit | same_before a b (o + 2Z)} =
  is_figure_def a o reason v; is_figure_def b o reason v; gives_def a o v; gives_def b o v; is_none_def a o; is_none_def b o; gives_def a (o + 1Z) reason; gives_def b (o + 1Z) reason;
  same_before_def a b (o + 1Z); same_before_def a b (o + 2Z)
let (apart @ total) (r : t) (s : {s : t | r < s}) (q : {q : t | 0Z < q}) : {u : unit | r * q + q <= s * q} = let _ : {u : unit | s * q = r * q + (s - r) * q && q <= (s - r) * q} = () in ()
let (nearest_one @ total) (p : t) (q : t) (r : {r : t | is_nearest p q r}) (s : {s : t | is_nearest p q s}) : {u : unit | r = s} =
  is_nearest_def p q r; is_nearest_def p q s; if r < s then apart r s q else if s < r then apart s r q else ()
let (quotient_more @ total) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o}) (reason : t) (p : t) (q : {q : t | is_quotient a o reason p q && is_quotient b o reason p q}) : {u : unit | same_before a b (o + 2Z)} =
  is_quotient_def a o reason p q; is_quotient_def b o reason p q; gives_def a (o + 1Z) reason; gives_def b (o + 1Z) reason; same_before_def a b (o + 1Z); same_before_def a b (o + 2Z);
  match out a o, out b o with Some r, Some s -> nearest_one p q r s | _ -> ()
(* A figure whose value is the same in both. *)
let (that_more @ total) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o})
    (reason : {r : t | gives a (o + 1Z) r && gives b (o + 1Z) r && (if r = 0Z then not (is_none a o) && not (is_none b o) && value a o = value b o else is_none a o && is_none b o)}) : {u : unit | same_before a b (o + 2Z)} =
  gives_def a (o + 1Z) reason; gives_def b (o + 1Z) reason; is_none_def a o; is_none_def b o; value_def a o; value_def b o; same_before_def a b (o + 1Z); same_before_def a b (o + 2Z)
let (figure_is @ total) (c : cell list) (answer : bool) (v : t) : {u : unit | figure c answer v === over (or_else (first_missing c) (no_answer_if (not answer))) v} =
  figure_def c answer v; or_else_def (first_missing c) (no_answer_if (not answer)); no_answer_if_def (not answer)

(* {1 A part of the cells and of the words} *)

let rec (some_cells @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 2Z * n <= amount l}) (low : t) (high : t) :
    {u : unit | let c = first_cells n (cells_of (rest_at l p)) in count c = n && are_cells low high c === not (some_bad l p (p + 2Z * n) low high) && (not (are_cells low high c) || stand l p c)} =
  let r = rest_at l p in step l p; step l (p + 1Z); cells_of_def r; let all = cells_of r in first_cells_def n all; let c = first_cells n all in
  count_def c; are_cells_def low high c; some_bad_def l p (p + 2Z * n) low high; stand_def l p c;
  match r with v :: w :: _ -> if n = 0Z then () else begin cell_is l p low high; some_cells l (p + 2Z) (n - 1Z) low high end | _ -> ()
[@@decreases n]
let rec (parted @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) (n : {n : t | 0Z <= n && n <= count c}) :
    {u : unit | let a = first_cells n c in let b = cells_behind n c in stand l p a && count a = n && stand l (p + 2Z * n) b && count b = count c - n} =
  first_cells_def n c; cells_behind_def n c; stand_def l p c; count_def c; let a = first_cells n c in stand_def l p a; count_def a;
  match c with [] -> () | _ :: r -> count_up r; if n = 0Z then () else parted l (p + 2Z) r (n - 1Z)
let rec (last_same @ total) (a : t option list) (b : t option list) (o : t) (k : {k : t | 0Z <= k && k < o && same_before a b o}) : {u : unit | out a k === out b k && value a k = value b k} =
  same_before_def a b o; value_def a k; value_def b k; if o <= 0Z || k = o - 1Z then () else last_same a b (o - 1Z) k
[@@decreases if o <= 0Z then 0Z else o]
let rec (reaches @ total) (a : t option list) (o : {o : t | 0Z <= o}) (v : {v : t | gives a o v}) : {u : unit | o < size a} =
  gives_def a o v; out_def a o; size_def a; size_up a; match a with [] -> () | _ :: r -> size_up r; if o = 0Z then () else begin gives_def r (o - 1Z) v; reaches r (o - 1Z) v end
