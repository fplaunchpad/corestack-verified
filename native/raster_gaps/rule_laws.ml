(* The answer of question_spec.ml is right for every line, and no other list of values is.

   That no other is right needs that a number below one that is reached is reached too. This is a fact about roots, and lean/ proves it for the text of
   root_plain.ml. Here it is an argument of the theorem, [falls]. *)
open Bigint
open Word_spec
open Gaps_spec
open Question_spec
open Plain
open Place_laws
open Rule_plain
open Raster_laws

(* {1 One number alone} *)

let (alone_told @ total) (why : t) : {u : unit | alone (Cell_spec.refuse why) why} =
  let a = Cell_spec.refuse why in Cell_spec.refuse_def why; alone_def a why; size_def a; size_def []; gives_def a 0Z why; out_def a 0Z
let (alone_one @ total) (why : t) (a : {a : t option list | alone a why}) (b : {b : t option list | alone b why}) : {u : unit | a === b} =
  alone_def a why; alone_def b why; size_def a; size_def b; gives_def a 0Z why; gives_def b 0Z why; out_def a 0Z; out_def b 0Z;
  match a, b with _ :: r, _ :: s -> size_up r; size_up s; size_def r; size_def s; (match r with [] -> () | _ :: r -> size_up r); (match s with [] -> () | _ :: s -> size_up s) | _ -> ()

(* {1 A line and its question} *)

let rec (cells_told @ total) (n : t) (l : word list) : {u : unit | all_cells n l === (odd_words l = 0Z && amount l = n) && 0Z <= odd_words l && 0Z <= amount l} =
  all_cells_def n l; odd_words_def l; amount_def l; match l with [] -> () | _ :: r -> cells_told (n - 1Z) r
let (wide_is @ total) (v : t) : {u : unit | is_wide v === too_far v} = is_wide_def v; too_far_def v; outside_def (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let rec (values_told @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | some_wide (rest_at l i) === bad_value l i (amount l)} =
  some_wide_def (rest_at l i); bad_value_def l i (amount l); step l i; word_is l i; amount_rest l i; amount_def (rest_at l i);
  match rest_at l i with [] -> () | w :: _ -> values_told l (i + 1Z); (match w with Word (Some v) -> wide_is v | _ -> ())
[@@decreases amount l - i]
let (range_is @ total) (low : t) (v : t) (high : t) : {u : unit | is_from low v high === not (outside low v high)} = is_from_def low v high; outside_def low v high
(* The seven words in front, and the rest. *)
let (front_is @ total) (l : word list) :
    {u : unit | (match l with
      | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: r -> word_at l 0Z === w0 && word_at l 1Z === w1 && word_at l 2Z === w2 && word_at l 3Z === w3 && word_at l 4Z === w4 && word_at l 5Z === w5 && word_at l 6Z === w6 && rest_at l 7Z === r && amount l = 7Z + amount r
        && (odd_words l = 0Z) === (odd_words r = 0Z && not (w0 === Odd) && not (w1 === Odd) && not (w2 === Odd) && not (w3 === Odd) && not (w4 === Odd) && not (w5 === Odd) && not (w6 === Odd))
      | _ -> amount l < 7Z)} =
  rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; amount_def l; odd_words_def l; amount_def [];
  match l with
  | [] -> ()
  | _ :: l -> amount_def l; odd_words_def l; (match l with
    | [] -> ()
    | _ :: l -> amount_def l; odd_words_def l; (match l with
      | [] -> ()
      | _ :: l -> amount_def l; odd_words_def l; (match l with
        | [] -> ()
        | _ :: l -> amount_def l; odd_words_def l; (match l with
          | [] -> ()
          | _ :: l -> amount_def l; odd_words_def l; (match l with
            | [] -> ()
            | _ :: l -> amount_def l; odd_words_def l; (match l with [] -> () | _ :: r -> cells_told 0Z r))))))
let[@def] question_in (l : word list) : asked option =
  match l with
  | Word (Some low) :: Word reach :: Word (Some tie) :: Word (Some a) :: Word (Some b) :: Word (Some wide) :: Word (Some high) :: _ -> Some { low; reach; tie; a; b; wide; high }
  | _ -> None
let (numbers_are @ total) (l : word list) :
    {u : unit | match question_in l with
      | Some q -> is_number l 0Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z && is_number l 6Z && q.low = number_at l 0Z && q.tie = number_at l 2Z && q.a = number_at l 3Z && q.b = number_at l 4Z
        && q.wide = wide l && q.high = high l && (match q.reach with Some r -> is_number l 1Z && number_at l 1Z = r | None -> not (is_number l 1Z))
      | None -> not (is_question l)} =
  question_in_def l; front_is l; word_is l 0Z; word_is l 1Z; word_is l 2Z; word_is l 3Z; word_is l 4Z; word_is l 5Z; word_is l 6Z; is_question_def l; wide_def l; high_def l; let _ : {u : unit | not (0Z <= wide l && 0Z <= high l) || 0Z <= wide l * high l} = () in ()
let (reply_is_right @ total) (l : word list) : {u : unit | right l (reply l)} =
  reply_def l; question_in_def l; numbers_are l; front_is l; let a = reply l in right_def l a; alone_told 2Z; alone_told 11Z; alone_told 12Z; alone_told 13Z; alone_told 14Z; alone_told 15Z;
  match question_in l with
  | None -> ()
  | Some q ->
    let r = rest_at l 7Z in is_question_def l; range_is 0Z q.tie 2Z; cells_told (q.wide * q.high) r; let _ : {u : unit | not (0Z <= wide l && 0Z <= high l) || 0Z <= wide l * high l} = () in
    if is_question l then begin
      answer_def q r; refusal_def q r; bad_size_def l; bad_reach_def l; bad_scale_def l; range_is 1Z q.wide 4_000Z; range_is 1Z q.high 4_000Z; (match q.reach with Some v -> range_is 1Z v 10_000Z | None -> ());
      wide_is q.low; values_told l 7Z; range_is 1Z q.a 1_000_000_000Z; range_is 1Z q.b 1_000_000_000Z; outside_def 0Z q.tie 2Z; outside_def 1Z q.a 1_000_000_000Z; outside_def 1Z q.b 1_000_000_000Z;
      if refusal q r <> 0Z then () else begin is_asked_def l q; Pile_laws.is_full_def l; far_of_def q; reach_def l; raster_told l q end
    end else ()

(* {1 One answer only} *)

(* The fact about roots, for quarters with a distance of at least 1 that are empty or have a value. *)
let[@def] is_fraction (t_ : t) (m : t) (n : t) : bool = 1Z <= n && ((m = 0Z && t_ = 0Z) || 1Z <= m)
type falls =
  (a : t) -> (b : t) -> (k : t) -> (t1 : t) -> (m1 : t) -> (n1 : t) -> (t2 : t) -> (m2 : t) -> (n2 : t) -> (t3 : t) -> (m3 : t) -> (n3 : t) -> (t4 : t) -> (m4 : t) -> (n4 : t) ->
  (h : {h : t | 1Z <= a && 1Z <= b && is_fraction t1 m1 n1 && is_fraction t2 m2 n2 && is_fraction t3 m3 n3 && is_fraction t4 m4 n4 && k <= h && Root_plain.reaches a b h t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4}) ->
  {u : unit | Root_plain.reaches a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4}
let (quarter_fraction @ total) (l : word list) (q : {q : asked | is_asked l q}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l && not (is_valid l i j)}) (up : bool) (left : bool) :
    {u : unit | let s = Count_laws.quarter_of up left in is_fraction (top l i j s) (many l i j s) (squared l i j s)} =
  let s = Count_laws.quarter_of up left in is_asked_def l q; Quarter_laws.quarter_is l up left i j q.tie (far_of q); is_fraction_def (top l i j s) (many l i j s) (squared l i j s)
let (one_number @ total) (falls : falls @ total) (l : word list) (q : {q : asked | is_asked l q}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l && not (is_valid l i j)}) (k : {k : t | is_filled l i j k}) (h : {h : t | is_filled l i j h}) : {u : unit | k = h} =
  is_asked_def l q; Count_laws.quarter_of_def true true; Count_laws.quarter_of_def false true; Count_laws.quarter_of_def true false; Count_laws.quarter_of_def false false;
  quarter_fraction l q i j true true; quarter_fraction l q i j false true; quarter_fraction l q i j true false; quarter_fraction l q i j false false;
  let a = number_at l 3Z in let b = number_at l 4Z in let t1 = top l i j Upper_left in let m1 = many l i j Upper_left in let n1 = squared l i j Upper_left in let t2 = top l i j Lower_left in let m2 = many l i j Lower_left in let n2 = squared l i j Lower_left in
  let t3 = top l i j Upper_right in let m3 = many l i j Upper_right in let n3 = squared l i j Upper_right in let t4 = top l i j Lower_right in let m4 = many l i j Lower_right in let n4 = squared l i j Lower_right in
  is_filled_def l i j k; is_filled_def l i j h; Root_plain.is_largest_def a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4; Root_plain.is_largest_def a b h t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4;
  if k < h then falls a b (k + 1Z) t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h else if h < k then falls a b (h + 1Z) t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 k else ()
let (one_cell @ total) (falls : falls @ total) (l : word list) (q : {q : asked | is_asked l q}) (i : {i : t | 0Z <= i && i < wide l}) (j : {j : t | 0Z <= j && j < high l}) (v : t option) (m : {m : t option | cell_right l i j v m}) (w : t option) (n : {n : t option | cell_right l i j w n}) :
    {u : unit | v === w && m === n} =
  cell_right_def l i j v m; cell_right_def l i j w n; is_just_def m 0Z; is_just_def n 0Z; is_just_def m 1Z; is_just_def n 1Z; is_just_def m 2Z; is_just_def n 2Z; is_asked_def l q;
  match v, w with
  | Some k, Some h -> if is_valid l i j then nearest_one (value_at l i j * number_at l 3Z) (number_at l 4Z) k h else if no_quarter l i j then () else one_number falls l q i j k h
  | _ -> ()
let rec (same_row @ total) (falls : falls @ total) (l : word list) (q : {q : asked | is_asked l q}) (a : t option list) (b : t option list) (j : {j : t | 0Z <= j && j < high l && tail a (spot l 0Z (j + 1Z)) === tail b (spot l 0Z (j + 1Z)) && spot l 0Z (j + 1Z) <= size a && spot l 0Z (j + 1Z) <= size b})
    (i : {i : t | 0Z <= i && i <= wide l && row_right l a j i && row_right l b j i}) : {u : unit | tail a (spot l i j) === tail b (spot l i j)} =
  is_asked_def l q; Pile_laws.is_full_def l; row_right_def l a j i; row_right_def l b j i; spots l i j; let o = spot l i j in spot_up l i j;
  if i = wide l then () else begin
    same_row falls l q a b j (i + 1Z); one_cell falls l q i j (out a o) (out a (o + 1Z)) (out b o) (out b (o + 1Z)); tail_step a o; tail_step b o; tail_step a (o + 1Z); tail_step b (o + 1Z); tail_size a o; tail_size b o; tail_size a (o + 1Z); tail_size b (o + 1Z);
    spots l (i + 1Z) j; spots l 0Z (j + 1Z); let _ : {u : unit | o + 2Z <= spot l 0Z (j + 1Z)} = () in size_def []
  end
[@@decreases wide l - i]
let rec (same_rows @ total) (falls : falls @ total) (l : word list) (q : {q : asked | is_asked l q}) (a : t option list) (b : t option list)
    (j : {j : t | 0Z <= j && j <= high l && rows_right l a j && rows_right l b j && size a = 1Z + 2Z * (wide l * high l) && size b = size a}) : {u : unit | tail a (spot l 0Z j) === tail b (spot l 0Z j)} =
  is_asked_def l q; Pile_laws.is_full_def l; rows_right_def l a j; rows_right_def l b j; spots l 0Z j; let o = spot l 0Z j in spot_up l 0Z j;
  if j = high l then begin tail_size a o; tail_size b o; (match tail a o with [] -> () | _ :: r -> size_def (tail a o); size_up r); (match tail b o with [] -> () | _ :: r -> size_def (tail b o); size_up r) end
  else begin
    spots l 0Z (j + 1Z); let _ : {u : unit | (j + 1Z) * wide l <= wide l * high l} = (let _ : {u : unit | 0Z <= wide l * (high l - (j + 1Z))} = () in ()) in same_rows falls l q a b (j + 1Z); same_row falls l q a b j 0Z
  end
[@@decreases high l - j]
let (one_answer @ total) (falls : falls @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; numbers_are l;
  if not (is_question l) then alone_one 2Z a b else if bad_size l then alone_one 11Z a b else if bad_reach l then alone_one 12Z a b else if too_far (number_at l 0Z) then alone_one 13Z a b
  else if bad_value l 7Z (amount l) then alone_one 14Z a b else if bad_scale l then alone_one 15Z a b
  else match question_in l with
    | None -> ()
    | Some q ->
      is_question_def l; bad_scale_def l; outside_def 1Z q.a 1_000_000_000Z; outside_def 1Z q.b 1_000_000_000Z; outside_def 0Z q.tie 2Z; is_asked_def l q; Pile_laws.is_full_def l; far_of_def q; reach_def l;
      raster_right_def l a; raster_right_def l b; same_rows falls l q a b 0Z; spots l 0Z 0Z; tail_step a 0Z; tail_step b 0Z; tail_def a 0Z; tail_def b 0Z; gives_def a 0Z 0Z; gives_def b 0Z 0Z; size_def a; size_def b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a; size_def a; alone_def a 2Z; alone_def a 11Z; alone_def a 12Z; alone_def a 13Z; alone_def a 14Z; alone_def a 15Z; raster_right_def l a; gives_def a 0Z 0Z; out_def a 0Z
