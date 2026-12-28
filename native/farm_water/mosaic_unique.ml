(* The second statement of section 2 leaves no choice: two answers that it takes for one file are the same, byte by byte, or the same reason. *)
open Bigint
open Mosaic_plain

(* {1 Nine bytes} *)

let (one_eight @ total) (a0 : {c : int | is_byte c}) (a1 : {c : int | is_byte c}) (a2 : {c : int | is_byte c}) (a3 : {c : int | is_byte c}) (a4 : {c : int | is_byte c}) (a5 : {c : int | is_byte c}) (a6 : {c : int | is_byte c}) (a7 : {c : int | is_byte c})
    (b0 : {c : int | is_byte c}) (b1 : {c : int | is_byte c}) (b2 : {c : int | is_byte c}) (b3 : {c : int | is_byte c}) (b4 : {c : int | is_byte c}) (b5 : {c : int | is_byte c}) (b6 : {c : int | is_byte c})
    (b7 : {c : int | is_byte c && eight a0 a1 a2 a3 a4 a5 a6 a7 = eight b0 b1 b2 b3 b4 b5 b6 c}) : {u : unit | a0 === b0 && a1 === b1 && a2 === b2 && a3 === b3 && a4 === b4 && a5 === b5 && a6 === b6 && a7 === b7} =
  eight_def a0 a1 a2 a3 a4 a5 a6 a7; eight_def b0 b1 b2 b3 b4 b5 b6 b7

(* Map [k] settles the pixel, so there is a map from 1 to [m] that does. *)
let rec (settled @ total) (b : file) (band : t) (p : t) (k : {k : t | 1Z <= k && settles b k band p}) (m : {m : t | k <= m}) : {u : unit | not (none_settles b m band p)} =
  none_settles_def b m band p; if m = k then () else settled b band p k (m - 1Z)
[@@decreases m - k]
let (good_settles @ total) (b : file) (band : {n : t | 0Z <= n && n < bands b}) (p : t) (k : {k : t | is_good b (value b k band p)}) : {u : unit | settles b k band p} =
  settles_def b k band p; let rec (has @ total) (from : {n : t | n <= band}) : {u : unit | good_from b k from p} = good_from_def b k from p; if from = band then () else has (from + 1Z) [@@decreases band - from] in has 0Z
let rec (hidden_at @ total) (b : file) (band : t) (p : t) (m : {m : t | all_hidden b m band p}) (k : {k : t | 1Z <= k && k <= m && is_good b (value b k band p)}) : {u : unit | not (none_settles b (k - 1Z) band p)} =
  all_hidden_def b m band p; if m = k then () else hidden_at b band p (m - 1Z) k
[@@decreases m - k]
(* The place of the map is the same. *)
let[@def] is_place (b : file) (band : t) (p : t) (k : t) : bool =
  if k = 0Z then all_hidden b (maps b) band p else 1Z <= k && k <= maps b && is_good b (value b k band p) && none_settles b (k - 1Z) band p
let rec (one_place @ total) (b : file) (band : {n : t | 0Z <= n && n < bands b}) (p : t) (k : {k : t | is_place b band p k}) (m : {m : t | is_place b band p m}) : {u : unit | k = m} =
  is_place_def b band p k; is_place_def b band p m;
  if k = m then () else if m = 0Z then hidden_at b band p (maps b) k else if k = 0Z then hidden_at b band p (maps b) m
  else if k < m then begin good_settles b band p k; settled b band p k (m - 1Z) end else begin good_settles b band p m; settled b band p m (k - 1Z) end
let (one_nine @ total) (b : file) (band : {n : t | 0Z <= n && n < bands b}) (p : t) (r : {r : bytes | nine_right b band p r}) (q : {q : bytes | nine_right b band p q}) : {u : unit | r === q} =
  nine_right_def b band p r; nine_right_def b band p q;
  match r, q with
  | [ a0; a1; a2; a3; a4; a5; a6; a7; k ], [ b0; b1; b2; b3; b4; b5; b6; b7; m ] ->
    is_place_def b band p (of_int k); is_place_def b band p (of_int m); one_place b band p (of_int k) (of_int m); one_eight a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
  | _ -> ()

(* {1 All records, and the reason} *)

let rec (one_list @ total) (b : file) (band : {n : t | 0Z <= n}) (p : t) (x : {x : bytes list | all_right b x band p}) (y : {y : bytes list | all_right b y band p}) : {u : unit | x === y} =
  all_right_def b x band p; all_right_def b y band p;
  match x, y with r :: x, q :: y -> one_nine b band p r q; if p + 1Z = pixels b then one_list b (band + 1Z) 0Z x y else one_list b band (p + 1Z) x y | _ -> ()
let (only_one @ total) (b : file) (x : {x : told | right b x}) (y : {y : told | right b y}) : {u : unit | x === y} =
  right_def b x; right_def b y; is_accepted_def b;
  match x, y with
  | No v, No w -> is_refused_def b (of_int v); is_refused_def b (of_int w); wrong_def b (of_int v); wrong_def b (of_int w)
  | Yes x, Yes y -> one_list b 0Z 0Z x y
  | No v, Yes _ | Yes _, No v -> is_refused_def b (of_int v); wrong_def b (of_int v)
