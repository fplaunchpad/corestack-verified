(* The second statement of section 10. *)
open Bigint
open Plain
type span_said = Profile_spec.form

(* {1 Pieces}  What stands before the first comma, and what stands behind it, if there is one. *)

let[@def] rec before_comma (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 44Z then [] else c :: before_comma rest
let[@def] rec behind_comma (l : t list) : t list option = match l with [] -> None | c :: rest -> if c = 44Z then Some rest else behind_comma rest
(* [n] is a number of pieces that is large enough. *)
let[@def] rec cut_up (n : t) (l : t list) : t list list = before_comma l :: (if n <= 0Z then [] else match behind_comma l with None -> [] | Some rest -> cut_up (n - 1Z) rest)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] all_pieces (l : t list) : t list list = cut_up (amount l) l

(* Without the blanks at its beginning, and turned round twice for those at its end. *)
let[@def] rec skip_blanks (l : t list) : t list = match l with [] -> [] | c :: rest -> if c <> 32Z then l else skip_blanks rest
let[@def] rec turned_onto (l : t list) (behind : t list) : t list = match l with [] -> behind | c :: rest -> turned_onto rest (c :: behind)
let[@def] turned_round (l : t list) : t list = turned_onto l []
let[@def] back_trimmed (l : t list) : t list = turned_round (skip_blanks (turned_round l))
let[@def] trimmed (l : t list) : t list = back_trimmed (skip_blanks l)

(* {1 Numbers}  Digits by their places. *)

let[@def] is_figure_ (c : t) : bool = one_of c [ 48Z; 49Z; 50Z; 51Z; 52Z; 53Z; 54Z; 55Z; 56Z; 57Z ]
let[@def] rec figures_only (l : t list) : bool = match l with [] -> true | c :: rest -> figures_only rest && is_figure_ c
let[@def] rec ten_to (n : t) : t = if n <= 0Z then 1Z else ten_to (n - 1Z) * 10Z
[@@decreases if n <= 0Z then 0Z else n]
(* The first of n digits counts for 10^(n - 1), and the last for 1. *)
let[@def] rec by_place (l : t list) : t = match l with [] -> 0Z | c :: rest -> (c - 48Z) * ten_to (amount rest) + by_place rest
let[@def] rec before_the_point (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 46Z then [] else c :: before_the_point rest
let[@def] rec behind_the_point (l : t list) : t list option = match l with [] -> None | c :: rest -> if c = 46Z then Some rest else behind_the_point rest
(* In millionths. *)
let[@def] without_sign (l : t list) : t option =
  let a = before_the_point l in
  if amount a = 0Z || not (figures_only a) then None
  else match behind_the_point l with
    | None -> Some (by_place a * 1_000_000Z)
    | Some b -> if out 1Z (amount b) 6Z || not (figures_only b) then None else Some (by_place a * 1_000_000Z + by_place b * ten_to (6Z - amount b))
let[@def] minus_of (v : t option) : t option = match v with None -> None | Some v -> Some (-1Z * v)
let[@def] begins_with (c : t) (l : t list) : bool = match l with [] -> false | d :: _ -> c = d
let[@def] behind_first (l : t list) : t list = match l with [] -> [] | _ :: rest -> rest
let[@def] number_said (l : t list) : t option = if begins_with 45Z l then minus_of (without_sign (behind_first l)) else without_sign l

(* {1 Forms}  The minus between is the first one behind the first digit. *)

let[@def] rec to_minus (l : t list) : t list = match l with [] -> [] | c :: rest -> if c = 45Z then [] else c :: to_minus rest
let[@def] rec past_minus (l : t list) : t list option = match l with [] -> None | c :: rest -> if c = 45Z then Some rest else past_minus rest
let[@def] rec left_of_it (l : t list) : t list = match l with [] -> [] | c :: rest -> if is_figure_ c then c :: to_minus rest else c :: left_of_it rest
let[@def] rec right_of_it (l : t list) : t list option = match l with [] -> None | c :: rest -> if is_figure_ c then past_minus rest else right_of_it rest
let[@def] range_said (piece : t list) : span_said =
  let l = trimmed piece in
  if begins_with 60Z l then (match number_said (skip_blanks (behind_first l)) with None -> Profile_spec.Unread | Some a -> Profile_spec.Below a)
  else if begins_with 62Z l then (match number_said (skip_blanks (behind_first l)) with None -> Profile_spec.Unread | Some a -> Profile_spec.From a)
  else match right_of_it l with
    | None -> (match number_said l with None -> Profile_spec.Unread | Some a -> Profile_spec.Alone a)
    | Some b ->
      (match number_said (back_trimmed (left_of_it l)), number_said (skip_blanks b) with
       | Some a, Some b -> Profile_spec.Span (a, b)
       | _ -> Profile_spec.Unread)
let[@def] rec ranges_said (l : t list list) : span_said list = match l with [] -> [] | p :: rest -> range_said p :: ranges_said rest

(* {1 Faults}  0 for none. *)

let[@def] too_far (v : t) : bool = out (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let[@def] fault_said (f : span_said) : t =
  match f with
  | Profile_spec.Unread -> 1Z
  | Profile_spec.Below a -> if too_far a then 2Z else 0Z
  | Profile_spec.From a -> if too_far a then 2Z else 0Z
  | Profile_spec.Alone a -> if too_far a then 2Z else 3Z
  | Profile_spec.Span (a, b) -> if too_far a then 2Z else if too_far b then 2Z else if a < b then 0Z else 4Z
(* How many pieces have no fault before the first that has one, and what this has. *)
let[@def] rec sound_ones (l : span_said list) : t = match l with [] -> 0Z | f :: rest -> if fault_said f = 0Z then sound_ones rest + 1Z else 0Z
let[@def] rec fault_at (l : span_said list) (i : t) : t = match l with [] -> 0Z | f :: rest -> if i = 1Z then fault_said f else fault_at rest (i - 1Z)
let[@def] profile_reasons (text : t list) : reason list =
  let l = ranges_said (all_pieces text) in let place = sound_ones l + 1Z in
  [ { given_out = [ 100Z ]; holds_ = 10_000Z < amount text }; { given_out = [ 100Z + fault_at l place; place ]; holds_ = place <= amount l } ]

(* {1 Cuts and labels}  A range has a lower and an upper limit, or none on a side. *)

let[@def] lower_limit (f : span_said) : t option = match f with Profile_spec.From a | Profile_spec.Span (a, _) -> Some a | _ -> None
let[@def] upper_limit (f : span_said) : t option = match f with Profile_spec.Below b | Profile_spec.Span (_, b) -> Some b | _ -> None
let[@def] is_range (f : span_said) : bool = match f with Profile_spec.Alone _ | Profile_spec.Unread -> false | _ -> true
let[@def] holds_value (f : span_said) (x : t) : bool =
  is_range f && (match lower_limit f with None -> true | Some a -> not (x < a)) && (match upper_limit f with None -> true | Some b -> not (b <= x))
let[@def] rec some_holds (l : span_said list) (x : t) : bool = match l with [] -> false | f :: rest -> some_holds rest x || holds_value f x
(* The label changes at [x]. *)
let[@def] is_change (l : span_said list) (x : t) : bool = if some_holds l x then not (some_holds l (x - 1Z)) else some_holds l (x - 1Z)
(* The smaller of [best] and [v], when [v] is a change behind [past]. *)
let[@def] better (l : span_said list) (past : t option) (v : t option) (best : t option) : t option =
  match v with
  | None -> best
  | Some v -> if is_change l v && (match past with None -> true | Some p -> p < v) then (match best with None -> Some v | Some b -> if v < b then Some v else best) else best
let[@def] rec next_change (all : span_said list) (past : t option) (l : span_said list) : t option =
  match l with [] -> None | f :: rest -> better all past (lower_limit f) (better all past (upper_limit f) (next_change all past rest))
(* [n] is a number of cuts that is large enough: each range has two limits. *)
let[@def] rec cuts_behind (l : span_said list) (past : t option) (n : t) : t list =
  if n <= 0Z then [] else match next_change l past l with None -> [] | Some c -> c :: cuts_behind l (Some c) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] cuts_said (l : span_said list) : t list = cuts_behind l None (2Z * amount l)
(* The label of the values from each cut on. *)
let[@def] rec labels_from (l : span_said list) (cuts : t list) : t list = match cuts with [] -> [] | c :: rest -> yes (some_holds l c) :: labels_from l rest
let[@def] profile_said (text : t list) : t list =
  let l = ranges_said (all_pieces text) in let cuts = cuts_said l in
  let first = match cuts with [] -> some_holds l 0Z | c :: _ -> some_holds l (c - 1Z) in follow (counted cuts) (yes first :: labels_from l cuts)
