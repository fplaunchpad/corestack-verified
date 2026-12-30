(* What Lean proves for all numbers and lists, and what one_laws.ml and reader_laws.ml take from there: lean/translate.py writes these words in Lean, and
   Asked.vox_right of lean/Asked.lean says that each of them is true. [k] and [m] are the indices of two questions, or of one. *)
open Bigint

(* A question that is not refused has one answer. *)
let[@def] is_one (a : t) (b : t) (x : t) (l : t list) (k : t) (why : t) (m : t) (how : t) : bool =
  not (Bounds_spec.is_question a b x l && a <= 1_000Z * b && Bounds_spec.is_answer a b x l k why && Bounds_spec.is_answer a b x l m how) || (why = how && (why <> 0Z || k = m))
let[@def] both_scored (a : t) (b : t) (x : t) (l : t list) (k : t) (y : t) (r : t list) (m : t) : bool = Bounds_spec.is_question a b x l && Bounds_spec.is_question a b y r && Bounds_spec.is_answer a b x l k 0Z && Bounds_spec.is_answer a b y r m 0Z
(* More rain in the window never has a smaller index. *)
let[@def] is_more (a : t) (b : t) (x : t) (y : t) (l : t list) (k : t) (m : t) : bool = not (both_scored a b x l k y l m) || y < x || k <= m
(* One more past window without rain never lowers the index. *)
let[@def] is_dry (a : t) (b : t) (x : t) (l : t list) (k : t) (m : t) : bool = not (both_scored a b x l k x (0Z :: l) m) || k <= m
(* All totals times one number have the same index. *)
let[@def] rec all_times (c : t) (l : t list) : t list = match l with [] -> [] | p :: r -> (c * p) :: all_times c r
let[@def] is_times (a : t) (b : t) (x : t) (c : t) (l : t list) (k : t) (m : t) : bool = not (both_scored a b x l k (c * x) (all_times c l) m) || c <= 0Z || k = m
