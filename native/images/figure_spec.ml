(* Section 3 of rule_1.md: a figure of the images of one window. Definition.

   A question is [3 what p how limit why no_image no_value none_kept a b n] and [n] values. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec

(* {1 The limit}  None; a number, which is twice the limit; or the answer M of another question, with its reason. *)

type limit = Free | Above of t | Gone of t
(* [how] is 0 for no limit, 1 for a limit, and 2 for the answer of another question, whose reason is [why]. The reason beside a number is not looked at. *)
let[@def] limit_of (how : t) (limit : t option) (why : t) : limit option =
  match limit with
  | Some v -> if how = 0Z && v = 0Z && why = 0Z then Some Free else if (how = 1Z && why = 0Z) || (how = 2Z && from_to 0Z why 3Z) then Some (Above v) else None
  | None -> if how = 2Z && from_to 1Z why 3Z then Some (Gone why) else None

(* {1 The question} *)

(* [what] is 0 for sum, 1 for count, 2 for mean, 3 for largest and 4 for percentile. The three choices are 0 for none and 1 for zero. *)
type asked = { what : t; p : t; above : limit; no_image : t; no_value : t; none_kept : t; a : t; b : t }
let[@def] is_choice (v : t) : bool = from_to 0Z v 1Z
let[@def] is_asked (q : asked) : bool = from_to 0Z q.what 4Z && is_choice q.no_image && is_choice q.no_value && is_choice q.none_kept
let[@def] rec are_values (l : word list) : bool = match l with [] -> true | Word _ :: rest -> are_values rest | Odd :: _ -> false
let[@def] rec values_of (l : word list) : t option list = match l with Word v :: rest -> v :: values_of rest | _ -> []

(* {1 The values}  Those that are there, and those that are kept: a value at the limit is not. *)

let[@def] rec all_of (l : t option list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + all_of rest
let[@def] rec long_ (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + long_ rest
let[@def] rec known_values (l : t option list) : t list = match l with [] -> [] | Some v :: rest -> v :: known_values rest | None :: rest -> known_values rest
let[@def] is_kept (x : limit) (v : t) : bool = match x with Free -> true | Above double -> double < 2Z * v | Gone _ -> false
let[@def] rec kept_values (x : limit) (l : t list) : t list = match l with [] -> [] | v :: rest -> if is_kept x v then v :: kept_values x rest else kept_values x rest

(* {1 The figure}  A quotient, [over_] / [under]. [l] is not empty. *)

type exact = { over_ : t; under : t }
let[@def] rec total (l : t list) : t = match l with [] -> 0Z | v :: rest -> v + total rest
let[@def] rec largest (l : t list) : t = match l with [] -> 0Z | v :: rest -> (match rest with [] -> v | _ :: _ -> let w = largest rest in if v < w then w else v)
(* From small to large. *)
let[@def] rec insert (v : t) (l : t list) : t list = match l with [] -> [ v ] | w :: rest -> if v <= w then v :: l else w :: insert v rest
let[@def] rec in_order (l : t list) : t list = match l with [] -> [] | v :: rest -> insert v (in_order rest)
(* Number [n] of a list, the first is 1. *)
let[@def] rec number_in (l : t list) (n : t) : t = match l with [] -> 0Z | v :: rest -> if n <= 1Z then v else number_in rest (n - 1Z)
(* [s] are the [k] values in order. *)
let[@def] percentile (p : t) (k : t) (s : t list) : exact =
  let q = k * p / 100Z in
  if k * p mod 100Z = 0Z then
    (if p = 0Z then { over_ = number_in s 1Z; under = 1Z } else if p = 100Z then { over_ = number_in s k; under = 1Z } else { over_ = number_in s q + number_in s (q + 1Z); under = 2Z })
  else { over_ = number_in s (q + 1Z); under = 1Z }
(* [s] is [l] in order, and only looked at for a percentile. *)
let[@def] figure_of (what : t) (p : t) (l : t list) (s : t list) : exact =
  if what = 0Z then { over_ = total l; under = 1Z } else if what = 1Z then { over_ = long_ l; under = 1Z } else if what = 2Z then { over_ = total l; under = long_ l }
  else if what = 3Z then { over_ = largest l; under = 1Z } else percentile p (long_ l) s
let[@def] scaled (a : t) (b : t) (e : exact) : t = nearest (e.over_ * a) (e.under * b)

(* {1 The answer}  The figure, its reason, and how many images, values and kept values there are. *)

let[@def] reason_of (images : t) (known : t) (kept : t) : t = if images = 0Z then 1Z else if known = 0Z then 2Z else if kept = 0Z then 3Z else 0Z
let[@def] without (q : asked) (why : t) : t option = if (if why = 1Z then q.no_image else if why = 2Z then q.no_value else q.none_kept) = 1Z then Some 0Z else None
let[@def] sorted_for (q : asked) (l : t list) : t list = if q.what = 4Z then in_order l else []
let[@def] figure_put (q : asked) (images : t) (known : t) (l : t list) (s : t list) : t option list =
  match q.above with
  | Gone why -> [ None; Some why; None; None; None ]
  | Free | Above _ ->
    let kept = long_ l in let why = reason_of images known kept in
    [ (if why = 0Z then Some (scaled q.a q.b (figure_of q.what q.p l s)) else without q why); Some why; Some images; Some known; Some kept ]
let[@def] rec all_within (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_within low high rest

(* Reasons: 13 Size, 15 Value, 16 Percent, 17 Scale. *)
let[@def] is_limit (x : limit) : bool = match x with Above v -> from_to (-2_000_000_000Z) v 2_000_000_000Z | Free | Gone _ -> true
let[@def] figure_refusal (q : asked) (images : t) (known : t list) : t =
  if not (images <= 10_000Z) then 13Z
  else if not (all_within (-1_000_000_000Z) 1_000_000_000Z known && is_limit q.above) then 15Z
  else if q.what = 4Z && not (from_to 0Z q.p 100Z) then 16Z
  else if not (is_factor q.a && is_factor q.b) then 17Z
  else 0Z

(* The question that the words are, and its values. *)
type reading = { asked : asked; given : t option list }
let[@def] figure_read (l : word list) : reading option =
  match l with
  | _ :: Word (Some what) :: Word (Some p) :: Word (Some how) :: Word limit :: Word (Some why) :: Word (Some no_image) :: Word (Some no_value) :: Word (Some none_kept) :: Word (Some a) :: Word (Some b) :: Word (Some n) :: rest ->
    (match limit_of how limit why with
     | None -> None
     | Some above ->
       let asked = { what; p; above; no_image; no_value; none_kept; a; b } in let given = values_of rest in
       if is_asked asked && are_values rest && all_of given = n then Some { asked; given } else None)
  | _ -> None
let[@def] figure_reply (l : word list) : t option list =
  match figure_read l with
  | None -> refuse 2Z
  | Some { asked = q; given } ->
    let known = known_values given in let images = all_of given in let why = figure_refusal q images known in
    if why <> 0Z then refuse why else let kept = kept_values q.above known in Some 0Z :: figure_put q images (long_ known) kept (sorted_for q kept)
