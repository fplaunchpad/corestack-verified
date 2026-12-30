(* Section 2 of rule_7.md with the method [gamma] a second time: what is right for a question. A total is taken from native/image_scores in its second form, which
   looks for each day of a window in the list. The index and reason 5 are said by [is_answer] of bounds_spec.ml, and lean/Asked.lean says what that means. [a] are the
   values of an answer: 0, the score, the reason, and two numbers of years. *)
open Bigint
open Asked_spec
open Plain_rain

(* The totals of the past windows, in their order. *)
let[@def] rec past_rains (r : rain_asked) (l : window list) : t list = match l with [] -> [] | w :: rest -> rain_in_all r w :: past_rains r rest
(* Each of these windows is dry or has the total [p], and so no two wet ones differ. *)
let[@def] rec dry_or_like (r : rain_asked) (l : window list) (p : t) : bool = match l with [] -> true | w :: rest -> (rain_in_all r w = 0Z || rain_in_all r w = p) && dry_or_like r rest p
let[@def] rec wet_alike (r : rain_asked) (l : window list) : bool = match l with [] -> true | w :: rest -> (rain_in_all r w = 0Z || dry_or_like r rest (rain_in_all r w)) && wet_alike r rest
(* The reasons that need no bounds, the first that holds, or 0. *)
let[@def] reason_known (r : rain_asked) : t =
  if is_unknown r r.season then 1Z else if unknown_past r r.past then 2Z else if wet_years r r.past < r.least_years then 3Z else if wet_alike r r.past then 4Z else 0Z
(* [k] is right for the score, or M, and [why] for the reason. *)
let[@def] is_told (r : rain_asked) (k : t option) (why : t) : bool =
  let y = reason_known r in
  if y <> 0Z then why = y && (match k with Some _ -> false | None -> true)
  else match k with
    | Some k -> why = 0Z && Bounds_spec.is_answer r.rain_scale.a r.rain_scale.b (rain_in_all r r.season) (past_rains r r.past) k 0Z
    | None -> why = 5Z && Bounds_spec.is_answer r.rain_scale.a r.rain_scale.b (rain_in_all r r.season) (past_rains r r.past) 0Z 5Z
let[@def] says_score (r : rain_asked) (a : t option list) : bool =
  match a with [ _; k; Some why; Some known; Some wet_ ] -> is_told r k why && known = known_years r r.past && wet_ = wet_years r r.past | _ -> false
