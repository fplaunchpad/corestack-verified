(* Section 5: each number once, its level, and the figures of the marked villages, by the places of the rows. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

let rec (keys_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 1Z 0Z xs}) : {u : unit | nums_at l p (keys_of xs) && length (keys_of xs) = how_many xs} =
  first_line l p 1Z 0Z xs; keys_of_def xs; nums_at_def l p (keys_of xs); length_def (keys_of xs); match xs with [] -> () | x :: r -> one_number l p x; keys_are l (p + 1Z) r

(* The census stands behind the rows. *)
let[@def] has_census (l : word list) (layer : layer) : bool @ ghost = ghost_ (layer_stands l (second l) 4Z 0Z layer)
let (village_is @ total) (l : word list) (layer : {x : layer | has_census l x}) (i : t) :
    {u : unit | let x = village (number_at l 1Z) (number_at l 2Z) layer (number_at l i) in let v = census l i in x.number = number_at l i && x.level.why = why_level l i && x.level.v = (if x.level.why = 0Z then level_at l i else gone ())
      && (why_level l i <> 0Z || (x.p.v = seen v 1Z && x.a.v = seen v 2Z && x.b.v = seen v 3Z)) && 0Z <= level_at l i} =
  let v = census l i in let la = number_at l 1Z in let lb = number_at l 2Z in let k = number_at l i in census_def l i; has_census_def l layer; kept_at_def v layer; cell_told v layer 1Z; cell_told v layer 2Z; cell_told v layer 3Z;
  let p = cell layer k 1Z in let a = cell layer k 2Z in let b = cell layer k 3Z in is_cell_def v 1Z p; is_cell_def v 2Z a; is_cell_def v 3Z b;
  village_def la lb layer k; level_of_def la lb p a b; first_missing_def [ p; a; b ]; first_missing_def [ a; b ]; first_missing_def [ b ]; first_missing_def []; let why = first_missing [ p; a; b ] in missing_def why; missing_def 5Z;
  let x = one_if (10_000Z * a.v > la * p.v) + one_if (10_000Z * b.v > lb * p.v) in known_def x; one_if_def (10_000Z * a.v > la * p.v); one_if_def (10_000Z * b.v > lb * p.v); why_level_def l i; level_at_def l i;
  is_above_def la (seen v 2Z) (seen v 1Z); is_above_def lb (seen v 3Z) (seen v 1Z)

(* The village at place [i] in the figures. *)
let (brings_is @ total) (l : word list) (layer : {x : layer | has_census l x}) (i : {i : t | is_new l i}) (what : {w : t | 0Z <= w && w <= 4Z}) (need : {n : t | n = number_at l 3Z && 0Z <= n && n <= 1Z}) :
    {u : unit | let x = village (number_at l 1Z) (number_at l 2Z) layer (number_at l i) in brings l what i = (if is_marked need x then people what x else 0Z) && brings l 5Z i = one_if (x.level.why = 0Z) && brings l 6Z i = 1Z} =
  let x = village (number_at l 1Z) (number_at l 2Z) layer (number_at l i) in village_is l layer i; brings_def l what i; brings_def l 5Z i; brings_def l 6Z i; is_marked_def need x; people_def what x; one_if_def (x.level.why = 0Z); level_at_def l i

(* What the numbers in front say of a number: [seen] are those of the places in front of [i]. *)
let[@def] same_seen (l : word list) (i : t) (seen : t list) (v : t) : bool = v < 1Z || (if is_in v seen then not (none_before l v i) else none_before l v i)
let rec (villages_told @ total) (l : word list) (layer : {x : layer | has_census l x}) (i : {i : t | 8Z <= i}) (rs : {r : t list | nums_at l i r}) (seen : t list) (know : (v : t) -> {u : unit | same_seen l i seen v})
    (what : {w : t | 0Z <= w && w <= 4Z}) (need : {n : t | n = number_at l 3Z && 0Z <= n && n <= 1Z}) :
    {u : unit | let vs = villages (number_at l 1Z) (number_at l 2Z) layer (once seen rs) in let c = levels vs in let stop = i + length rs in
      count c = brought l 6Z i stop && knowns c = brought l 5Z i stop && first_missing c = first_gap l i stop && marked need what vs = brought l what i stop && without_number rs = no_number l i stop} =
  let la = number_at l 1Z in let lb = number_at l 2Z in let vs = villages la lb layer (once seen rs) in let c = levels vs in let stop = i + length rs in
  nums_at_def l i rs; length_def rs; length_up rs; once_def seen rs; villages_def la lb layer (once seen rs); levels_def vs; count_def c; knowns_def c; first_missing_def c; marked_def need what vs; without_number_def rs;
  brought_def l 6Z i stop; brought_def l 5Z i stop; brought_def l what i stop; first_gap_def l i stop; no_number_def l i stop; brings_def l 6Z i; brings_def l 5Z i; brings_def l what i; is_new_def l i;
  match rs with
  | [] -> ()
  | v :: r ->
    length_up r; know v; same_seen_def l i seen v; one_if_def (v < 1Z);
    let fresh = not (v < 1Z || is_in v seen) in let next = if fresh then v :: seen else seen in
    (if fresh then begin brings_is l layer i what need; village_is l layer i end else ());
    villages_told l layer (i + 1Z) r next (fun w -> know w; same_seen_def l i seen w; same_seen_def l (i + 1Z) next w; none_before_def l w (i + 1Z); is_in_def w (v :: seen)) what need

let rec (levels_told @ total) (l : word list) (layer : {x : layer | has_census l x}) (i : {i : t | 8Z <= i}) (rs : {r : t list | nums_at l i r}) (seen : t list) (know : (v : t) -> {u : unit | same_seen l i seen v})
    (a : t list) (o : {o : t | is_tail a o (each_level (villages (number_at l 1Z) (number_at l 2Z) layer (once seen rs)))}) : {u : unit | levels_say l i (i + length rs) a o} =
  let la = number_at l 1Z in let lb = number_at l 2Z in let vs = villages la lb layer (once seen rs) in let stop = i + length rs in
  nums_at_def l i rs; length_def rs; length_up rs; once_def seen rs; villages_def la lb layer (once seen rs); each_level_def vs; levels_say_def l i stop a o; is_new_def l i; is_tail_def a o [];
  match rs with
  | [] -> ()
  | v :: r ->
    length_up r; know v; same_seen_def l i seen v;
    let fresh = not (v < 1Z || is_in v seen) in let next = if fresh then v :: seen else seen in
    let know2 (w : t) : {u : unit | same_seen l (i + 1Z) next w} = know w; same_seen_def l i seen w; same_seen_def l (i + 1Z) next w; none_before_def l w (i + 1Z); is_in_def w (v :: seen) in
    if fresh then begin
      let x = village la lb layer v in village_is l layer i; let more = each_level (villages la lb layer (once (v :: seen) r)) in
      one_told a o x.number (put x.level more); figure_told a (o + 1Z) x.level more (why_level l i) (level_at l i); levels_told l layer (i + 1Z) r next (fun w -> know2 w) a (o + 3Z) end
    else levels_told l layer (i + 1Z) r next (fun w -> know2 w) a o

let (groups_told @ total) (l : word list) (layer : {x : layer | has_census l x}) (rows : {r : t list | nums_at l 8Z r && number_at l 7Z = length r && 0Z <= number_at l 3Z && number_at l 3Z <= 1Z})
    (a : t list) (o : {o : t | o = 1Z && is_tail a o (groups_answer (number_at l 3Z) (number_at l 4Z) rows (villages (number_at l 1Z) (number_at l 2Z) layer (once [] rows)))}) : {u : unit | villages_say l a} =
  let need = number_at l 3Z in let gaps = number_at l 4Z in let vs = villages (number_at l 1Z) (number_at l 2Z) layer (once [] rows) in let c = levels vs in let why = gap_reason gaps c in
  let know (v : t) : {u : unit | same_seen l 8Z [] v} = same_seen_def l 8Z [] v; none_before_def l v 8Z; is_in_def v [] in
  groups_answer_def need gaps rows vs; villages_say_def l a; gaps_are gaps c;
  let sum (w : {w : t | 0Z <= w && w <= 4Z}) : {u : unit | marked need w vs = brought l w 8Z (8Z + length rows)} = villages_told l layer 8Z rows [] (fun v -> know v) w need in
  villages_told l layer 8Z rows [] (fun v -> know v) 0Z need; sum 0Z; sum 1Z; sum 2Z; sum 3Z; sum 4Z;
  over_is why (marked need 0Z vs); over_is why (marked need 1Z vs); over_is why (marked need 2Z vs); over_is why (marked need 3Z vs); over_is why (marked need 4Z vs);
  let rest = each_level vs in let r7 = count c :: rest in let r6 = knowns c :: r7 in let r5 = put (over why (marked need 4Z vs)) r6 in let r4 = put (over why (marked need 3Z vs)) r5 in let r3 = put (over why (marked need 2Z vs)) r4 in let r2 = put (over why (marked need 1Z vs)) r3 in let r1 = put (over why (marked need 0Z vs)) r2 in
  one_told a 1Z (without_number rows) r1; figure_told a 2Z (over why (marked need 0Z vs)) r2 why (marked need 0Z vs); figure_told a 4Z (over why (marked need 1Z vs)) r3 why (marked need 1Z vs); figure_told a 6Z (over why (marked need 2Z vs)) r4 why (marked need 2Z vs); figure_told a 8Z (over why (marked need 3Z vs)) r5 why (marked need 3Z vs);
  figure_told a 10Z (over why (marked need 4Z vs)) r6 why (marked need 4Z vs); one_told a 12Z (knowns c) r7; one_told a 13Z (count c) rest; levels_told l layer 8Z rows [] (fun v -> know v) a 14Z
