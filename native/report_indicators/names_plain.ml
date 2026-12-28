(* Section 5 a second time, with nothing of the definition. A letter is given by its place in the alphabet. A text is compared with a name from its first sign to
   its last, without a cleaned text in between. *)
open Bigint
open Plain

(* {1 Words}  Each in front of what follows it. A small letter is 96 and its place, a capital 32 less. *)

let[@def transparent] small (n : t) : t = 96Z + n
let[@def] capital (l : t list) : t list = match l with [] -> [] | c :: rest -> c - 32Z :: rest
let[@def] accessed_ (rest : t list) : t list = small 1Z :: small 3Z :: small 3Z :: small 5Z :: small 19Z :: small 19Z :: small 5Z :: small 4Z :: rest
let[@def] alluvial_ (rest : t list) : t list = small 1Z :: small 12Z :: small 12Z :: small 21Z :: small 22Z :: small 9Z :: small 1Z :: small 12Z :: rest
let[@def] alluvium_ (rest : t list) : t list = small 1Z :: small 12Z :: small 12Z :: small 21Z :: small 22Z :: small 9Z :: small 21Z :: small 13Z :: rest
let[@def] and_ (rest : t list) : t list = small 1Z :: small 14Z :: small 4Z :: rest
let[@def] assessed_ (rest : t list) : t list = small 1Z :: small 19Z :: small 19Z :: small 5Z :: small 19Z :: small 19Z :: small 5Z :: small 4Z :: rest
let[@def] broad_ (rest : t list) : t list = small 2Z :: small 18Z :: small 15Z :: small 1Z :: small 4Z :: rest
let[@def] clay_ (rest : t list) : t list = small 3Z :: small 12Z :: small 1Z :: small 25Z :: rest
let[@def] critical_ (rest : t list) : t list = small 3Z :: small 18Z :: small 9Z :: small 20Z :: small 9Z :: small 3Z :: small 1Z :: small 12Z :: rest
let[@def] data_ (rest : t list) : t list = small 4Z :: small 1Z :: small 20Z :: small 1Z :: rest
let[@def] drained_ (rest : t list) : t list = small 4Z :: small 18Z :: small 1Z :: small 9Z :: small 14Z :: small 5Z :: small 4Z :: rest
let[@def] excessively_ (rest : t list) : t list = small 5Z :: small 24Z :: small 3Z :: small 5Z :: small 19Z :: small 19Z :: small 9Z :: small 22Z :: small 5Z :: small 12Z :: small 25Z :: rest
let[@def] exploited_ (rest : t list) : t list = small 5Z :: small 24Z :: small 16Z :: small 12Z :: small 15Z :: small 9Z :: small 20Z :: small 5Z :: small 4Z :: rest
let[@def] hard_ (rest : t list) : t list = small 8Z :: small 1Z :: small 18Z :: small 4Z :: rest
let[@def] heavy_ (rest : t list) : t list = small 8Z :: small 5Z :: small 1Z :: small 22Z :: small 25Z :: rest
let[@def] hills_ (rest : t list) : t list = small 8Z :: small 9Z :: small 12Z :: small 12Z :: small 19Z :: rest
let[@def] hilly_ (rest : t list) : t list = small 8Z :: small 9Z :: small 12Z :: small 12Z :: small 25Z :: rest
let[@def] imperfectly_ (rest : t list) : t list = small 9Z :: small 13Z :: small 16Z :: small 5Z :: small 18Z :: small 6Z :: small 5Z :: small 3Z :: small 20Z :: small 12Z :: small 25Z :: rest
let[@def] loam_ (rest : t list) : t list = small 12Z :: small 15Z :: small 1Z :: small 13Z :: rest
let[@def] loamy_ (rest : t list) : t list = small 12Z :: small 15Z :: small 1Z :: small 13Z :: small 25Z :: rest
let[@def] moderately_ (rest : t list) : t list = small 13Z :: small 15Z :: small 4Z :: small 5Z :: small 18Z :: small 1Z :: small 20Z :: small 5Z :: small 12Z :: small 25Z :: rest
let[@def] mostly_ (rest : t list) : t list = small 13Z :: small 15Z :: small 19Z :: small 20Z :: small 12Z :: small 25Z :: rest
let[@def] no_ (rest : t list) : t list = small 14Z :: small 15Z :: rest
let[@def] not_ (rest : t list) : t list = small 14Z :: small 15Z :: small 20Z :: rest
let[@def] over_ (rest : t list) : t list = small 15Z :: small 22Z :: small 5Z :: small 18Z :: rest
let[@def] plains_ (rest : t list) : t list = small 16Z :: small 12Z :: small 1Z :: small 9Z :: small 14Z :: small 19Z :: rest
let[@def] poorly_ (rest : t list) : t list = small 16Z :: small 15Z :: small 15Z :: small 18Z :: small 12Z :: small 25Z :: rest
let[@def] rock_ (rest : t list) : t list = small 18Z :: small 15Z :: small 3Z :: small 11Z :: rest
let[@def] safe_ (rest : t list) : t list = small 19Z :: small 1Z :: small 6Z :: small 5Z :: rest
let[@def] sand_ (rest : t list) : t list = small 19Z :: small 1Z :: small 14Z :: small 4Z :: rest
let[@def] sandy_ (rest : t list) : t list = small 19Z :: small 1Z :: small 14Z :: small 4Z :: small 25Z :: rest
let[@def] semi_ (rest : t list) : t list = small 19Z :: small 5Z :: small 13Z :: small 9Z :: rest
let[@def] silt_ (rest : t list) : t list = small 19Z :: small 9Z :: small 12Z :: small 20Z :: rest
let[@def] silty_ (rest : t list) : t list = small 19Z :: small 9Z :: small 12Z :: small 20Z :: small 25Z :: rest
let[@def] slopes_ (rest : t list) : t list = small 19Z :: small 12Z :: small 15Z :: small 16Z :: small 5Z :: small 19Z :: rest
let[@def] sloppy_ (rest : t list) : t list = small 19Z :: small 12Z :: small 15Z :: small 16Z :: small 16Z :: small 25Z :: rest
let[@def] somewhat_ (rest : t list) : t list = small 19Z :: small 15Z :: small 13Z :: small 5Z :: small 23Z :: small 8Z :: small 1Z :: small 20Z :: rest
let[@def] valleys_ (rest : t list) : t list = small 22Z :: small 1Z :: small 12Z :: small 12Z :: small 5Z :: small 25Z :: small 19Z :: rest
let[@def] very_ (rest : t list) : t list = small 22Z :: small 5Z :: small 18Z :: small 25Z :: rest
let[@def] well_ (rest : t list) : t list = small 23Z :: small 5Z :: small 12Z :: small 12Z :: rest

(* {1 A text that stands from place [i] up to and without [stop]} *)

let[@def] is_gap (c : t) : bool = c = 32Z || c = 45Z || c = 95Z || c = 13Z || (9Z <= c && c <= 10Z)
(* The sign is this one of the name, or its capital. *)
let[@def] is_sign (c : t) (d : t) : bool = if 65Z <= c && c <= 90Z then c - 65Z = d - 97Z else c = d
(* [state]: 0 before the first sign of the name, 1 behind a sign, 2 in a gap behind a sign. A gap stands for one space of the name, and at the ends for nothing. *)
let[@def] rec fits (l : t option list) (i : t) (stop : t) (name : t list) (state : t) : bool =
  if stop <= i then (match name with [] -> true | _ -> false)
  else
    let c = number_at l i in
    if is_gap c then fits l (i + 1Z) stop name (if state = 0Z then 0Z else 2Z)
    else
      match name with
      | [] -> false
      | d :: rest -> if state = 2Z then (d = 32Z && (match rest with [] -> false | e :: rest -> is_sign c e && fits l (i + 1Z) stop rest 1Z)) else is_sign c d && fits l (i + 1Z) stop rest 1Z
[@@decreases if i < stop then stop - i else 0Z]

(* {1 The tables} *)

(* The text of the line [5 table n signs]. *)
let[@def] reads_as (l : t option list) (name : t list) : bool = fits l 3Z (amount l) name 0Z
let[@def] aquifer_code (l : t option list) : t =
  if reads_as l (hard_ (32Z :: rock_ [])) then 0Z
  else if reads_as l (alluvium_ []) || reads_as l (alluvial_ []) then 1Z
  else -1Z
let[@def] groundwater_code (l : t option list) : t =
  if reads_as l (safe_ []) then 0Z
  else if reads_as l (semi_ (32Z :: critical_ [])) then 1Z
  else if reads_as l (critical_ []) then 2Z
  else if reads_as l (over_ (32Z :: exploited_ [])) then 3Z
  else if reads_as l (not_ (32Z :: assessed_ [])) || reads_as l (not_ (32Z :: accessed_ [])) then 4Z
  else -1Z
let[@def] drainage_code (l : t option list) : t =
  if reads_as l (excessively_ (32Z :: drained_ [])) || reads_as l (somewhat_ (32Z :: excessively_ (32Z :: drained_ []))) then 0Z
  else if reads_as l (well_ (32Z :: drained_ [])) || reads_as l (moderately_ (32Z :: well_ (32Z :: drained_ []))) then 1Z
  else if reads_as l (poorly_ (32Z :: drained_ [])) || reads_as l (very_ (32Z :: poorly_ (32Z :: drained_ []))) then 2Z
  else if reads_as l (imperfectly_ (32Z :: drained_ [])) then 3Z
  else -1Z
let[@def] texture_code (l : t option list) : t =
  if reads_as l (sand_ []) || reads_as l (loamy_ (32Z :: sand_ [])) || reads_as l (sandy_ (32Z :: loam_ [])) then 0Z
  else if reads_as l (silt_ []) || reads_as l (silt_ (32Z :: loam_ [])) || reads_as l (loam_ []) then 1Z
  else if reads_as l (sandy_ (32Z :: clay_ (32Z :: loam_ []))) || reads_as l (silty_ (32Z :: clay_ (32Z :: loam_ []))) || reads_as l (clay_ (32Z :: loam_ [])) then 2Z
  else if reads_as l (clay_ (32Z :: 40Z :: heavy_ (41Z :: []))) || reads_as l (silty_ (32Z :: clay_ [])) || reads_as l (clay_ []) || reads_as l (sandy_ (32Z :: clay_ [])) then 3Z
  else -1Z
(* The code, or a reason: 4 for a text without a sign or for no data, 6 for a name that is not in the table. *)
let[@def] name_says (l : t option list) (a : t list) : bool =
  let table = number_at l 1Z in
  let code = if table = 1Z then aquifer_code l else if table = 2Z then groundwater_code l else if table = 3Z then drainage_code l else texture_code l in
  let reason = if reads_as l [] || reads_as l (no_ (32Z :: data_ [])) then 4Z else if code < 0Z then 6Z else 0Z in
  size a = 3Z && is_figure a 1Z reason code

(* {1 Landforms}  [51 code]: the reason, how many signs, and the signs. *)

let[@def] landform_says (l : t option list) (a : t list) : bool @ ghost = ghost_ (
  let code = number_at l 1Z in
  if code = 0Z then a === 0Z :: 0Z :: 22Z :: capital (broad_ (32Z :: capital (sloppy_ (32Z :: and_ (32Z :: capital (hilly_ []))))))
  else if code = 1Z then a === 0Z :: 0Z :: 13Z :: capital (mostly_ (32Z :: capital (plains_ [])))
  else if code = 2Z then a === 0Z :: 0Z :: 24Z :: capital (mostly_ (32Z :: capital (hills_ (32Z :: and_ (32Z :: capital (valleys_ []))))))
  else if code = 3Z then a === 0Z :: 0Z :: 23Z :: capital (broad_ (32Z :: capital (plains_ (32Z :: and_ (32Z :: capital (slopes_ []))))))
  else if code = gone () then a === [ 0Z; 4Z; gone () ]
  else a === [ 0Z; 6Z; gone () ])

(* {1 The whole answer} *)

(* [a] are the numbers of the answer to an accepted line. *)
let[@def] answer_says (l : t option list) (a : t list) : bool @ ghost = ghost_ (
  let kind = number_at l 0Z in
  out a 0Z = 0Z
  && (if kind = 5Z then name_says l a else if kind = 51Z then landform_says l a else if kind = 21Z then reads_say l (3Z + number_at l 1Z) a 1Z
      else if kind = 22Z then writes_say l 4Z a 1Z else blocks_say l 0Z a 1Z))
