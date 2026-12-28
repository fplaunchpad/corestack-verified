(* Sections 3 to 6 of the rule a second time, about the numbers of a file by their places alone and about the fields of the answer. Nothing of the
   definition is used here but the byte at a place, and the type of a field. The laws join the two. *)
open Number_spec
open Pixel_spec

(* {1 The numbers of a file}  From the last of the eight bytes, which has the sign, to the first, and without a bound. *)

let[@def] longer (v : Bigint.t) (low : int) : Bigint.t = Bigint.add (Bigint.mul 256Z v) (Bigint.of_int low)
let[@def] whole (b : bytes) (k : int) : Bigint.t =
  let i = 8 * k in let top = at b (i + 7) in
  longer (longer (longer (longer (longer (longer (longer (Bigint.of_int (if top <= 127 then top else top - 256)) (at b (i + 6))) (at b (i + 5))) (at b (i + 4))) (at b (i + 3))) (at b (i + 2))) (at b (i + 1))) (at b i)
let[@def] as_int (v : Bigint.t) : int = match Bigint.to_int_opt v with Some n -> n | None -> 0
let[@def transparent] within (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) = Bigint.( <= ) low v && Bigint.( <= ) v high

(* {1 Where each map stands}  Number 0 says which question it is. The sizes of the maps stand behind the choices, and then the maps up to the end. *)

let[@def] asks (b : bytes) (n : Bigint.t) : bool = 1 <= count b && Bigint.equal (whole b 0) n
let[@def] choices (b : bytes) : int = if asks b 1Z then 2 else if asks b 2Z then 3 else if asks b 3Z then 2 else if asks b 5Z then 1 else 0
let[@def] how_many (b : bytes) : int = if asks b 3Z then 12 else if asks b 4Z then 5 else if asks b 5Z then 22 else 1
let[@def] has_weights (b : bytes) : bool = not (asks b 3Z || asks b 4Z)
let[@def] size_at (b : bytes) (k : int) : Bigint.t = whole b (1 + choices b + k)
(* How many numbers the maps from [k] on have. *)
let[@def] rec behind (b : bytes) (k : int) : Bigint.t =
  if 0 <= k && k < how_many b then Bigint.add (behind b (k + 1)) (if has_weights b then Bigint.add (size_at b k) (size_at b k) else size_at b k) else 0Z
[@@decreases let k : int = k in let n : int = how_many b in if 0 <= k && k < n then n - k else 0]
(* The number of the file with which map [k] begins, counted from the end. *)
let[@def] begins (b : bytes) (k : int) : int = as_int (Bigint.sub (Bigint.of_int (count b)) (behind b k))
let[@def] pixels (b : bytes) (k : int) : int = as_int (size_at b k)
(* Pixel [i] of map [k]. *)
let[@def] value_at (b : bytes) (k : int) (i : int) : Bigint.t = whole b (begins b k + i)
let[@def] weight_at (b : bytes) (k : int) (i : int) : Bigint.t = if has_weights b then whole b (begins b k + pixels b k + i) else 1Z

(* {1 Which pixels count} *)

let[@def] no_value (u : unit) : Bigint.t = -1_000_000_000_000_000_000Z
let[@def] flat_mark (u : unit) : Bigint.t = 1_000_000_000_000_000_000Z
(* The table of the classes of map [k], a number of names_plain.ml, and 0 for a map of values. *)
let[@def] table_at (b : bytes) (k : int) : int =
  if asks b 2Z then as_int (whole b 2)
  else if asks b 3Z then (if k = 8 then 1 else if k = 9 then 2 else if k = 10 then 3 else if k = 11 then 4 + as_int (whole b 1) else 0)
  else if asks b 5Z then (if k = 14 then 1 else if k = 15 then 2 else if k = 17 then 3 else if k = 16 then 4 + as_int (whole b 1) else if k = 18 then 7 else 0)
  else 0
let[@def] zero_counts (b : bytes) (k : int) : bool =
  if asks b 1Z || asks b 2Z then Bigint.equal (whole b 1) 0Z
  else if asks b 3Z then k = 11 && Bigint.equal (whole b 1) 0Z
  else if asks b 5Z then k < 6 || 18 <= k || (k = 16 && Bigint.equal (whole b 1) 0Z)
  else true
(* Only codes of the table take part. *)
let[@def] only_listed (b : bytes) : bool = if asks b 2Z then Bigint.equal (whole b 3) 0Z else if asks b 3Z then Bigint.equal (whole b 2) 0Z else true
let[@def] counts (b : bytes) (k : int) (i : int) : bool =
  let v = value_at b k i in
  not (Bigint.equal v (no_value ())) && (zero_counts b k || not (Bigint.equal v 0Z)) && (table_at b k = 0 || not (only_listed b) || Names_plain.has_code (table_at b k) v)

(* {1 Sums over the first [i] pixels}  Of those that count: how many they are, their weights, weight times value, how many are below [v] or at most
   [v], and the weights of those with the value [v]. [Everything] has the weights of all. *)

type part = Tally | Everything | Counted | Product | Below of Bigint.t | Up_to of Bigint.t | With of Bigint.t
let[@def] adds (b : bytes) (k : int) (p : part) (i : int) : Bigint.t =
  let v = value_at b k i in let w = weight_at b k i in
  match p with
  | Everything -> w
  | _ -> if not (counts b k i) then 0Z else
    (match p with
     | Tally -> 1Z | Everything -> w | Counted -> w | Product -> Bigint.mul v w
     | Below u -> if Bigint.( < ) v u then 1Z else 0Z | Up_to u -> if Bigint.( <= ) v u then 1Z else 0Z | With u -> if Bigint.equal v u then w else 0Z)
let[@def] rec total (b : bytes) (k : int) (p : part) (i : int) : Bigint.t = if 0 < i then Bigint.add (total b k p (i - 1)) (adds b k p (i - 1)) else 0Z
[@@decreases let i : int = i in if 0 < i then i else 0]
let[@def] of_map (b : bytes) (k : int) (p : part) : Bigint.t = total b k p (pixels b k)

(* {1 Single figures} *)

(* a / b - 1/2 < m <= a / b + 1/2. *)
let[@def] is_nearest (a : Bigint.t) (b : Bigint.t) (m : Bigint.t) : bool =
  let twice = Bigint.mul 2Z (Bigint.mul b m) in Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))
let[@def] rounded (f : field) (a : Bigint.t) (b : Bigint.t) : bool = match f with Number m -> is_nearest a b m | _ -> false
let[@def] is_nothing (f : field) : bool = match f with Nothing -> true | _ -> false
let[@def] is_number (f : field) (v : Bigint.t) : bool = match f with Number m -> Bigint.equal m v | _ -> false

let[@def] share_says (b : bytes) (k : int) (f : field) : bool =
  if pixels b k = 0 then is_nothing f else rounded f (Bigint.mul (of_map b k Counted) 1_000_000Z) (of_map b k Everything)
(* The sum has millionths. In ten-thousandths it is a hundredth of that. *)
let[@def] mean_says (b : bytes) (k : int) (f : field) : bool =
  if Bigint.equal (of_map b k Tally) 0Z then is_nothing f else rounded f (of_map b k Product) (Bigint.mul (of_map b k Counted) 100Z)

(* The smallest value among the first [i] pixels that has more than [q] values at or below it: with 0 the smallest, and with [q] number [q] of the
   values in growing order. *)
let[@def] rec ranked (b : bytes) (k : int) (q : Bigint.t) (i : int) : Bigint.t option =
  if 0 < i then begin
    let before = ranked b k q (i - 1) in let v = value_at b k (i - 1) in
    if counts b k (i - 1) && Bigint.( < ) q (of_map b k (Up_to v)) then (match before with None -> Some v | Some u -> if Bigint.( <= ) u v then before else Some v) else before end
  else None
[@@decreases let i : int = i in if 0 < i then i else 0]
let[@def] smallest_says (b : bytes) (k : int) (unit_ : Bigint.t) (f : field) : bool = match ranked b k 0Z (pixels b k) with None -> is_nothing f | Some v -> rounded f v unit_
(* The place p (m - 1) / 100 is [q], and [r] hundredths of the way to the next one. *)
let[@def] percent_says (b : bytes) (k : int) (p : Bigint.t) (f : field) : bool =
  let m = of_map b k Tally in
  if Bigint.equal m 0Z then is_nothing f
  else begin
    let place = Bigint.mul p (Bigint.sub m 1Z) in let q = Bigint.div place 100Z in let r = Bigint.sub place (Bigint.mul 100Z q) in
    match ranked b k q (pixels b k), ranked b k (if Bigint.equal r 0Z then q else Bigint.add q 1Z) (pixels b k) with
    | Some v, Some w -> rounded f (Bigint.add (Bigint.mul (Bigint.sub 100Z r) v) (Bigint.mul r w)) 10_000Z
    | _ -> false end

(* {1 The most frequent class}  Among the first [i] pixels the code with the largest weight in the whole map, and among equals the lowest one. *)

let[@def] rec leading (b : bytes) (k : int) (i : int) : Bigint.t option =
  if 0 < i then begin
    let before = leading b k (i - 1) in let v = value_at b k (i - 1) in
    if not (counts b k (i - 1)) then before
    else match before with
      | None -> Some v
      | Some u -> let x = of_map b k (With u) in let y = of_map b k (With v) in if Bigint.( < ) x y || (Bigint.equal x y && Bigint.( < ) v u) then Some v else before end
  else None
[@@decreases let i : int = i in if 0 < i then i else 0]
(* The code, the name or the number of mm per m of the class. *)
type spoken = As_code | As_name | As_water
let[@def] class_says (b : bytes) (k : int) (how : spoken) (f : field) : bool =
  match leading b k (pixels b k) with
  | None -> is_nothing f
  | Some c ->
    if not (Names_plain.has_code (table_at b k) c) then is_nothing f
    else match how with As_code -> is_number f c | As_water -> is_number f (Names_plain.water_of c) | As_name -> (match f with Word w -> Names_plain.same_text w (Names_plain.code_name (table_at b k) c) | _ -> false)
(* Some of the first [i] pixels is flat. *)
let[@def] rec some_flat (b : bytes) (k : int) (i : int) : bool = 0 < i && (Bigint.equal (value_at b k (i - 1)) (flat_mark ()) || some_flat b k (i - 1))
[@@decreases let i : int = i in if 0 < i then i else 0]
let[@def] way_says (b : bytes) (k : int) (f : field) : bool =
  match leading b k (pixels b k) with
  | Some c -> is_number f c
  | None -> if some_flat b k (pixels b k) then (match f with Word w -> Names_plain.same_text w (Names_plain.flat_word ()) | _ -> false) else is_nothing f

(* {1 All fields}  Behind the 0 at the front. What is left of the list behind the fields of map [k], and [None] when one of them is wrong. *)

let[@def] rec percents_say (b : bytes) (k : int) (l : Bigint.t list) (a : field list) : field list option =
  match l with [] -> Some a | p :: l -> (match a with [] -> None | f :: a -> if percent_says b k p f then percents_say b k l a else None)
let[@def] map_says (b : bytes) (k : int) (a : field list) : field list option =
  if asks b 1Z then
    (match a with
     | n :: s :: m :: v :: p :: rest ->
       if is_number n (of_map b k Tally) && share_says b k s && mean_says b k m && smallest_says b k 1Z v && percent_says b k (Bigint.div (whole b 2) 1_000_000Z) p then Some rest else None
     | _ -> None)
  else if asks b 4Z then
    (match a with
     | n :: s :: m :: rest -> if is_number n (of_map b k Tally) && share_says b k s && mean_says b k m then percents_say b k [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ] rest else None
     | _ -> None)
  else match a with
    | [] -> None
    | f :: rest ->
      if asks b 2Z then (if class_says b k As_code f then Some rest else None)
      else if table_at b k = 7 then (if way_says b k f then Some rest else None)
      else if table_at b k = 3 then (if class_says b k As_water f then Some rest else None)
      else if table_at b k <> 0 then (if class_says b k As_name f then Some rest else None)
      else if asks b 3Z then (if mean_says b k f then Some rest else None)
      else if 18 < k then (if smallest_says b k 1_000Z f then Some rest else None)
      else (match rest with [] -> None | s :: rest -> if mean_says b k f && share_says b k s then Some rest else None)
let[@def] rec maps_say (b : bytes) (k : int) (a : field list) : bool =
  if 0 <= k && k < how_many b then (match map_says b k a with Some rest -> maps_say b (k + 1) rest | None -> false) else (match a with [] -> true | _ -> false)
[@@decreases let k : int = k in let n : int = how_many b in if 0 <= k && k < n then n - k else 0]

(* {1 Why a file is refused}  Each reason alone. *)

(* Some of the first [k] maps has fewer than 0 pixels, or more than 10^9. *)
let[@def] rec some_negative (b : bytes) (k : int) : bool = 0 < k && (Bigint.( < ) (size_at b (k - 1)) 0Z || some_negative b (k - 1))
[@@decreases let k : int = k in if 0 < k then k else 0]
let[@def] rec some_large (b : bytes) (k : int) : bool = 0 < k && (Bigint.( < ) 1_000_000_000Z (size_at b (k - 1)) || some_large b (k - 1))
[@@decreases let k : int = k in if 0 < k then k else 0]
(* A choice of the question is not in its range. *)
let[@def] bad_choice (b : bytes) : bool =
  if asks b 1Z then not (within 0Z (whole b 1) 1Z)
  else if asks b 2Z then not (within 0Z (whole b 1) 1Z) || not (within 1Z (whole b 2) 6Z) || not (within 0Z (whole b 3) 1Z)
  else if asks b 3Z then not (within 0Z (whole b 1) 2Z) || not (within 0Z (whole b 2) 1Z)
  else asks b 5Z && not (within 0Z (whole b 1) 2Z)
let[@def] unread (b : bytes) : bool = count b < 1 || not (within 1Z (whole b 0) 5Z) || count b < 1 + choices b + how_many b || bad_choice b || some_negative b (how_many b)
let[@def] bad_value (b : bytes) (k : int) (v : Bigint.t) : bool =
  not (Bigint.equal v (no_value ()))
  && (if table_at b k = 0 then not (within (-10_000_000_000_000Z) v 10_000_000_000_000Z) else if table_at b k = 7 then not (within 0Z v 7Z || Bigint.equal v (flat_mark ())) else not (within (-1_000_000Z) v 1_000_000Z))
(* Of the first [i] pixels of map [k] one has a wrong weight or a wrong value, and the same for the first [k] maps. *)
let[@def] rec some_wrong (b : bytes) (k : int) (weights : bool) (i : int) : bool =
  0 < i && ((if weights then not (within 1Z (weight_at b k (i - 1)) 1_000_000_000_000Z) else bad_value b k (value_at b k (i - 1))) || some_wrong b k weights (i - 1))
[@@decreases let i : int = i in if 0 < i then i else 0]
let[@def] rec some_map (b : bytes) (weights : bool) (k : int) : bool = 0 < k && (some_wrong b (k - 1) weights (pixels b (k - 1)) || some_map b weights (k - 1))
[@@decreases let k : int = k in if 0 < k then k else 0]
(* 10^6 times a whole number from 0 to 100. *)
let[@def] is_percent (v : Bigint.t) : bool = within 0Z v 100_000_000Z && Bigint.equal (Bigint.mul 1_000_000Z (Bigint.div v 1_000_000Z)) v

(* The first reason that holds, in the order of the rule, and 0 when there is none. *)
let[@def] reason (b : bytes) : Bigint.t =
  if unread b then 1Z
  else if some_large b (how_many b) then 10Z
  else if not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.mul 8Z (Bigint.add (Bigint.of_int (1 + choices b + how_many b)) (behind b 0)))) then 2Z
  else if some_map b true (how_many b) then 11Z
  else if some_map b false (how_many b) then 12Z
  else if asks b 1Z && not (is_percent (whole b 2)) then 13Z
  else 0Z

(* {1 The answer} *)

let[@def] pixels_say (b : bytes) (a : field list) : bool =
  match a with
  | [] -> false
  | f :: rest -> is_number f (reason b) && (if Bigint.equal (reason b) 0Z then maps_say b 0 rest else (match rest with [] -> true | _ -> false))
