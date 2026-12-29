(* Section 2 of the rule a second time: accounts that go from pixel to pixel. *)
open Number_spec
open Plain

(* {1 Which number is which}  1 to 8 are n, G, T, lo, hi, least, a and b. The lengths of the lists begin at 9. The others are counted from the end of the
   file: the images are last, and before them stand the classes, the weights and the lists. *)

let[@def] many (b : bytes) : int = as_int (whole b 1)
let[@def] sorts (b : bytes) : int = as_int (whole b 2)
let[@def] dates (b : bytes) : int = as_int (whole b 3)
let[@def] value_at (b : bytes) (t : int) (i : int) : Bigint.t = whole b (count b - stretch (dates b - t) (many b) + i)
let[@def] class_at (b : bytes) (i : int) : Bigint.t = whole b (count b - stretch (dates b + 1) (many b) + i)
let[@def] weight_at (b : bytes) (i : int) : Bigint.t = whole b (count b - stretch (dates b + 2) (many b) + i)
(* -1 in the place of a length is the word all. *)
let[@def] is_all (b : bytes) (j : int) : bool = Bigint.equal (whole b (9 + j)) (-1Z)
let[@def] entries (b : bytes) (j : int) : Bigint.t = if is_all b j then 0Z else whole b (9 + j)
(* How many entries the lists from [j] on have. *)
let[@def] rec entries_behind (b : bytes) (j : int) : Bigint.t = if 0 <= j && j < sorts b then Bigint.add (entries b j) (entries_behind b (j + 1)) else 0Z
[@@decreases let j : int = j in let n : int = sorts b in if 0 <= j && j < n then n - j else 0]
let[@def] entry_at (b : bytes) (j : int) (e : int) : Bigint.t = whole b (count b - stretch (dates b + 2) (many b) - as_int (entries_behind b j) + e)

(* {1 Accounts} *)

(* One of the first [e] entries of list [j] is the class [c]. *)
let[@def] rec has_entry (b : bytes) (j : int) (c : Bigint.t) (e : int) : bool = 0 < e && (Bigint.equal (entry_at b j (e - 1)) c || has_entry b j c (e - 1))
[@@decreases let e : int = e in if 0 < e then e else 0]
let[@def] belongs (b : bytes) (j : int) (i : int) : bool = is_all b j || (not (is_gone (class_at b i)) && has_entry b j (class_at b i) (as_int (entries b j)))
let[@def] is_heard (b : bytes) (t : int) (i : int) : bool = not (is_gone (value_at b t i)) && not (outside (whole b 4) (value_at b t i) (whole b 5))
(* What one pixel adds to an account of group [j], in image [t] for the last three: 1, its weight, 1 when it has a value, its weight when it has one, and
   its weight times its value. A pixel that does not belong to the group adds nothing. *)
type account = Heads | Load | Heard | Heard_load | Worth
let[@def] adds (b : bytes) (j : int) (t : int) (w : account) (i : int) : Bigint.t =
  if not (belongs b j i) then 0Z
  else match w with
    | Heads -> 1Z
    | Load -> weight_at b i
    | Heard -> if is_heard b t i then 1Z else 0Z
    | Heard_load -> if is_heard b t i then weight_at b i else 0Z
    | Worth -> if is_heard b t i then Bigint.mul (value_at b t i) (weight_at b i) else 0Z
(* After the first [i] pixels, each once. *)
let[@def] rec account (b : bytes) (j : int) (t : int) (w : account) (i : int) : Bigint.t = if 0 < i then Bigint.add (account b j t w (i - 1)) (adds b j t w (i - 1)) else 0Z
[@@decreases let i : int = i in if 0 < i then i else 0]
let[@def] closed (b : bytes) (j : int) (t : int) (w : account) : Bigint.t = account b j t w (many b)
(* The weights of the first [i] pixels, or of those without a class among them. *)
let[@def] rec area_of (b : bytes) (only_open : bool) (i : int) : Bigint.t =
  if 0 < i then Bigint.add (area_of b only_open (i - 1)) (if only_open && not (is_gone (class_at b (i - 1))) then 0Z else weight_at b (i - 1)) else 0Z
[@@decreases let i : int = i in if 0 < i then i else 0]

(* {1 The figures} *)

(* The reason [r], when a group has [m] pixels with the weight [s] of [n] pixels, and of these [k] with the weight [ks] have a value: what each number says. *)
let[@def] reason_says (n : Bigint.t) (m : Bigint.t) (s : Bigint.t) (k : Bigint.t) (ks : Bigint.t) (least : Bigint.t) (r : Bigint.t) : bool =
  let little = Bigint.( < ) (Bigint.mul 1_000_000Z ks) (Bigint.mul s least) in let some = Bigint.( < ) 0Z k in
  if Bigint.equal r 0Z then some && not little
  else if Bigint.equal r 4Z then some && little
  else if Bigint.equal r 3Z then Bigint.( < ) 0Z m && not some
  else if Bigint.equal r 2Z then Bigint.( < ) 0Z n && Bigint.equal m 0Z
  else Bigint.equal r 1Z && Bigint.equal n 0Z
(* [part] of [all] in millionths, or nothing when [none]. *)
let[@def] share_says (none : bool) (part : Bigint.t) (all : Bigint.t) (f : Pixel_spec.field) : bool = if none then is_nothing f else rounded f (Bigint.mul part 1_000_000Z) all
let[@def] group_says (b : bytes) (j : int) (m : Pixel_spec.field) (s : Pixel_spec.field) (share : Pixel_spec.field) : bool =
  is_number m (closed b j 0 Heads) && is_number s (closed b j 0 Load) && share_says (many b = 0) (closed b j 0 Load) (area_of b false (many b)) share
(* The mean is there exactly when the reason is 0. *)
let[@def] image_says (b : bytes) (j : int) (t : int) (mean : Pixel_spec.field) (why : Pixel_spec.field) (k : Pixel_spec.field) (ks : Pixel_spec.field) (share : Pixel_spec.field) : bool =
  let c = closed b j t in
  (match why with
   | Pixel_spec.Number r ->
     reason_says (whole b 1) (c Heads) (c Load) (c Heard) (c Heard_load) (whole b 6) r
     && (if Bigint.equal r 0Z then rounded mean (Bigint.mul (whole b 7) (c Worth)) (Bigint.mul (whole b 8) (c Heard_load)) else is_nothing mean)
   | _ -> false)
  && is_number k (c Heard) && is_number ks (c Heard_load) && share_says (Bigint.equal (c Heads) 0Z) (c Heard_load) (c Load) share

(* {1 All figures}  What is left of the list [a] behind the figures of one group or of one group and all images, and [None] when one of them is wrong. *)

let[@def] rec images_say (b : bytes) (j : int) (t : int) (a : Pixel_spec.field list) : Pixel_spec.field list option =
  if 0 <= t && t < dates b then
    (match a with mean :: why :: k :: ks :: share :: rest -> if image_says b j t mean why k ks share then images_say b j (t + 1) rest else None | _ -> None)
  else Some a
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]
let[@def] rec all_images_say (b : bytes) (j : int) (a : Pixel_spec.field list) : bool =
  if 0 <= j && j < sorts b then (match images_say b j 0 a with None -> false | Some rest -> all_images_say b (j + 1) rest) else (match a with [] -> true | _ -> false)
[@@decreases let j : int = j in let n : int = sorts b in if 0 <= j && j < n then n - j else 0]
let[@def] rec groups_say (b : bytes) (j : int) (a : Pixel_spec.field list) : bool =
  if 0 <= j && j < sorts b then (match a with m :: s :: share :: rest -> group_says b j m s share && groups_say b (j + 1) rest | _ -> false) else all_images_say b 0 a
[@@decreases let j : int = j in let n : int = sorts b in if 0 <= j && j < n then n - j else 0]
let[@def] figures_say (b : bytes) (a : Pixel_spec.field list) : bool =
  match a with
  | n :: all :: open_ :: rest -> is_number n (whole b 1) && is_number all (area_of b false (many b)) && is_number open_ (area_of b true (many b)) && groups_say b 0 rest
  | _ -> false

(* {1 Why a question is refused}  The first reason that holds, and 0 when there is none. *)

let[@def] wrong_count (b : bytes) : bool = outside 0Z (whole b 1) 10_000_000Z || outside 1Z (whole b 2) 300Z || outside 0Z (whole b 3) 1_000Z || Bigint.( < ) 1_000_000_000Z (Bigint.mul (whole b 3) (whole b 1))
(* One of the first [j] lists has no entry or more than 256. *)
let[@def] rec wrong_list (b : bytes) (j : int) : bool = 0 < j && ((not (is_all b (j - 1)) && outside 1Z (whole b (9 + j - 1)) 256Z) || wrong_list b (j - 1))
[@@decreases let j : int = j in if 0 < j then j else 0]
(* How many numbers the file has to have. *)
let[@def] needed (b : bytes) : Bigint.t = Bigint.add (Bigint.add 9Z (whole b 2)) (Bigint.add (entries_behind b 0) (Bigint.mul (Bigint.add 2Z (whole b 3)) (whole b 1)))
let[@def] groups_reason (b : bytes) : Bigint.t =
  let n = many b in let images = stretch (dates b) n in let limit = 10_000_000_000_000Z in let least_ = -10_000_000_000_000Z in
  if wrong_count b then 11Z
  else if count b < 9 + sorts b then 2Z
  else if wrong_list b (sorts b) then 11Z
  else if not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.mul 8Z (needed b))) then 2Z
  else if some_outside b (count b - images - 2 * n) n 1Z 1_000_000_000_000Z then 12Z
  else if some_strange b (count b - images - n) n 0Z 255Z || some_outside b (9 + sorts b) (as_int (entries_behind b 0)) 0Z 255Z then 13Z
  else if outside least_ (whole b 4) limit || outside least_ (whole b 5) limit || Bigint.( < ) (whole b 5) (whole b 4) then 14Z
  else if some_strange b (count b - images) images least_ limit then 15Z
  else if outside 0Z (whole b 6) 1_000_000Z then 16Z
  else if outside 1Z (whole b 7) 1_000_000_000Z || outside 1Z (whole b 8) 1_000_000_000_000Z then 17Z
  else 0Z
