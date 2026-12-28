(* Part B said a second time, on the values of the lists. Definition only. Nothing here uses a definition of
   [three_spec.ml], only its type of arguments. *)
open Years_spec
open Plain
open Three_spec

(* {1 Step 1}  From the raw classes alone. A year without data inside takes its neighbour when both
   neighbours have data, and the first and the last year take theirs whatever it is. *)

let[@def] gap_filled (y : int list) (n : int) (t : int) =
  let own = nth y (t - 1) in
  if own <> 0 then own
  else if t = 1 then nth y 1
  else if t = n then nth y (n - 2)
  else if nth y (t - 2) = 0 || nth y t = 0 then 0
  else if t = 2 then nth y 2 else nth y (t - 2)

let[@def] rec gaps_filled (y : int list) (n : int) (t : int) : int list =
  if 1 <= t && t <= n then gap_filled y n t :: gaps_filled y n (t + 1) else []
[@@decreases let t : int = t in let n : int = n in if 1 <= t && t <= n then n - t + 1 else 0]

(* {1 Step 2}  The kinds left, between and right, as three letters. *)

let[@def] is_odd (g : args) (left : int) (own : int) (right : int) =
  match left, own, right with
  | 12, (6 | 8), 12 | 6, (1 | 8 | 12), 6 | 7, (6 | 8), 7 | 8, (6 | 7 | 12), 8 | 1, (6 | 8), 1 -> true
  | 2, (6 | 8), 2 -> g.wet <> 1
  | _ -> false

(* The crop of year [u], or its class when it has none. *)
let[@def] crop_or (l : int list) (crop : int list) (u : int) = if nth crop (u - 1) = 0 then nth l (u - 1) else nth crop (u - 1)

(* The class of year [u] after the visit to year [t]. *)
let[@def] after (g : args) (all : bool) (l : int list) (crop : int list) (n : int) (t : int) (u : int) =
  let same = nth l (u - 1) in
  if t < 2 || n <= t || u < t - 1 || t + 1 < u then same
  else begin
    let left = group (nth l (t - 2)) in let own = group (nth l (t - 1)) in let right = group (nth l t) in
    if not (is_odd g left own right) then same
    else if left = 1 && own = 6 then
      (if u = t && 3 <= t && t + 2 <= n && nth l (t - 3) = 1 && nth l (t + 1) = 1 then 1 else same)
    else if t = 3 && not all then same
    else if left = 1 && g.town <> 1 then crop_or l crop u
    else if u <> t then same
    else match left with
      | 8 -> crop_or l crop t
      | 2 -> if g.wet = 0 then 7 else nth l (t - 2)
      | _ -> left
  end

let[@def] rec all_after (g : args) (all : bool) (l : int list) (crop : int list) (n : int) (t : int) (u : int) : int list =
  if 1 <= u && u <= n then after g all l crop n t u :: all_after g all l crop n t (u + 1) else []
[@@decreases let u : int = u in let n : int = n in if 1 <= u && u <= n then n - u + 1 else 0]

(* {1 Step 3} *)

(* The classes after the visits to the years 2 to [last]. *)
let[@def] rec visited (g : args) (all : bool) (l : int list) (crop : int list) (n : int) (last : int) : int list =
  if last < 2 then l else all_after g all (visited g all l crop n (last - 1)) crop n last 1
[@@decreases let last : int = last in if last < 2 then 0 else last]

(* How many of the years from [t] to [n - 1] are odd. *)
let[@def] rec how_many (g : args) (l : int list) (n : int) (t : int) =
  if 2 <= t && t < n then (if is_odd g (group (nth l (t - 2))) (group (nth l (t - 1))) (group (nth l t)) then 1 else 0) + how_many g l n (t + 1) else 0
[@@decreases let t : int = t in let n : int = n in if 2 <= t && t < n then n - t else 0]

let[@def] corrected_3 (g : args) (l : int list) (crop : int list) (n : int) : int list =
  match how_many g l n 2 with
  | 0 -> l
  | 1 -> visited g (g.third = 1) l crop n (n - 1)
  | q -> if n < q + 4 then l else visited g (g.third = 1) (visited g false l crop n (n - 2)) crop n (n - 1)

(* {1 Step 4} *)

let[@def] first_says (l : int list) (crop : int list) : int list =
  match l with
  | 1 :: 6 :: 6 :: later -> 6 :: 6 :: 6 :: later
  | 1 :: ((8 | 9 | 10 | 11) as b) :: ((8 | 9 | 10 | 11) as c) :: later -> (match crop with 0 :: _ | [] -> l | v :: _ -> v :: b :: c :: later)
  | _ -> l

let[@def] version_3_says (g : args) (y : int list) (crop : int list) (n : int) : int list = first_says (corrected_3 g (gaps_filled y n 1) crop n) crop

(* {1 What is refused} *)

let[@def] good_class_3 (c : int) = match c with 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 -> true | _ -> false

type reason = Argument | Few | Many | Lengths | Class_of of int | Crop_of of int

let[@def] is_wrong (g : args) (h : history) (why : reason) =
  match why with
  | Argument -> not ((g.third = 0 || g.third = 1) && (g.wet = 0 || g.wet = 1 || g.wet = 2) && (g.town = 0 || g.town = 1))
  | Few -> not (longer h.y 2)
  | Many -> longer h.y 40
  | Lengths -> differ h.y h.crop
  | Class_of t -> 1 <= t && longer h.y (t - 1) && not (good_class_3 (nth h.y (t - 1)))
  | Crop_of t -> 1 <= t && longer h.crop (t - 1) && not (good_crop (nth h.crop (t - 1)))
