(* Things sorted into groups by a key.

   A thing is a place in [key], and the number there is its group. [groups key low high l rest]
   has one list for each key from [low] to [high - 1], in this order, also for a key that no
   thing has, and then [rest]. [sort] makes it by halves of the keys: a thing is looked at
   twice for each halving, and not once for each key. *)
open Values

(* {1 Definition} *)

(* The places before [k], the last one first. *)
let[@def] rec down (k : int) : int list = if 0 < k then (k - 1) :: down (k - 1) else []
[@@decreases let k : int = k in if 0 < k then k else 0]

(* Those of the things [l] that have the key [b], in the order of [l]. *)
let[@def] rec group (key : int iarray) (b : int) (l : int list) : int list =
  match l with
  | [] -> []
  | p :: later -> if item key p = b then p :: group key b later else group key b later

let[@def] rec groups (key : int iarray) (low : int) (high : int) (l : int list) (rest : int list list) :
    int list list =
  if low < high then group key low l :: groups key (low + 1) high l rest else rest
[@@decreases let low : int = low in let high : int = high in if low < high then Bigint.sub (Bigint.of_int high) (Bigint.of_int low) else 0Z]

(* {1 By halves} *)

(* Those with a key up to [mid], or those with a larger one. *)
let[@def] rec half (key : int iarray) (mid : int) (up_to : bool) (l : int list) : int list =
  match l with
  | [] -> []
  | p :: later ->
    if (item key p <= mid) = up_to then p :: half key mid up_to later else half key mid up_to later

let rec (group_half @ total) (key : int iarray) (mid : int) (up_to : bool) (b : {b : int | (b <= mid) = up_to})
    (l : int list) : {u : unit | group key b (half key mid up_to l) === group key b l} =
  half_def key mid up_to l; group_def key b l; group_def key b (half key mid up_to l);
  match l with [] -> () | _ :: later -> group_half key mid up_to b later

type key_number = {b : int | 0 <= b && b <= 1_000_000_000_000_000_000}

(* A half is enough for its own keys. *)
let rec (groups_half @ total) (key : int iarray) (mid : int) (up_to : bool) (low : key_number)
    (high : {h : key_number | low <= h && (if up_to then h <= mid + 1 else mid < low) && mid < 1_000_000_000_000_000_000})
    (l : int list) (rest : int list list) :
    {u : unit | groups key low high (half key mid up_to l) rest === groups key low high l rest} =
  groups_def key low high l rest; groups_def key low high (half key mid up_to l) rest;
  if low < high then begin
    group_half key mid up_to low l; groups_half key mid up_to (low + 1) high l rest
  end else ()
[@@decreases let low : int = low in let high : int = high in high - low]

let rec (groups_join @ total) (key : int iarray) (low : key_number) (mid : {m : key_number | low <= m})
    (high : {h : key_number | mid <= h}) (l : int list) (rest : int list list) :
    {u : unit | groups key low mid l (groups key mid high l rest) === groups key low high l rest} =
  groups_def key low mid l (groups key mid high l rest); groups_def key low high l rest;
  if low < mid then groups_join key (low + 1) mid high l rest else ()
[@@decreases let low : int = low in let mid : int = mid in mid - low]

let rec (sort @ total) (key : int iarray) (low : key_number) (high : {h : key_number | low <= h})
    (l : int list) (rest : int list list) : {g : int list list | g === groups key low high l rest} =
  if high - low <= 1 then begin
    ghost_ (groups_def key low high l rest; groups_def key (low + 1) high l rest);
    if low = high then rest else group key low l :: rest
  end else begin
    let mid = low + Int.Refined.div (high - low) 2 in
    let after = sort key mid high (half key (mid - 1) false l) rest in
    ghost_ (groups_half key (mid - 1) false mid high l rest;
            groups_half key (mid - 1) true low mid l after; groups_join key low mid high l rest);
    sort key low mid (half key (mid - 1) true l) after
  end
[@@decreases let low : int = low in let high : int = high in high - low]

(* {1 The same without the recursion} *)

(* How often [p] is in [l]. *)
let[@def] rec times (l : int list) (p : int) : Bigint.t =
  match l with [] -> 0Z | q :: later -> Bigint.add (if q = p then 1Z else 0Z) (times later p)

(* A thing is in the group of its key as often as in [l], and in no other group. *)
let rec (in_its_group @ total) (key : int iarray) (b : int) (l : int list) (p : int) :
    {u : unit | times (group key b l) p === (if item key p = b then times l p else 0Z)} =
  group_def key b l; times_def l p; times_def (group key b l) p;
  match l with [] -> () | _ :: later -> in_its_group key b later p

(* The things [down k] are the places before [k], each once. *)
let rec (each_once @ total) (k : {k : int | 0 <= k}) (p : int) :
    {u : unit | times (down k) p === (if 0 <= p && p < k then 1Z else 0Z)} =
  down_def k; times_def (down k) p; if k = 0 then () else each_once (k - 1) p
[@@decreases let k : int = k in k]

(* Each thing of [l] is smaller than the one before it. *)
let[@def] rec falling (l : int list) (top : int) =
  match l with [] -> true | p :: later -> p < top && falling later p

let rec (lower @ total) (l : int list) (top : int) (up : {u : int | top <= u && falling l top}) : {u : unit | falling l up} =
  falling_def l top; falling_def l up

let rec (down_falls @ total) (k : {k : int | 0 <= k}) : {u : unit | falling (down k) k} =
  down_def k; falling_def (down k) k; if k = 0 then () else down_falls (k - 1)
[@@decreases let k : int = k in k]

(* A group keeps the order. *)
let rec (group_falls @ total) (key : int iarray) (b : int) (l : int list) (top : {t : int | falling l t}) :
    {u : unit | falling (group key b l) top} =
  falling_def l top; group_def key b l; falling_def (group key b l) top;
  match l with
  | [] -> ()
  | p :: later -> group_falls key b later p; if item key p = b then () else lower (group key b later) p top

(* The list number [k] is the group of the key [low + k], and after the groups comes [rest]. *)
let rec (group_at @ total) (key : int iarray) (low : key_number) (high : {h : key_number | low <= h}) (l : int list)
    (rest : int list list) (k : {k : int | 0 <= k && k <= 1_000_000_000_000_000_000}) :
    {u : unit | Lists.nth (groups key low high l rest) k
      === (if k < high - low then Some (group key (low + k) l) else Lists.nth rest (k - (high - low)))} =
  groups_def key low high l rest; Lists.nth_def (groups key low high l rest) k;
  if low < high && 0 < k then group_at key (low + 1) high l rest (k - 1) else ()
[@@decreases let low : int = low in let high : int = high in high - low]
