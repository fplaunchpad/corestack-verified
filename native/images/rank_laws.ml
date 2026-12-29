(* Lists of numbers: putting them in order changes no count, and number [j] of the list in order is the one with fewer than [j] smaller ones and no more larger ones than
   come behind it. *)
open Bigint
open Cell_spec
open Window_spec
open Figure_spec

let[@def] rec less (y : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> (if v < y then 1Z else 0Z) + less y rest
let[@def] rec more (y : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> (if y < v then 1Z else 0Z) + more y rest
let[@def] rec equal_to (y : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> (if v = y then 1Z else 0Z) + equal_to y rest
let rec (counts_up @ total) (y : t) (l : t list) : {u : unit | 0Z <= less y l && 0Z <= more y l && 0Z <= equal_to y l && less y l + more y l + equal_to y l = long_ l} =
  less_def y l; more_def y l; equal_to_def y l; long__def l; match l with [] -> () | _ :: r -> counts_up y r

(* {1 Order} *)

let rec (insert_same @ total) (v : t) (l : t list) (y : t) :
    {u : unit | let r = insert v l in let m = v :: l in long_ r = long_ m && less y r = less y m && more y r = more y m && equal_to y r = equal_to y m && total r = total m} =
  let r = insert v l in let m = v :: l in insert_def v l; long__def l; long__def r; long__def m; less_def y l; less_def y r; less_def y m; more_def y l; more_def y r; more_def y m; equal_to_def y l; equal_to_def y r; equal_to_def y m; total_def l; total_def r; total_def m;
  match l with [] -> long__def []; less_def y []; more_def y []; equal_to_def y []; total_def [] | w :: rest -> insert_same v rest y; let n = v :: rest in long__def n; less_def y n; more_def y n; equal_to_def y n; total_def n
let rec (order_same @ total) (l : t list) (y : t) : {u : unit | let r = in_order l in long_ r = long_ l && less y r = less y l && more y r = more y l && equal_to y r = equal_to y l && total r = total l} =
  in_order_def l; match l with [] -> () | v :: rest -> let s = in_order rest in order_same rest y; insert_same v s y;
    long__def l; less_def y l; more_def y l; equal_to_def y l; total_def l; let m = v :: s in long__def m; less_def y m; more_def y m; equal_to_def y m; total_def m

let[@def] rec from_on (v : t) (l : t list) : bool = match l with [] -> true | w :: rest -> v <= w && from_on v rest
let[@def] rec rising (l : t list) : bool = match l with [] -> true | v :: rest -> from_on v rest && rising rest
let rec (lower_from @ total) (v : t) (w : {w : t | v <= w}) (l : {l : t list | from_on w l}) : {u : unit | from_on v l} = from_on_def w l; from_on_def v l; match l with [] -> () | _ :: r -> lower_from v w r
let rec (insert_from @ total) (x : t) (v : {v : t | x <= v}) (l : {l : t list | from_on x l}) : {u : unit | from_on x (insert v l)} =
  insert_def v l; from_on_def x l; from_on_def x (insert v l); from_on_def x []; match l with [] -> () | _ :: r -> insert_from x v r
let rec (insert_rises @ total) (v : t) (l : {l : t list | rising l}) : {u : unit | rising (insert v l)} =
  let r = insert v l in insert_def v l; rising_def l; rising_def r; from_on_def v []; from_on_def v l; rising_def [];
  match l with [] -> () | w :: rest -> if v <= w then lower_from v w rest else begin insert_rises v rest; insert_from w v rest end
let rec (order_rises @ total) (l : t list) : {u : unit | rising (in_order l)} = in_order_def l; match l with [] -> rising_def [] | v :: rest -> order_rises rest; insert_rises v (in_order rest)

(* {1 Ranks} *)

let[@def] ranked (l : t list) (j : t) (y : t) : bool = less y l < j && more y l <= long_ l - j
let rec (all_less @ total) (y : t) (l : {l : t list | from_on y l}) : {u : unit | less y l = 0Z} = from_on_def y l; less_def y l; match l with [] -> () | _ :: r -> all_less y r
let rec (at_least @ total) (v : t) (l : {l : t list | from_on v l}) (n : {n : t | 1Z <= n && n <= long_ l}) : {u : unit | v <= number_in l n} =
  from_on_def v l; number_in_def l n; long__def l; match l with [] -> () | _ :: r -> if n <= 1Z then () else at_least v r (n - 1Z)
let rec (number_ranked @ total) (l : {l : t list | rising l}) (j : {j : t | 1Z <= j && j <= long_ l}) : {u : unit | ranked l j (number_in l j)} =
  let y = number_in l j in ranked_def l j y; rising_def l; number_in_def l j; long__def l; less_def y l; more_def y l;
  match l with
  | [] -> ()
  | v :: rest -> if j <= 1Z then begin all_less y rest; counts_up y rest end else begin number_ranked rest (j - 1Z); ranked_def rest (j - 1Z) y; at_least v rest (j - 1Z) end
(* For two numbers, what is not larger than the first is smaller than the second. *)
let rec (across @ total) (x : t) (y : {y : t | x < y}) (l : t list) : {u : unit | long_ l <= less y l + more x l} = long__def l; less_def y l; more_def x l; match l with [] -> () | _ :: r -> across x y r
let (one_ranked @ total) (l : t list) (j : t) (x : {x : t | ranked l j x}) (y : {y : t | ranked l j y}) : {u : unit | x = y} =
  ranked_def l j x; ranked_def l j y; if x < y then across x y l else if y < x then across y x l else ()
(* Something with a rank is in the list. *)
let (ranked_there @ total) (l : t list) (j : t) (y : {y : t | ranked l j y}) : {u : unit | 1Z <= equal_to y l} = ranked_def l j y; counts_up y l
(* The place in order, found without the order. *)
let (place_is_rank @ total) (l : t list) (j : {j : t | 1Z <= j && j <= long_ l}) : {u : unit | ranked l j (number_in (in_order l) j)} =
  let s = in_order l in let y = number_in s j in order_same l y; order_rises l; number_ranked s j; ranked_def s j y; ranked_def l j y

let rec (none_more @ total) (l : t list) (y : t) : {u : unit | match l with [] -> true | _ :: _ -> more (largest l) l = 0Z && 1Z <= equal_to (largest l) l && (y <= largest l || more y l = 0Z)} =
  largest_def l; let z = largest l in more_def z l; more_def y l; equal_to_def z l; counts_up z l;
  match l with [] -> () | v :: rest -> none_more rest z; none_more rest y; (match rest with [] -> more_def z []; more_def y []; equal_to_def z [] | _ :: _ -> counts_up z rest; if v < largest rest then () else begin counts_up v rest end)
let (largest_ranked @ total) (l : {l : t list | match l with [] -> false | _ :: _ -> true}) : {u : unit | ranked l (long_ l) (largest l)} =
  let y = largest l in none_more l y; counts_up y l; ranked_def l (long_ l) y
