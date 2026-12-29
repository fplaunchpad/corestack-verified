(* What the words of sections 5 to 7 that go through a list mean: the best of a list of keys, names in order, and what is tied to a body. *)
open Bigint
open Text_order
open Meet_spec
open Census_spec

(* {1 The best}  The key in place [i], from 1. *)

let[@def] rec key_at (l : key option list) (i : t) : key option = match l with [] -> None | k :: rest -> if i = 1Z then k else key_at rest (i - 1Z)
let rec (best_places @ total) (i : t) (l : key option list) : {u : unit | let b = best_of i l in match b.key with None -> b.at_ = 0Z | Some k -> i <= b.at_ && key_at l (b.at_ - i + 1Z) === Some k} =
  best_of_def i l; match l with [] -> () | k :: rest -> best_places (i + 1Z) rest; let b = best_of i l in key_at_def l (b.at_ - i + 1Z); key_at_def l 1Z
(* No key of the list is better than the best, and a key that is as good comes later. *)
let rec (none_better @ total) (i : t) (l : key option list) (j : {j : t | 1Z <= j}) : {u : unit | match key_at l j, (best_of i l).key with None, _ -> true | Some _, None -> false | Some p, Some q -> not (better p q) && (better q p || (best_of i l).at_ <= i + j - 1Z)} =
  best_of_def i l; key_at_def l j; match l with [] -> () | k :: rest ->
    let b = best_of (i + 1Z) rest in best_places (i + 1Z) rest;
    (if j = 1Z then () else none_better (i + 1Z) rest (j - 1Z));
    match k, b.key with
    | Some p, Some q -> better_def q p; better_def p q; better_def p p; better_def q q; (match key_at l j with None -> () | Some r -> better_def r p; better_def p r; better_def r q; better_def q r)
    | Some p, None -> better_def p p
    | None, _ -> ()

(* {1 The order of texts} *)

let rec (one_earlier @ total) (a : letters) (b : letters) : {u : unit | (if same_text a b then a === b && not (earlier a b) else earlier a b || earlier b a) && not (earlier a b && earlier b a)} =
  same_text_def a b; earlier_def a b; earlier_def b a; match a, b with c :: a, d :: b -> if c = d then one_earlier a b else () | _ -> ()
let rec (same_self @ total) (a : letters) : {u : unit | same_text a a} = same_text_def a a; match a with [] -> () | _ :: rest -> same_self rest
let rec (earlier_on @ total) (a : letters) (b : {b : letters | earlier a b}) (c : {c : letters | earlier b c}) : {u : unit | earlier a c} =
  earlier_def a b; earlier_def b c; earlier_def a c; match a, b, c with p :: a, q :: b, r :: c -> if p = q && q = r then earlier_on a b c else () | _ -> ()
let[@def] rec growing (l : letters list) : bool = match l with [] -> true | n :: rest -> (match rest with [] -> true | m :: _ -> earlier n m) && growing rest
(* The name is among the known ones of the list. *)
let[@def] rec among (l : letters option list) (n : letters) : bool = match l with [] -> false | m :: rest -> (match m with None -> false | Some m -> same_text m n) || among rest n
let rec (put_told @ total) (name : letters) (l : {l : letters list | growing l}) (n : letters) :
    {u : unit | let k = put name l in growing k && has_name k n === (same_text name n || has_name l n) && (match k with [] -> false | h :: _ -> h === name || (match l with [] -> false | g :: _ -> h === g))} =
  put_def name l; growing_def l; growing_def (put name l); has_name_def l n; has_name_def (put name l) n; growing_def [ name ]; growing_def []; has_name_def [] n;
  match l with [] -> () | m :: rest ->
    one_earlier name m; if earlier name m then () else if same_text name m then () else put_told name rest n
(* The names are in growing order, so none is there twice, and they are the known names of the list. *)
let rec (ordered_told @ total) (l : letters option list) (n : letters) : {u : unit | growing (in_order l) && has_name (in_order l) n === among l n} =
  in_order_def l; among_def l n; growing_def []; has_name_def [] n; match l with [] -> () | m :: rest -> ordered_told rest n; (match m with None -> () | Some m -> put_told m (in_order rest) n)

(* {1 What is tied}  A group is closed when no pair has one end in it and the other not. The group of a body is closed, and is in each closed group that has
   the body: so it is what can be reached from the body over pairs, and nothing else. *)

let[@def] rec closed (g : t list) (l : pair list) : bool = match l with [] -> true | p :: rest -> not (Shape_spec.differ (has g p.body) (has g p.pond)) && closed g rest
let[@def] rec all_in (g : t list) (h : t list) : bool = match g with [] -> true | v :: rest -> has h v && all_in rest h
let rec (in_more @ total) (g : t list) (h : t list) (v : {v : t | all_in g h && has g v}) : {u : unit | has h v} = all_in_def g h; has_def g v; match g with [] -> () | w :: rest -> if w = v then () else in_more rest h v
let rec (in_longer @ total) (g : t list) (h : {h : t list | all_in g h}) (v : t) : {u : unit | all_in g (v :: h)} = all_in_def g h; all_in_def g (v :: h); match g with [] -> () | w :: rest -> has_def (v :: h) w; in_longer rest h v
let rec (in_itself @ total) (g : t list) : {u : unit | all_in g g} = all_in_def g g; match g with [] -> () | v :: rest -> in_itself rest; has_def g v; in_longer rest rest v
let rec (in_chain @ total) (g : t list) (h : {h : t list | all_in g h}) (k : {k : t list | all_in h k}) : {u : unit | all_in g k} = all_in_def g h; all_in_def g k; match g with [] -> () | v :: rest -> in_more h k v; in_chain rest h k
let (with_told @ total) (v : t) (g : t list) : {u : unit | all_in g (with_ v g) && has (with_ v g) v} = with__def v g; in_itself g; if has g v then () else begin in_longer g g v; has_def (v :: g) v end
let (with_in @ total) (v : t) (g : t list) (h : {h : t list | all_in g h && has h v}) : {u : unit | all_in (with_ v g) h} = with__def v g; all_in_def (v :: g) h
let rec (sweep_told @ total) (g : t list) (l : pair list) : {u : unit | let s = swept_once g l in all_in g s.group && (s.moved || s.group === g)} =
  swept_once_def g l; in_itself g; match l with [] -> () | p :: rest ->
    if has g p.body || has g p.pond then begin let h = with_ p.pond g in let k = with_ p.body h in with_told p.pond g; with_told p.body h; in_chain g h k; sweep_told k rest; in_chain g k (swept_once k rest).group end else sweep_told g rest
(* What closes the pairs that are left closes all, when it has the group. *)
let rec (sweep_closes @ total) (g : t list) (l : pair list) (h : {h : t list | let s = swept_once g l in all_in s.group h && closed h s.left_}) : {u : unit | closed h l} =
  swept_once_def g l; closed_def h l; match l with [] -> () | p :: rest ->
    if has g p.body || has g p.pond then begin
      let i = with_ p.pond g in let k = with_ p.body i in with_told p.pond g; with_told p.body i; in_more i k p.pond; sweep_told k rest; let s = swept_once k rest in in_more k s.group p.pond; in_more k s.group p.body; in_more s.group h p.pond; in_more s.group h p.body; sweep_closes k rest h end
    else begin closed_def h (p :: (swept_once g rest).left_); sweep_closes g rest h end
(* When nothing moves, no pair has an end in the group. *)
let rec (still_closed @ total) (g : t list) (l : {l : pair list | not (swept_once g l).moved}) : {u : unit | closed g l && (swept_once g l).left_ === l} = swept_once_def g l; closed_def g l; match l with [] -> () | p :: rest -> if has g p.body || has g p.pond then () else still_closed g rest
let rec (tied_told @ total) (g : t list) (l : pair list) : {u : unit | all_in g (tied g l) && closed (tied g l) l} =
  tied_def g l; let s = swept_once g l in fewer g l; many_0 s.left_; many_0 l; sweep_told g l;
  if s.moved then begin tied_told s.group s.left_; let h = tied g l in in_chain g s.group h; sweep_closes g l h end else begin still_closed g l; in_itself g end
[@@decreases many l]
let rec (sweep_least @ total) (g : t list) (l : pair list) (h : {h : t list | all_in g h && closed h l}) : {u : unit | let s = swept_once g l in all_in s.group h && closed h s.left_} =
  swept_once_def g l; closed_def h l; closed_def h []; match l with [] -> () | p :: rest ->
    if has g p.body || has g p.pond then begin
      (if has g p.body then in_more g h p.body else in_more g h p.pond); let i = with_ p.pond g in with_in p.pond g h; with_in p.body i h; sweep_least (with_ p.body i) rest h end
    else begin sweep_least g rest h; closed_def h (p :: (swept_once g rest).left_) end
let rec (tied_least @ total) (g : t list) (l : pair list) (h : {h : t list | all_in g h && closed h l}) : {u : unit | all_in (tied g l) h} =
  tied_def g l; let s = swept_once g l in fewer g l; many_0 s.left_; many_0 l; sweep_least g l h; if s.moved then tied_least s.group s.left_ h else ()
[@@decreases many l]
