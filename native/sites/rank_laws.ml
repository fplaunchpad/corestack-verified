(* The smallest value and the percentiles: number q of the list in growing order is the least value with more than q values at or below it. *)
open Number_spec
open Pixel_spec
open Question_spec
open Question_code
open Plain
open Layout_laws
open Sum_laws

(* {1 Lists of numbers} *)

let[@def] rec up_to (l : int list) (v : int) : Bigint.t = match l with [] -> 0Z | x :: later -> Bigint.add (if x <= v then 1Z else 0Z) (up_to later v)
let[@def] rec long (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (long later)
let[@def] rec member (l : int list) (v : int) : bool = match l with [] -> false | x :: later -> x = v || member later v
let[@def] rec above (l : int list) (v : int) : bool = match l with [] -> true | x :: later -> v <= x && above later v
let[@def] rec growing (l : int list) : bool = match l with [] -> true | x :: later -> above later x && growing later

let rec (put_told @ total) (x : int) (l : int list) (v : int) :
    {u : unit | up_to (put_in x l) v = Bigint.add (if x <= v then 1Z else 0Z) (up_to l v) && long (put_in x l) = Bigint.add 1Z (long l) && member (put_in x l) v = (x = v || member l v) && above (put_in x l) v = (v <= x && above l v)} =
  put_in_def x l; let r = put_in x l in up_to_def r v; up_to_def l v; long_def r; long_def l; member_def r v; member_def l v; above_def r v; above_def l v;
  match l with [] -> up_to_def [] v; long_def []; member_def [] v; above_def [] v | _ :: later -> if x <= (match l with [] -> x | w :: _ -> w) then () else put_told x later v
let rec (above_less @ total) (l : int list) (v : {v : int | above l v}) (w : {w : int | w <= v}) : {u : unit | above l w} = above_def l v; above_def l w; match l with [] -> () | _ :: later -> above_less later v w
let rec (put_grows @ total) (x : int) (l : {l : int list | growing l}) : {u : unit | growing (put_in x l)} =
  put_in_def x l; growing_def (put_in x l); growing_def l;
  match l with [] -> growing_def []; above_def [] x | w :: later -> if x <= w then begin above_def l x; above_less later w x end else begin put_grows x later; put_told x later w end
let rec (order_told @ total) (l : int list) (v : int) : {u : unit | let r = in_order l in growing r && up_to r v = up_to l v && long r = long l && member r v = member l v} =
  in_order_def l; match l with [] -> growing_def [] | x :: later -> order_told later v; put_grows x (in_order later); put_told x (in_order later) v; up_to_def l v; long_def l; member_def l v

let rec (none_low @ total) (l : int list) (v : {v : int | above l v}) (w : {w : int | w < v}) : {u : unit | up_to l w = 0Z} = above_def l v; up_to_def l w; match l with [] -> () | _ :: later -> none_low later v w
let rec (few @ total) (l : int list) (v : int) : {u : unit | Bigint.( <= ) 0Z (up_to l v) && Bigint.( <= ) (up_to l v) (long l)} = up_to_def l v; long_def l; match l with [] -> () | _ :: later -> few later v
let rec (item_above @ total) (l : int list) (v : {v : int | above l v}) (q : {q : Bigint.t | Bigint.( <= ) 0Z q && Bigint.( < ) q (long l)}) : {u : unit | v <= item l q} =
  above_def l v; item_def l q; long_def l; match l with [] -> () | _ :: later -> if Bigint.( <= ) q 0Z then () else item_above later v (Bigint.sub q 1Z)
(* Number [q] of a growing list, its member, and against another number [w]. *)
let rec (item_told @ total) (l : {l : int list | growing l}) (q : {q : Bigint.t | Bigint.( <= ) 0Z q && Bigint.( < ) q (long l)}) (w : int) :
    {u : unit | let x = item l q in member l x && Bigint.( < ) q (up_to l x) && (x <= w || Bigint.( <= ) (up_to l w) q)} =
  let x = item l q in growing_def l; item_def l q; long_def l; member_def l x; up_to_def l x; up_to_def l w;
  match l with
  | [] -> ()
  | y :: later ->
    if Bigint.( <= ) q 0Z then begin few later x; if w < y then none_low later y w else () end
    else begin item_told later (Bigint.sub q 1Z) w; item_above later y (Bigint.sub q 1Z) end

(* {1 The list of a map} *)

let rec (listed_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (v : int) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | let l = listed b (map_of b q k) i in Bigint.add (total b k (Up_to (Bigint.of_int v)) i) (up_to l v) = of_map b k (Up_to (Bigint.of_int v)) && Bigint.add (total b k Tally i) (long l) = of_map b k Tally} =
  begins_told b q k; let m = map_of b q k in let p = Up_to (Bigint.of_int v) in listed_def b m i; let l = listed b m i in up_to_def l v; long_def l; of_map_def b k p; of_map_def b k Tally;
  if i < m.n then begin pixel_told b q k i; pixel_is_def b q k i; listed_told b q k v (i + 1); total_def b k p (i + 1); total_def b k Tally (i + 1); adds_def b k p i; adds_def b k Tally i end else ()
[@@decreases let i : int = i in let n : int = (map_of b q k).n in if 0 <= i && i <= n then n - i else 0]

(* [v] is a value that counts among the first [i] pixels. *)
let[@def] rec met (b : bytes) (k : int) (v : Bigint.t) (i : int) : bool = 0 < i && ((counts b k (i - 1) && Bigint.equal (value_at b k (i - 1)) v) || met b k v (i - 1))
[@@decreases let i : int = i in if 0 < i then i else 0]
let rec (met_later @ total) (b : bytes) (k : int) (v : Bigint.t) (i : {i : int | met b k v i}) (n : {n : int | i <= n}) : {u : unit | met b k v n} = met_def b k v n; met_def b k v i; if i < n then met_later b k v i (n - 1) else ()
[@@decreases let i : int = n in if 0 < i then i else 0]
let rec (member_met @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (v : int) (i : {i : int | 0 <= i && i <= (map_of b q k).n && member (listed b (map_of b q k) i) v}) :
    {u : unit | met b k (Bigint.of_int v) (map_of b q k).n} =
  let m = map_of b q k in listed_def b m i; let l = listed b m i in member_def l v;
  if i < m.n then begin pixel_told b q k i; pixel_is_def b q k i; let x = seen b m i in if x = v && x <> missing then begin met_def b k (Bigint.of_int v) (i + 1); met_later b k (Bigint.of_int v) (i + 1) m.n end else member_met b q k v (i + 1) end else ()
[@@decreases let i : int = i in let n : int = (map_of b q k).n in if 0 <= i && i <= n then n - i else 0]

(* {1 The value of a rank} *)

(* Among the first [i] pixels nothing below [x] has the rank, and [x] has it when it is met. *)
let rec (rank_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (r : {r : Bigint.t | Bigint.( <= ) 0Z r && Bigint.( < ) r (known b (map_of b q k))}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | let x = Bigint.of_int (item (in_order (listed b (map_of b q k) 0)) r) in
      match ranked b k r i with None -> not (met b k x i) | Some v -> if met b k x i then Bigint.equal v x else Bigint.( < ) x v} =
  let m = map_of b q k in let l = listed b m 0 in let s = in_order l in let x = item s r in ranked_def b k r i; met_def b k (Bigint.of_int x) i;
  if 0 < i then begin
    let j = i - 1 in rank_told b q k r j; pixel_told b q k j; pixel_is_def b q k j; let w = seen b m j in
    tally_told b q k; listed_told b q k w 0; total_def b k (Up_to (Bigint.of_int w)) 0; total_def b k Tally 0; order_told l w; item_told s r w end
  else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (rank_is @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (r : {r : Bigint.t | Bigint.( <= ) 0Z r && Bigint.( < ) r (known b (map_of b q k))}) :
    {u : unit | ranked b k r (pixels b k) === Some (Bigint.of_int (item (in_order (listed b (map_of b q k) 0)) r))} =
  let m = map_of b q k in let l = listed b m 0 in let s = in_order l in let x = item s r in begins_told b q k; tally_told b q k; listed_told b q k x 0; total_def b k Tally 0; total_def b k (Up_to (Bigint.of_int x)) 0;
  order_told l x; item_told s r x; member_met b q k x 0; rank_told b q k r m.n
let rec (no_rank @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q && known b (map_of b q k) = 0Z}) (r : Bigint.t) (i : {i : int | 0 <= i && i <= (map_of b q k).n && total b k Tally i = 0Z}) :
    {u : unit | ranked b k r i === None} =
  ranked_def b k r i; if 0 < i then begin total_def b k Tally i; adds_def b k Tally (i - 1); grows b q k (i - 1); no_rank b q k r (i - 1) end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]

(* {1 The smallest value and a percentile} *)

(* No value of the list is [missing]. *)
let rec (all_known @ total) (b : bytes) (m : map) (i : int) : {u : unit | not (member (listed b m i) missing)} =
  listed_def b m i; let l = listed b m i in member_def l missing; if 0 <= i && i < m.n then all_known b m (i + 1) else ()
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
let rec (least_told @ total) (b : bytes) (m : map) (i : int) : {u : unit | least b m i = (match in_order (listed b m i) with [] -> missing | x :: _ -> x)} =
  least_def b m i; let l = listed b m i in listed_def b m i; in_order_def l;
  if 0 <= i && i < m.n then begin let later = listed b m (i + 1) in least_told b m (i + 1); lesser_def (seen b m i) (least b m (i + 1)); put_in_def (seen b m i) (in_order later); all_known b m (i + 1); order_told later missing; member_def (in_order later) missing end else ()
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
let (smallest_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (unit_ : {d : Bigint.t | Bigint.( < ) 0Z d}) : {u : unit | smallest_says b k unit_ (smallest b (map_of b q k) unit_)} =
  let m = map_of b q k in let l = listed b m 0 in let s = in_order l in let f = smallest b m unit_ in
  begins_told b q k; tally_told b q k; smallest_def b m unit_; smallest_says_def b k unit_ f; is_nothing_def f; least_told b m 0; listed_told b q k 0 0; total_def b k Tally 0; order_told l missing; all_known b m 0; member_def s missing; long_def s;
  few l 0; of_map_def b k Tally;
  match s with
  | [] -> no_rank b q k 0Z m.n
  | x :: _ -> few s 0; long_def s; (match s with [] -> () | _ :: later -> few later 0); rank_is b q k 0Z; item_def s 0Z; let v = Bigint.of_int x in rounded_def f v unit_; nearest_told v unit_

(* The way from [here] to [next], written as in each of the two statements. *)
let (way_between @ total) (here : Bigint.t) (next : Bigint.t) (r : Bigint.t) :
    {u : unit | rounded (Number (nearest (Bigint.add (Bigint.mul 100Z here) (Bigint.mul (Bigint.sub next here) r)) 10_000Z)) (Bigint.add (Bigint.mul (Bigint.sub 100Z r) here) (Bigint.mul r next)) 10_000Z} =
  let a = Bigint.add (Bigint.mul (Bigint.sub 100Z r) here) (Bigint.mul r next) in
  let _ : {u : unit | a = Bigint.add (Bigint.mul 100Z here) (Bigint.mul (Bigint.sub next here) r)} = () in nearest_told a 10_000Z; rounded_def (Number (nearest a 10_000Z)) a 10_000Z
let (way_none @ total) (here : Bigint.t) :
    {u : unit | rounded (Number (nearest here 100Z)) (Bigint.add (Bigint.mul (Bigint.sub 100Z 0Z) here) (Bigint.mul 0Z here)) 10_000Z} =
  let a = Bigint.add (Bigint.mul (Bigint.sub 100Z 0Z) here) (Bigint.mul 0Z here) in nearest_told here 100Z; is_nearest_def here 100Z (nearest here 100Z); is_nearest_def a 10_000Z (nearest here 100Z); rounded_def (Number (nearest here 100Z)) a 10_000Z
let (percent_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z}) : {u : unit | percent_says b k p (percentile b (map_of b q k) p)} =
  let m = map_of b q k in let f = percentile b m p in let n = known b m in
  begins_told b q k; tally_told b q k; percentile_def b m p; percent_says_def b k p f; is_nothing_def f;
  if Bigint.equal n 0Z then () else begin
    let s = in_order (listed b m 0) in let steps = Bigint.mul (Bigint.sub n 1Z) p in let c = Bigint.div steps 100Z in let r = Bigint.modulo steps 100Z in
    let _ : {u : unit | Bigint.( <= ) 0Z steps && Bigint.( <= ) steps (Bigint.mul 100Z (Bigint.sub n 1Z)) && Bigint.mul p (Bigint.sub n 1Z) = steps} = () in
    let _ : {u : unit | Bigint.sub steps (Bigint.mul 100Z c) = r && Bigint.( <= ) 0Z r && Bigint.( < ) r 100Z && Bigint.( <= ) 0Z c && Bigint.( < ) c n && (r = 0Z || Bigint.( < ) (Bigint.add c 1Z) n)} = () in
    rank_is b q k c; let here = Bigint.of_int (item s c) in
    if Bigint.equal r 0Z then way_none here
    else begin rank_is b q k (Bigint.add c 1Z); way_between here (Bigint.of_int (item s (Bigint.add c 1Z))) r end end
