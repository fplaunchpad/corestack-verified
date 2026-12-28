(* The sums, the share, the mean and the smallest value: the definition, which adds from pixel i to the end, and the second statement, which adds the first i. *)
open Number_spec
open Pixel_spec
open Question_spec
open Question_code
open Plain
open Layout_laws

(* What one sum of the definition is in the second statement. *)
let[@def] same_part (t : term) (p : part) : bool @ ghost = ghost_ (
  match t with Pixels -> p === Tally | All -> p === Everything | Known -> p === Counted | Products -> p === Product | Of_code c -> c <> missing && p === With (Bigint.of_int c))
let (adds_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (t : term) (p : {p : part | same_part t p}) (i : {i : int | 0 <= i && i < (map_of b q k).n}) :
    {u : unit | term_of b (map_of b q k) t i = adds b k p i} =
  pixel_told b q k i; let m = map_of b q k in same_part_def t p; pixel_is_def b q k i; term_of_def b m t i; adds_def b k p i;
  match t with Products -> (let v = seen b m i in let w = weight b m i in let _ : {u : unit | v = missing || (value_at b k i = Bigint.of_int v && weight_at b k i = Bigint.of_int w)} = () in ()) | _ -> ()
let rec (sum_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (t : term) (p : {p : part | same_part t p}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | Bigint.add (total b k p i) (sum b (map_of b q k) t i) = sum b (map_of b q k) t 0} =
  let m = map_of b q k in total_def b k p i;
  if 0 < i then begin adds_told b q k t p (i - 1); sum_told b q k t p (i - 1); sum_def b m t (i - 1) end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (whole_sum @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (t : term) (p : {p : part | same_part t p}) : {u : unit | of_map b k p = sum b (map_of b q k) t 0} =
  begins_told b q k; let m = map_of b q k in of_map_def b k p; sum_told b q k t p m.n; sum_def b m t m.n

(* {1 Division to the nearest} *)

let (nearest_told @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) : {u : unit | is_nearest a d (nearest a d)} =
  nearest_def a d; is_nearest_def a d (nearest a d); let e = Bigint.mul 2Z d in let c = Bigint.add (Bigint.mul 2Z a) d in let m = Bigint.div c e in
  let _ : {u : unit | c = Bigint.add (Bigint.mul e m) (Bigint.modulo c e) && Bigint.( <= ) 0Z (Bigint.modulo c e) && Bigint.( < ) (Bigint.modulo c e) e} = () in
  let _ : {u : unit | Bigint.mul e m = Bigint.mul 2Z (Bigint.mul d m)} = () in ()
let (nearest_one @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) (m : {m : Bigint.t | is_nearest a d m}) (n : {n : Bigint.t | is_nearest a d n}) : {u : unit | m = n} =
  is_nearest_def a d m; is_nearest_def a d n;
  if Bigint.( < ) m n then begin let _ : {u : unit | Bigint.( <= ) (Bigint.add (Bigint.mul d m) d) (Bigint.mul d n)} = () in () end
  else if Bigint.( < ) n m then begin let _ : {u : unit | Bigint.( <= ) (Bigint.add (Bigint.mul d n) d) (Bigint.mul d m)} = () in () end else ()

(* {1 Count, share and mean} *)

(* The weights are 1 or more, so that a sum of weights is not 0 when a pixel is in it. *)
let rec (grows @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | Bigint.( <= ) (Bigint.of_int i) (total b k Everything i) && Bigint.( <= ) 0Z (total b k Tally i) && Bigint.( <= ) (total b k Tally i) (total b k Counted i)} =
  total_def b k Everything i; total_def b k Tally i; total_def b k Counted i;
  if 0 < i then begin let j = i - 1 in grows b q k j; pixel_told b q k j; pixel_is_def b q k j; adds_def b k Everything j; adds_def b k Tally j; adds_def b k Counted j end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (tally_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) :
    {u : unit | let m = map_of b q k in of_map b k Tally = known b m && of_map b k Counted = sum b m Known 0 && of_map b k Everything = sum b m All 0 && of_map b k Product = sum b m Products 0 && pixels b k = m.n && 0 <= m.n
      && Bigint.( <= ) 0Z (known b m) && Bigint.( <= ) (known b m) (sum b m Known 0) && Bigint.( <= ) (Bigint.of_int m.n) (sum b m All 0)} =
  let m = map_of b q k in begins_told b q k; known_def b m; same_part_def Pixels Tally; same_part_def Known Counted; same_part_def All Everything; same_part_def Products Product;
  whole_sum b q k Pixels Tally; whole_sum b q k Known Counted; whole_sum b q k All Everything; whole_sum b q k Products Product; grows b q k m.n;
  of_map_def b k Tally; of_map_def b k Counted; of_map_def b k Everything
let (share_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) : {u : unit | share_says b k (share b (map_of b q k))} =
  tally_told b q k; let m = map_of b q k in let f = share b m in share_def b m; share_says_def b k f; is_nothing_def f;
  if m.n = 0 then () else begin let a = Bigint.mul 1_000_000Z (sum b m Known 0) in let d = sum b m All 0 in rounded_def f a d; nearest_told a d end
let (mean_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) : {u : unit | mean_says b k (mean b (map_of b q k))} =
  tally_told b q k; let m = map_of b q k in let f = mean b m in mean_def b m; mean_says_def b k f; is_nothing_def f;
  if Bigint.equal (known b m) 0Z then () else begin let a = sum b m Products 0 in let d = Bigint.mul 100Z (sum b m Known 0) in rounded_def f a d; nearest_told a d end
