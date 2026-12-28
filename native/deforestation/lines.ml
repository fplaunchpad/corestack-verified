(* The sums of [By_key] for keys and values that are calculated for each line and are not stored.

   [is n k v] is the caller's name for "[v] is the sum for the key [k] over the first [n] lines", and
   [means] proves that it is that. Vox does not see that a definition with functions among its
   arguments is the same function in two places, so one definition for all keys does not do. *)
open Borrow_iarray

(* The sum for every key from 0 to the length of [t]. [f] and [g] calculate the key and the value. *)
let (sums @ total) (is : (int -> (int -> int -> bool) @ total) @ total stateless) (key : (int -> int) @ total stateless) (value : (int -> int) @ total stateless)
    (means : ((n : int) -> (k : int) -> (v : int) -> {u : unit | (is n) k v = (v = By_key.sum key value k n)}) @ total)
    (n : {n : int | 0 <= n})
    (f : ((i : {i : int | 0 <= i && i < n}) -> {k : int | k = key i}) @ total stateless)
    (g : ((i : {i : int | 0 <= i && i < n}) -> {v : int | v = value i}) @ total)
    (t : int iarray) :
    {r : int iarray | Iarray.length r = Iarray.length t && Fill.every (is n) r 0 (Iarray.length t)} =
  let m = Iarray.length t in
  let zero = Fill.tabulate (is 0) m (fun k -> ghost_ (means 0 k 0; By_key.sum_def key value k 0); 0) t in
  Owned_array.into_iarray (By_key.pass is key n f
    (fun i k v ->
      let r = v + g i in
      ghost_ (means i k v; means (i + 1) k r; By_key.sum_def key value k (i + 1));
      r)
    (fun i k v -> means i k v; means (i + 1) k v; By_key.sum_def key value k (i + 1))
    m 0 (Owned_array.of_iarray zero))
