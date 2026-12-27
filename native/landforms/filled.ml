(* Arrays with a proved value at every place. The compiler knows what [Iarray.append] and a literal hold, and of
   [Iarray.init] only the length. So an array is put together from its two halves. *)

module type Rule = sig
  type key : immutable_data
  type elem : immutable_data
  val test : key @ immutable total -> int -> elem @ immutable total -> bool @@ total
end
type count = {n : int | 0 <= n && n <= 100_000}
(* [P.test k i v]: [v] is right at place [i], for the case [k]. *)
module Filled (P : Rule) = struct
  let[@def] good (k : P.key @ immutable total) (first : int) (a : P.elem iarray @ immutable total) (i : int) =
    if 0 <= i && i < Iarray.length a then
      let j : {i : int | 0 <= i && i < Iarray.length a} = i in
      P.test k (first + i) (Iarray.Refined.get a j)
    else false

  (* [a] is right at its first [n] places, which are the places from [first] on of the whole. *)
  let[@def] rec all (k : P.key @ immutable total) (first : int) (a : P.elem iarray @ immutable total) (n : int) =
    if 0 < n then good k first a (n - 1) && all k first a (n - 1) else true
  [@@decreases let n : int = n in if 0 < n then n else 0]

  let rec (at @ total) (k : P.key) (first : int) (a : P.elem iarray) (n : {n : int | 0 <= n && all k first a n})
      (i : {i : int | 0 <= i && i < n}) : {u : unit | good k first a i} =
    all_def k first a n;
    if i = n - 1 then () else at k first a (n - 1) i
  [@@decreases let n : int = n in n]

  let rec (all_when @ total) (k : P.key) (first : int) (a : P.elem iarray) (n : {n : int | 0 <= n})
      (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | good k first a i}) @ total) : {u : unit | all k first a n} =
    all_def k first a n;
    if n = 0 then () else begin
      let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
      let (fewer @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | good k first a i} = each i in
      all_when k first a m fewer; each m
    end
  [@@decreases let n : int = n in n]

  (* Two arrays one after the other. *)
  let join (k : P.key) (first : count) (a : P.elem iarray) (m : {m : count | m = Iarray.length a && all k first a m})
      (b : P.elem iarray) (n : {n : count | n = Iarray.length b && first + m + n <= 100_000 && all k (first + m) b n}) :
      {c : P.elem iarray | Iarray.length c = m + n && all k first c (m + n)} =
    let c = Iarray.append a b in
    ghost_ (
      let both : {w : int | w = m + n && 0 <= w} = m + n in
      let (each @ total) (i : {i : int | 0 <= i && i < both}) : {u : unit | good k first c i} =
        good_def k first c i;
        if i < m then begin at k first a m i; good_def k first a i end
        else begin at k (first + m) b n (i - m); good_def k (first + m) b (i - m) end in
      all_when k first c both each);
    c

  let single (k : P.key) (first : count) (v : {v : P.elem | P.test k first v}) :
      {a : P.elem iarray | Iarray.length a = 1 && all k first a 1} =
    let a = [: v :] in
    ghost_ (all_def k first a 1; good_def k first a 0; all_def k first a 0);
    a

  (* The places [first] to [first + n - 1] of an array of length [size], by halves. *)
  let rec fill (k : P.key) (size : count) (make : (i : {i : int | 0 <= i && i < size}) -> {v : P.elem | P.test k i v})
      (first : count) (n : {n : count | first + n <= size}) : {a : P.elem iarray | Iarray.length a = n && all k first a n} =
    if n = 0 then begin let a = [: :] in ghost_ (all_def k first a 0); a end
    else if n = 1 then single k first (make first)
    else begin
      let m = Int.Refined.div n 2 in
      join k first (fill k size make first m) m (fill k size make (first + m) (n - m)) (n - m)
    end
end
