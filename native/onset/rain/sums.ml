(* Sums of a function over whole numbers. *)

(* f a + f (a + 1) + ... + f (b - 1). *)
let[@def] rec sum : (int -> int) @ total -> int -> int -> int = fun f a b -> if 0 <= a && a < b then f a + sum f (a + 1) b else 0
[@@decreases let a : int = a in let b : int = b in if 0 <= a && a < b then b - a else 0]

let rec (split @ total) : (f : (int -> int)) @ total -> (a : {a : int | 0 <= a}) -> (m : {m : int | a <= m}) -> (b : {b : int | m <= b}) ->
    {u : unit | sum f a b = sum f a m + sum f m b} =
  fun f a m b ->
  sum_def f a b; sum_def f a m;
  if a < m then split f (a + 1) m b else ()
[@@decreases let a : int = a in let m : int = m in m - a]

(* Two functions that agree from [a] to [b] have one sum. *)
let rec (same @ total) : (f : (int -> int)) @ total -> (g : (int -> int)) @ total -> (a : {a : int | 0 <= a}) -> (b : int) ->
    (fact : ((i : {i : int | a <= i && i < b}) -> {u : unit | f i = g i})) @ total -> {u : unit | sum f a b = sum g a b} =
  fun f g a b fact ->
  sum_def f a b; sum_def g a b;
  if a < b then begin fact a; same f g (a + 1) b (fun i -> fact i) end else ()
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

(* The sum is worked out from the last to the first. *)
let rec (total @ total) : (f : (int -> int)) @ total ghost -> (a : {a : int | 0 <= a}) -> (b : int) -> (value : ((i : {i : int | a <= i && i < b}) -> {v : int | v = f i})) @ total ->
    (i : {i : int | a <= i && (i <= b || i = a)}) -> (s : {s : int | s = sum f i b}) -> {s : int | s = sum f a b} =
  fun f a b value i s ->
  if i = a then s else begin ghost_ (sum_def f (i - 1) b); total f a b value (i - 1) (s + value (i - 1)) end
[@@decreases let a : int = a in let i : int = i in i - a]
