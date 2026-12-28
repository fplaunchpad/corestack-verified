(* Small tools that the entries share: a check of an array against [Fill.every], and products. *)
open Values

(* Whether [ok] holds from place [i] on, when [f] decides it for one place. *)
let rec (check @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (a : 'a iarray) @ immutable total ->
    (f : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {b : bool | b = ok i (Iarray.Refined.get a i)})) @ total ->
    (i : {i : int | 0 <= i && i <= Iarray.length a}) -> {b : bool | b = Fill.every ok a i (Iarray.length a)} =
  fun ok a f i ->
  ghost_ (Fill.every_def ok a i (Iarray.length a));
  if i = Iarray.length a then true
  else begin
    ghost_ (Vox_iarray.at_get a i);
    if f i then check ok a f (i + 1) else false
  end
[@@decreases let i : int = i in let n : int = Iarray.length a in if i < n then n - i else 0]
