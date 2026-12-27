(* The same figures said another way, for laws that find a mistake which the definition and the
   code have in common. Nothing here uses a column of [Tables] or a definition of [Figures] in
   what it says: a sum goes over the lines of a table from the first to the last, and a share is
   an inequality. *)
open Tables
open Figures

(* {1 Sums over the lines of a table} *)

(* [f] of the lines from place [i] on, added up. [f] gets the place and the line. *)
let[@def] rec from : ('a : immutable_data). (int -> 'a -> int) @ total stateless -> 'a iarray @ immutable total -> int -> int =
  fun f a i ->
  if 0 <= i && i < Iarray.length a then (match Vox_iarray.at a i with Some x -> f i x | None -> 0) + from f a (i + 1) else 0
[@@decreases let i : int = i in let n : int = Iarray.length a in if 0 <= i && i < n then n - i else 0]

(* The sum of the first [i] lines by key and the rest by [from] are the whole sum. *)
let rec (both_ways @ total) : ('a : immutable_data). (f : (int -> 'a -> int)) @ total stateless -> (a : 'a iarray) @ immutable total ->
    (key : (int -> int)) @ total stateless -> (value : (int -> int)) @ total stateless -> (k : int) ->
    (i : {i : int | 0 <= i && i <= Iarray.length a}) ->
    (fact : ((j : {j : int | 0 <= j && j < Iarray.length a}) ->
      {u : unit | match Vox_iarray.at a j with Some x -> f j x = (if key j = k then value j else 0) | None -> false})) @ total ->
    {u : unit | By_key.sum key value k i + from f a i = By_key.sum key value k (Iarray.length a)} =
  fun f a key value k i fact ->
  from_def f a i;
  if i < Iarray.length a then begin fact i; By_key.sum_def key value k (i + 1); both_ways f a key value k (i + 1) (fun j -> fact j) end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let (sum_from @ total) : ('a : immutable_data). (f : (int -> 'a -> int)) @ total stateless -> (a : 'a iarray) @ immutable total ->
    (key : (int -> int)) @ total stateless -> (value : (int -> int)) @ total stateless -> (k : int) ->
    (fact : ((j : {j : int | 0 <= j && j < Iarray.length a}) ->
      {u : unit | match Vox_iarray.at a j with Some x -> f j x = (if key j = k then value j else 0) | None -> false})) @ total ->
    {u : unit | By_key.sum key value k (Iarray.length a) = from f a 0} =
  fun f a key value k fact ->
  By_key.sum_def key value k 0; both_ways f a key value k 0 (fun j -> fact j)

(* Lines with 0 and 1 add up to 0 only when all have 0. *)
let rec (none_there @ total) : ('a : immutable_data). (f : (int -> 'a -> int)) @ total stateless -> (a : 'a iarray) @ immutable total -> (i : {i : int | 0 <= i && i <= Iarray.length a}) ->
    (fact : ((j : {j : int | 0 <= j && j < Iarray.length a}) -> {u : unit | match Vox_iarray.at a j with Some x -> f j x = 0 | None -> false})) @ total ->
    {u : unit | from f a i = 0} =
  fun f a i fact ->
  from_def f a i; if i < Iarray.length a then begin fact i; none_there f a (i + 1) (fun j -> fact j) end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let rec (one_there @ total) : ('a : immutable_data). (f : (int -> 'a -> int)) @ total stateless -> (a : 'a iarray) @ immutable total ->
    (at : int) -> (i : {i : int | 0 <= i && i <= Iarray.length a}) ->
    (fact : ((j : {j : int | 0 <= j && j < Iarray.length a}) -> {u : unit | match Vox_iarray.at a j with Some x -> (f j x = 0 || f j x = 1) && (j <> at || f j x = 1) | None -> false})) @ total ->
    {u : unit | 0 <= from f a i && from f a i <= Iarray.length a - i && (not (i <= at && at < Iarray.length a) || 1 <= from f a i)} =
  fun f a at i fact ->
  from_def f a i; if i < Iarray.length a then begin fact i; one_there f a at (i + 1) (fun j -> fact j) end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

(* {1 Best lines} *)

(* No line with the key has a better score, and of those with the same score none has a smaller
   name. *)
let rec (best_means @ total) (largest : bool) (key : (int -> int) @ total stateless) (score : (int -> int) @ total stateless) (name : (int -> int) @ total stateless)
    (k : int) (n : {n : int | 0 <= n}) (i : {i : int | 0 <= i && i < n && key i = k && 0 <= score i}) :
    {u : unit | let b = Keyed.best largest key score name k n in
      0 <= b && b < n && key b = k && 0 <= score b && (if largest then score i <= score b else score b <= score i) && (score i <> score b || name b <= name i)} =
  Keyed.best_def largest key score name k n; Keyed.best_range largest key score name k n; Keyed.best_range largest key score name k (n - 1);
  let b = Keyed.best largest key score name k (n - 1) in
  Keyed.better_def largest score name (n - 1) b;
  if i = n - 1 then () else best_means largest key score name k (n - 1) i
[@@decreases let n : int = n in n]

(* {1 Shares} *)

module Exact = struct
  open Bigint
  (* q <= 10,000 * a / b < q + 1 *)
  let[@def] hundredths (a : int) (b : int) (q : int) =
    of_int q * of_int b <= of_int 10_000 * of_int a && of_int 10_000 * of_int a < (of_int q + of_int 1) * of_int b
  (* q <= a * b / d < q + 1 *)
  let[@def] quotient (a : int) (b : int) (d : int) (q : int) =
    of_int q * of_int d <= of_int a * of_int b && of_int a * of_int b < (of_int q + of_int 1) * of_int d
end

(* [P(a, b)]. *)
let[@def] share (a : int) (b : int) (q : int) =
  if a = -1 || b = -1 || b = 0 then q = -1 else 0 <= q && Exact.hundredths a b q

let (share_means @ total) (a : {a : int | -1 <= a && a <= 400_000_000_000_000}) (b : {b : int | -1 <= b}) (q : {q : int | is_share a b q}) :
    {u : unit | share a b q} =
  is_share_def a b q; share_def a b q; Exact.hundredths_def a b q;
  Shares.is_share_def Rounding.Down Shares.Per_ten_thousand a b (-1) q;
  Shares.scaled_def Shares.Per_ten_thousand a;
  if a = -1 || b = -1 || b = 0 then () else begin
    Rounding.rounds_def Rounding.Down (Shares.scaled Shares.Per_ten_thousand a) b q; Rounding.Exact.down_def (Shares.scaled Shares.Per_ten_thousand a) b q
  end

let (floor_means @ total) (a : {a : int | 0 <= a && a <= 1_000_000_000}) (b : {b : int | 0 <= b && b <= 1_001_000_000}) (d : {d : int | 0 < d}) :
    {u : unit | Exact.quotient a b d (floor a b d) && 0 <= floor a b d} =
  Bounds.floor_is a b d; Bounds.Exact.is_floor_def a b d (floor a b d); Exact.quotient_def a b d (floor a b d)
