(* What is left of the words that both statements use: digits, the list of pairs, and [is_near]. *)
open Bigint
open Shape_spec
open Point_laws
open Distance_laws
open Parity_laws
open Meet_spec
open Plain
open Plain_lists

(* {1 Digits}  Read from the left they give the number back; all are digits, and the first is 0 only when it is alone. *)

let[@def] rec reads (v : t) (l : t list) : t = match l with [] -> v | c :: rest -> reads (10Z * v + (c - 48Z)) rest
let[@def] rec digits_only (l : t list) : bool = match l with [] -> true | c :: rest -> 48Z <= c && c <= 57Z && digits_only rest
let rec (decimal_told @ total) (v : {v : t | 0Z <= v}) (rest : t list) :
    {u : unit | let l = Text_order.decimal v rest in reads 0Z l = reads v rest && digits_only l === digits_only rest && (match l with [] -> false | c :: _ -> (c = 48Z) === (v = 0Z))} =
  Text_order.decimal_def v rest;
  if v < 10Z then begin let c = 48Z + v in reads_def 0Z (c :: rest); digits_only_def (c :: rest) end
  else begin let c = 48Z + v mod 10Z in decimal_told (v / 10Z) (c :: rest); reads_def (v / 10Z) (c :: rest); digits_only_def (c :: rest) end
[@@decreases if v < 0Z then 0Z else v]
let (decimal_is @ total) (v : {v : t | 0Z <= v}) : {u : unit | let l = Text_order.decimal v [] in reads 0Z l = v && digits_only l && (match l with [] -> false | c :: _ -> (c = 48Z) === (v = 0Z))} = decimal_told v []; reads_def v []; digits_only_def []

(* {1 Pairs}  Body [i] and pond [j] are a pair exactly when they are in the lists and meet. *)

let rec (row_of_pairs @ total) (how : meet) (o : outline) (i : t) (ponds : outline list) (k : t) (more : pair list) (a : t) (b : t) :
    {u : unit | tied_to (pairs_of how o i ponds k more) a b === ((a = i && k <= b && b < k + amount ponds && meets how o (outline_with ponds (b - k + 1Z))) || tied_to more a b) && 0Z <= amount ponds} =
  pairs_of_def how o i ponds k more; amount_def ponds; outline_with_def ponds (b - k + 1Z); tied_to_def (pairs_of how o i ponds k more) a b;
  match ponds with [] -> () | p :: rest -> row_of_pairs how o i rest (k + 1Z) more a b; tied_to_def ({ body = i; pond = 0Z - k } :: pairs_of how o i rest (k + 1Z) more) a b
let rec (pairs_told @ total) (how : meet) (bodies : outline list) (k : t) (ponds : outline list) (i : t) (j : t) :
    {u : unit | tied_to (pairs how bodies k ponds) i j === (k <= i && i < k + amount bodies && 1Z <= j && j <= amount ponds && meets how (outline_with bodies (i - k + 1Z)) (outline_with ponds j)) && 0Z <= amount bodies} =
  pairs_def how bodies k ponds; amount_def bodies; outline_with_def bodies (i - k + 1Z); tied_to_def [] i j;
  match bodies with [] -> () | o :: rest -> pairs_told how rest (k + 1Z) ponds i j; row_of_pairs how o k ponds 1Z (pairs how rest (k + 1Z) ponds) i j

(* {1 Near an edge}  Some point of the edge is at most [reach] mm away. The point is (x / n, y / n), and everything is in units of 10^-15 mm times [n]. *)

let[@def transparent] reach_units (reach : t) (n : t) : t = n * reach * 1_000_000_000_000_000Z
let (near_by @ total) (kx : t) (ky : t) (reach : t) (n : t) (e : edge) (x : t) (y : t) (k : t)
    (m : {m : t | on_way k m && (let g = on_ground kx ky n e in square (m * (kx * x) - x_at g k m) + square (m * (ky * y) - y_at g k m) <= square (m * reach_units reach n))}) : {u : unit | is_near kx ky reach n e x y} =
  is_near_def kx ky reach n e x y; within_by (on_ground kx ky n e) (reach_units reach n) (kx * x) (ky * y) k m
let (near_point @ total) (kx : t) (ky : t) (reach : {r : t | 0Z <= r}) (n : {n : t | 0Z < n}) (e : edge) (x : t) (y : {y : t | is_near kx ky reach n e x y}) :
    {s : Point_laws.spot | on_way s.k s.n && (let g = on_ground kx ky n e in square (s.n * (kx * x) - x_at g s.k s.n) + square (s.n * (ky * y) - y_at g s.k s.n) <= square (s.n * reach_units reach n))} =
  ghost_ (is_near_def kx ky reach n e x y; not_below n reach); foot (on_ground kx ky n e) (reach_units reach n) (kx * x) (ky * y)
