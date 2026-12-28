(* A tool: the mean of the cells of a coarse grid over a zone.

   A zone has two lists of cells: those with their centre inside, and those that it touches. The cells
   of the first list with a value count, each the same. Only if none of them has a value, those of the
   second list with a value count, each the same or by its share. *)
open Values
open Exact

type column = int iarray

(* The shares belong to [touched], place by place. They count when [by_share] is set. *)
type zone = { centre : column; touched : column; share : column; by_share : bool }

(* {1 Definition}  [value c] is the value of cell [c], and may be missing. *)

(* One of the first [n] cells has a value. *)
let[@def] rec some (value : series @ total stateless) (cells : column) (n : int) = 0 < n && (present (value (item cells (n - 1))) || some value cells (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] factor (z : zone) (centre : bool) (i : int) = if not centre && z.by_share then item z.share i else 1

(* The factors, and the values times their factors, of the first [n] cells with a value. *)
let[@def] rec weight (z : zone) (centre : bool) (value : series @ total stateless) (cells : column) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (weight z centre value cells (n - 1)) (if present (value (item cells (n - 1))) then Bigint.of_int (factor z centre (n - 1)) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec amount (z : zone) (centre : bool) (value : series @ total stateless) (cells : column) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (amount z centre value cells (n - 1))
    (if present (value (item cells (n - 1))) then Bigint.mul (Bigint.of_int (value (item cells (n - 1)))) (Bigint.of_int (factor z centre (n - 1))) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The mean of one list, times [up] / [down], rounded once. *)
let[@def] mean_of (z : zone) (centre : bool) (value : series @ total stateless) (cells : column) (up : Bigint.t) (down : Bigint.t) =
  let n = Iarray.length cells in
  whole (R.r (Bigint.mul up (amount z centre value cells n)) (Bigint.mul down (weight z centre value cells n)))

let[@def] mean (z : zone) (value : series @ total stateless) (up : Bigint.t) (down : Bigint.t) =
  if some value z.centre (Iarray.length z.centre) then mean_of z true value z.centre up down
  else if some value z.touched (Iarray.length z.touched) then mean_of z false value z.touched up down
  else -1_000_000_000_000

(* {1 Laws} *)

let rec (some_at @ total) (value : series @ total stateless) (cells : column) (n : int) (i : {i : int | 0 <= i && i < n && present (value (item cells i))}) : {u : unit | some value cells n} =
  some_def value cells n; if i = n - 1 then () else some_at value cells (n - 1) i
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (which @ total) (value : series @ total stateless) (cells : column) (n : {n : int | some value cells n}) : {i : int | 0 <= i && i < n && present (value (item cells i))} =
  some_def value cells n; if present (value (item cells (n - 1))) then n - 1 else which value cells (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Only the values of the cells in the two lists matter. *)
let rec (same_list @ total) (z : zone) (centre : bool) (f : series @ total stateless) (g : series @ total stateless) (cells : column) (n : int)
    (fact : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | f (item cells i) = g (item cells i)}) @ total) :
    {u : unit | some f cells n = some g cells n && weight z centre f cells n = weight z centre g cells n && amount z centre f cells n = amount z centre g cells n} =
  some_def f cells n; some_def g cells n; weight_def z centre f cells n; weight_def z centre g cells n; amount_def z centre f cells n; amount_def z centre g cells n;
  if 0 < n then begin fact (n - 1); same_list z centre f g cells (n - 1) (fun i -> fact i) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (same @ total) (z : zone) (f : series @ total stateless) (g : series @ total stateless) (up : Bigint.t) (down : Bigint.t)
    (first : ((i : {i : int | 0 <= i && i < Iarray.length z.centre}) -> {u : unit | f (item z.centre i) = g (item z.centre i)}) @ total)
    (second : ((i : {i : int | 0 <= i && i < Iarray.length z.touched}) -> {u : unit | f (item z.touched i) = g (item z.touched i)}) @ total) : {u : unit | mean z f up down = mean z g up down} =
  let nc = Iarray.length z.centre in let nt = Iarray.length z.touched in
  mean_def z f up down; mean_def z g up down; mean_of_def z true f z.centre up down; mean_of_def z true g z.centre up down;
  mean_of_def z false f z.touched up down; mean_of_def z false g z.touched up down;
  same_list z true f g z.centre nc (fun i -> first i); same_list z false f g z.touched nt (fun i -> second i)

let (product @ total) (v : int) (top : {t : int | v <= t}) (f : {f : int | 0 <= f}) :
    {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.of_int v) (Bigint.of_int f)) (Bigint.mul (Bigint.of_int top) (Bigint.of_int f)) && (v < 0 || Bigint.( <= ) 0Z (Bigint.mul (Bigint.of_int v) (Bigint.of_int f)))} =
  let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul (Bigint.sub (Bigint.of_int top) (Bigint.of_int v)) (Bigint.of_int f))} = () in ()

(* Each factor is at least 1, so the weight is above 0 as soon as one cell has a value, and with values
   from 0 to [top] the amount is at most [top] times the weight. *)
let rec (sizes @ total) (z : zone) (centre : bool) (value : series @ total stateless) (top : int) (cells : column) (n : int)
    (fits : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 1 <= factor z centre i && (not (present (value (item cells i))) || (0 <= value (item cells i) && value (item cells i) <= top))}) @ total) :
    {u : unit | (if some value cells n then Bigint.( <= ) 1Z (weight z centre value cells n) else weight z centre value cells n = 0Z) && Bigint.( <= ) 0Z (amount z centre value cells n)
      && Bigint.( <= ) (amount z centre value cells n) (Bigint.mul (Bigint.of_int top) (weight z centre value cells n))} =
  some_def value cells n; weight_def z centre value cells n; amount_def z centre value cells n;
  if 0 < n then begin
    fits (n - 1); sizes z centre value top cells (n - 1) (fun i -> fits i);
    let v = value (item cells (n - 1)) in let f = factor z centre (n - 1) in
    if present v then product v top f else ()
  end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Code} *)

type sums = { s : Bigint.t; w : Bigint.t; any : bool }

let rec (add_up @ total) (z : zone) (centre : bool) (values : column) (cells : column) (i : {i : int | 0 <= i && i <= Iarray.length cells})
    (s : {s : Bigint.t | s = amount z centre (item values) cells i}) (w : {w : Bigint.t | w = weight z centre (item values) cells i}) (any : {b : bool | b = some (item values) cells i}) :
    {t : sums | let n = Iarray.length cells in t.s = amount z centre (item values) cells n && t.w = weight z centre (item values) cells n && t.any = some (item values) cells n} =
  if i = Iarray.length cells then { s; w; any }
  else begin
    let v = get values (get cells i) in
    ghost_ (some_def (item values) cells (i + 1); weight_def z centre (item values) cells (i + 1); amount_def z centre (item values) cells (i + 1));
    if v = -1_000_000_000_000 then add_up z centre values cells (i + 1) s w any
    else begin
      let f = Bigint.of_int (factor z centre i) in
      add_up z centre values cells (i + 1) (Bigint.add s (Bigint.mul (Bigint.of_int v) f)) (Bigint.add w f) true
    end
  end
[@@decreases let i : int = i in Iarray.length cells - i]

let (sums @ total) (z : zone) (centre : bool) (values : column) (cells : column) :
    {t : sums | let n = Iarray.length cells in t.s = amount z centre (item values) cells n && t.w = weight z centre (item values) cells n && t.any = some (item values) cells n} =
  ghost_ (some_def (item values) cells 0; weight_def z centre (item values) cells 0; amount_def z centre (item values) cells 0);
  add_up z centre values cells 0 0Z 0Z false

(* The values of all cells stand in an array. *)
let (zone_mean @ total) (z : zone) (values : column) (up : Bigint.t) (down : Bigint.t) : {v : int | v = mean z (item values) up down} =
  ghost_ (mean_def z (item values) up down; mean_of_def z true (item values) z.centre up down; mean_of_def z false (item values) z.touched up down);
  let c = sums z true values z.centre in
  if c.any then whole (R.r (Bigint.mul up c.s) (Bigint.mul down c.w))
  else begin
    let t = sums z false values z.touched in
    if t.any then whole (R.r (Bigint.mul up t.s) (Bigint.mul down t.w)) else -1_000_000_000_000
  end

(* {1 The mean in products}  For any values, and any [up] and [down] with [down] above 0. Each share that counts has
   to be at least 1, and the mean has to be a number of 63 bits: beyond that [mean] is 0. *)

let[@def] is_mean (v : int) (s : Bigint.t) (w : Bigint.t) (up : Bigint.t) (down : Bigint.t) =
  let a = Bigint.mul 2Z (Bigint.mul up s) in let b = Bigint.mul down w in let q = Bigint.mul (Bigint.mul 2Z (Bigint.of_int v)) b in
  Bigint.( < ) 0Z w && Bigint.( <= ) q (Bigint.add a b) && Bigint.( < ) (Bigint.add a b) (Bigint.add q (Bigint.mul 2Z b))

let[@def] in_63_bits (a : Bigint.t) (b : Bigint.t) = Bigint.( <= ) (-4_611_686_018_427_387_904Z) (R.r a b) && Bigint.( <= ) (R.r a b) 4_611_686_018_427_387_903Z

let rec (weighs @ total) (z : zone) (centre : bool) (value : series @ total stateless) (cells : column) (n : int)
    (one : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 1 <= factor z centre i}) @ total) :
    {u : unit | Bigint.( <= ) 0Z (weight z centre value cells n) && (not (some value cells n) || Bigint.( <= ) 1Z (weight z centre value cells n))} =
  some_def value cells n; weight_def z centre value cells n;
  if 0 < n then begin one (n - 1); weighs z centre value cells (n - 1) (fun i -> one i) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (mean_told @ total) (z : zone) (value : series @ total stateless) (up : Bigint.t) (down : {d : Bigint.t | Bigint.( < ) 0Z d})
    (shares : ((i : {i : int | 0 <= i && i < Iarray.length z.touched}) -> {u : unit | not z.by_share || 1 <= item z.share i}) @ total) :
    {u : unit | let v = mean z value up down in let nc = Iarray.length z.centre in let nt = Iarray.length z.touched in
      let sc = amount z true value z.centre nc in let wc = weight z true value z.centre nc in let st = amount z false value z.touched nt in let wt = weight z false value z.touched nt in
      if some value z.centre nc then not (in_63_bits (Bigint.mul up sc) (Bigint.mul down wc)) || is_mean v sc wc up down
      else if some value z.touched nt then not (in_63_bits (Bigint.mul up st) (Bigint.mul down wt)) || is_mean v st wt up down
      else v = -1_000_000_000_000} =
  mean_def z value up down;
  let (part @ total) (centre : bool) (cells : column) (one : ((i : {i : int | 0 <= i && i < Iarray.length cells}) -> {u : unit | 1 <= factor z centre i}) @ total) :
      {u : unit | let n = Iarray.length cells in let s = amount z centre value cells n in let w = weight z centre value cells n in
        not (some value cells n) || not (in_63_bits (Bigint.mul up s) (Bigint.mul down w)) || is_mean (mean_of z centre value cells up down) s w up down} =
    let n = Iarray.length cells in let s = amount z centre value cells n in let w = weight z centre value cells n in
    weighs z centre value cells n (fun i -> one i); mean_of_def z centre value cells up down;
    let a = Bigint.mul up s in let b = Bigint.mul down w in
    in_63_bits_def a b; is_mean_def (mean_of z centre value cells up down) s w up down;
    if some value cells n && in_63_bits a b then begin
      let _ : {u : unit | Bigint.( < ) 0Z b} = () in R.says a b; whole_says (R.r a b) end else () in
  part true z.centre (fun i -> factor_def z true i); part false z.touched (fun i -> factor_def z false i; shares i)
