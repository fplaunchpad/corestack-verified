(* Each function uses other operations of the compiler. test_ops.sh runs them in
   the native program and in WebAssembly on the same numbers. *)
type t = Zero | One of int | Two of int * int | Three of { a : int; b : t }

let arith (a : int) (b : int) = [a + b; a - b; a * b; -a; a land b; a lor b; a lxor b; lnot a; succ a; abs b]
let consts (a : int) = [a / 7; a mod 7; a / 1000; a mod 1000; a / -3; a / 8; a mod 8; a / 25_400_000; a * 1_000_003; a / 2; a / 3600]
let divide (a : int) (b : int) = if b = 0 then [] else [a / b; a mod b]
let shifts (a : int) (b : int) = let s = b land 63 in if s > 62 then [] else [a lsl s; a lsr s; a asr s; a lsl 3; a asr 62; a lsr 1]
let compare_all (a : int) (b : int) = [Bool.to_int (a < b); Bool.to_int (a <= b); Bool.to_int (a = b); Bool.to_int (a <> b); (if a > b then a else b); (if a >= b then 1 else 0)]
let rec build (n : int) (x : int) = if n <= 0 then Zero else if n land 3 = 1 then Two (x, n) else if n land 3 = 2 then One (x * n) else Three { a = x - n; b = build (n - 1) (x * 31 + n) }
let rec total (t : t) = match t with Zero -> 17 | One a -> a | Two (a, b) -> a - 2 * b | Three { a; b } -> a lxor total b
let blocks (a : int) (b : int) = let n = b land 31 in [total (build n a); total (build (4 * n + 3) a)]
let table : int iarray = [: 3; -1; 4_000_000_000_000; 1; 5; -9; 2; 6 :]
let small (a : int) (b : int) = [Iarray.get table (a land 7) + Iarray.get table (b land 7);
  (match a land 7 with 0 -> 11 | 1 -> b | 2 -> 13 | 3 -> a | 4 -> a + b | 5 -> 3 | 6 -> -1 | _ -> 0)]
let pair (a : int) (b : int) : #(int * int * int) = if a < b then #(b, a, a + b) else #(a - b, 7, b)
let rec loop (i : int) (a : int) (b : int) = if i = 0 then #(a, b, i) else loop (i - 1) b (a + b)
let triples (a : int) (b : int) = let #(x, y, z) = pair a b in let #(p, q, _) = loop (a land 63) x y in [x; y; z; p; q]

let all (a : int) (b : int) = [arith a b; consts a; divide a b; shifts a b; compare_all a b; blocks a b; small a b; triples a b]
