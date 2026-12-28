(* The code that says which cells are kept, and gives them their numbers. *)
open Input_spec
open Input
open Rule_spec
open Cells
open Sums
open Borrow_iarray

(* [a] has the size of each cell. *)
let[@def] has_sizes (b : bytes) (a : int iarray) = summed { b; w = Sizes; i = pixels b } a

let[@inline] (size_of @ total) (b : bytes @ ghost) (a : {a : int iarray | has_sizes b a}) (c : {c : int | 0 <= c && c < cells b}) : {v : int | v = size b c} =
  ghost_ (has_sizes_def b a; size_def b c; of_cell_def Sizes c); item (ghost_ b) (ghost_ Sizes) a c
let (size_is @ total) (b : accepted) (c : int) : {u : unit | 0 <= size b c && size b c <= 16_777_216} = accepted_is b; size_def b c; count_is b (Size c)

type tops = { top_ : int; found_ : int }
let rec (tops_of @ total) (b : accepted @ ghost) (a : {a : int iarray | has_sizes b a}) (n : {n : int | n = cells b}) (i : {i : int | 0 <= i && i <= n})
    (l : {l : int | l = largest b i}) (f : {f : int | f = found b i}) : {t : tops | t.top_ = top b && t.found_ = found b n} =
  if i = n then (ghost_ (top_def b); { top_ = l; found_ = f }) else begin
    ghost_ (largest_def b (i + 1); found_def b (i + 1); cells_is b; accepted_is b);
    let v = size_of (ghost_ b) a i in tops_of (ghost_ b) a n (i + 1) (if l < v then v else l) (if 1 <= v then f + 1 else f) end
[@@decreases let n : int = n in let i : int = i in n - i]

(* The largest size does not depend on where it is, and is not above the number of pixels. *)
let rec (largest_is @ total) (b : accepted) (n : int) : {u : unit | 0 <= largest b n && largest b n <= 16_777_216} =
  largest_def b n; if 0 < n then begin size_is b (n - 1); largest_is b (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [full] is the number of pixels of a whole cell. *)
let[@inline] (kept_of @ total) (b : accepted @ ghost) (uncut : {v : int | v = uncut b}) (t : {t : int | t = top b}) (full : {f : int | Bigint.of_int f = square (side b)})
    (v : int) (c : {c : int | v = size b c} @ ghost) : {k : bool | k = kept b c} =
  ghost_ (kept_def b c; top_def b; largest_is b (cells b); size_is b c);
  if uncut = 0 then 999 * t < 1000 * v else v = full

let rec (kept_all @ total) (b : accepted @ ghost) (uncut : {v : int | v = uncut b}) (t : {t : int | t = top b}) (full : {f : int | Bigint.of_int f = square (side b)}) (a : {a : int iarray | has_sizes b a})
    (n : {n : int | n = cells b}) (i : {i : int | 0 <= i && i <= n}) (k : {k : int | k = kept_in b i}) : {k : int | k = kept_in b n} =
  if i = n then k else begin
    ghost_ (kept_in_def b (i + 1); cells_is b; accepted_is b);
    kept_all (ghost_ b) uncut t full a n (i + 1) (if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) end
[@@decreases let n : int = n in let i : int = i in n - i]

(* {1 The numbers}  From the last cell to the first, with the number of kept cells up to there. *)

let[@def] is_number (b : bytes) (c : int) (v : int) = v = number b c
let rec (numbers_from @ total) (b : accepted @ ghost) (uncut : {v : int | v = uncut b}) (t : {t : int | t = top b}) (full : {f : int | Bigint.of_int f = square (side b)}) (a : {a : int iarray | has_sizes b a})
    (n : {n : int | n = cells b}) (i : {i : int | 0 <= i && i <= n}) (k : {k : int | k = kept_in b i})
    (o : {o : int Owned_array.t | Iarray.length (Owned_array.contents o) = n && Fill.every (is_number b) (Owned_array.contents o) i n} @ unique) :
    {o : int Owned_array.t | Iarray.length (Owned_array.contents o) = n && Fill.every (is_number b) (Owned_array.contents o) 0 n} @ unique =
  if i = 0 then o else begin
    ghost_ (kept_in_def b i; number_def b (i - 1));
    let here = kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a (i - 1)) (ghost_ (i - 1)) in
    let v = if here then k else 0 in
    ghost_ (is_number_def b (i - 1) v);
    numbers_from (ghost_ b) uncut t full a n (i - 1) (if here then k - 1 else k) (Made.put is_number (ghost_ b) n (i - 1) o v) end
[@@decreases let i : int = i in i]

let[@def] has_numbers (b : bytes) (a : int iarray) = Iarray.length a = cells b && Fill.every (is_number b) a 0 (cells b)
let (numbers_of @ total) (b : accepted @ ghost) (uncut : {v : int | v = uncut b}) (t : {t : int | t = top b}) (full : {f : int | Bigint.of_int f = square (side b)}) (a : {a : int iarray | has_sizes b a})
    (n : {n : int | n = cells b}) (k : {k : int | k = kept_in b n}) (room : {a : int iarray | Iarray.length a = n}) : {r : int iarray | has_numbers b r} =
  ghost_ (cells_is b; Fill.every_def (is_number b) room n n);
  let r = Owned_array.into_iarray (numbers_from (ghost_ b) uncut t full a n n k (Owned_array.of_iarray room)) in ghost_ (has_numbers_def b r); r

let[@inline] (number_of @ total) (b : bytes @ ghost) (a : {a : int iarray | has_numbers b a}) (c : {c : int | 0 <= c && c < cells b}) : {v : int | v = number b c} =
  ghost_ (has_numbers_def b a); let v = Iarray.Refined.get a c in ghost_ (Fill.every_at (is_number b) a c 0 (cells b); is_number_def b c v); v

(* A kept cell has a number above 0. *)
let rec (kept_in_is @ total) (b : bytes) (n : {n : int | n <= 16_777_216}) : {u : unit | 0 <= kept_in b n && (n < 0 || kept_in b n <= n)} =
  kept_in_def b n; if 0 < n then kept_in_is b (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (number_is @ total) (b : accepted) (c : {c : int | 0 <= c && c < cells b}) : {u : unit | 0 <= number b c && number b c <= c + 1 && kept b c = (0 < number b c)} =
  cells_is b; accepted_is b; number_def b c; kept_in_def b (c + 1); kept_in_is b c
