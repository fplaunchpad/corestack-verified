(* The side of a cell, and the cell of each pixel. *)
open Place
open Input_spec
open Input
open Rule_spec

let (squares @ total) (x : {x : int | 0 <= x}) (y : {y : int | x <= y}) : {u : unit | Bigint.( <= ) (square x) (square y)} =
  square_def x; square_def y; Exact.grows (Bigint.of_int x) (Bigint.of_int y) (Bigint.of_int x); Exact.grows (Bigint.of_int x) (Bigint.of_int y) (Bigint.of_int y)

(* The root is the last number whose square is not above [v]. *)
let rec (root_is @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (s : {s : int | 0 <= s && s <= 1_000_000 && Bigint.( < ) v (square (s + 1))}) :
    {u : unit | let r = root v s in 0 <= r && r <= s && Bigint.( <= ) (square r) v && Bigint.( < ) v (square (r + 1))} =
  root_def v s; square_def 0; if 0 < s && Bigint.( < ) v (square s) then root_is v (s - 1) else ()
[@@decreases let s : int = s in s]

let (side_is @ total) (b : accepted) : {u : unit | let g = side b in let r = root (Bigint.of_int (10_000 * hectares b)) 100_000 in
    4 <= g && g <= 4_000 && 25 * g <= r && r < 25 * (g + 1) && 0 <= r && Bigint.( <= ) (square r) (Bigint.of_int (10_000 * hectares b)) && Bigint.( < ) (Bigint.of_int (10_000 * hectares b)) (square (r + 1))} =
  accepted_is b; side_def b; let v = Bigint.of_int (10_000 * hectares b) in square_def 100_001; root_is v 100_000; let r = root v 100_000 in
  square_def 100; if r < 100 then squares (r + 1) 100 else ()

(* {1 The nearest point} *)

type wide = {g : int | 4 <= g && g <= 4_000}
type along = {i : int | 0 <= i && i < 16_777_216}
let (nearest_is @ total) (g : wide) (i : along) :
    {u : unit | let a = nearest g i in 0 <= a && a <= i && a <= 4_194_805
      && (let t = Bigint.mul (Bigint.of_int (2 * g)) (Bigint.of_int a) in Bigint.( <= ) t (Bigint.of_int (2 * i + 1 + g)) && Bigint.( < ) (Bigint.of_int (2 * i + 1 + g)) (Bigint.add t (Bigint.of_int (2 * g))))} =
  nearest_def g i; let a = nearest g i in let v = 2 * i + 1 + g in let left = ghost_ (col (2 * g) v) in col_def (2 * g) v; row_def (2 * g) v;
  let _ : {u : unit | Bigint.of_int v = Bigint.add (Bigint.mul (Bigint.of_int (2 * g)) (Bigint.of_int a)) (Bigint.of_int left)} = () in
  Exact.grows 8Z (Bigint.of_int (2 * g)) (Bigint.of_int a);
  if i < a then Exact.grows (Bigint.of_int (i + 1)) (Bigint.of_int a) (Bigint.of_int (2 * g)) else ();
  Exact.grows 8Z (Bigint.of_int (2 * g)) (Bigint.of_int i)
let (nearest_grows @ total) (g : wide) (i : along) (k : {k : along | i <= k}) : {u : unit | nearest g i <= nearest g k} =
  nearest_is g i; nearest_is g k; let a = nearest g i in let c = nearest g k in
  if c < a then Exact.grows (Bigint.of_int (c + 1)) (Bigint.of_int a) (Bigint.of_int (2 * g)) else ()

(* {1 The cells} *)

let (cells_is @ total) (b : accepted) :
    {u : unit | 0 < down b && down b <= rows b && 0 < across b && across b <= cols b && 0 < cells b && cells b <= pixels b
      && Bigint.equal (Bigint.of_int (cells b)) (Bigint.mul (Bigint.of_int (down b)) (Bigint.of_int (across b)))} =
  accepted_is b; side_is b; let g = side b in nearest_is g (rows b - 1); nearest_is g (cols b - 1); down_def b; across_def b; cells_def b;
  let d = Bigint.of_int (down b) in let a = Bigint.of_int (across b) in
  Exact.grows 1Z d a; Exact.grows d (Bigint.of_int (rows b)) a; Exact.grows a (Bigint.of_int (cols b)) (Bigint.of_int (rows b)); whole_def (Bigint.mul d a)

(* Each pixel belongs to one of the cells, the one with the numbers [a] and [b] of its row and column. *)
let (cell_is @ total) (b : accepted) (p : {p : int | 0 <= p && p < pixels b}) :
    {u : unit | let g = side b in let r = row (cols b) p in let c = col (cols b) p in let k = cell_of b p in
      0 <= r && r < rows b && 0 <= c && c < cols b && spot (cols b) r c = p && 0 <= k && k < cells b && 0 <= nearest g r && nearest g r < down b && 0 <= nearest g c && nearest g c < across b
      && row (across b) k = nearest g r && col (across b) k = nearest g c && k = spot (across b) (nearest g r) (nearest g c)} =
  accepted_is b; side_is b; cells_is b; let g = side b in place_on (rows b) (cols b) (pixels b) p; let r = row (cols b) p in let c = col (cols b) p in
  nearest_is g r; nearest_is g c; nearest_grows g r (rows b - 1); nearest_grows g c (cols b - 1); down_def b; across_def b; cell_of_def b p;
  spot_on (down b) (across b) (cells b) (nearest g r) (nearest g c)

(* {1 Code} *)

(* [bases] has for each row of the grid the number of the first cell of its row of cells. *)
type shape = { g : int; across_ : int; cells_ : int; bases : int iarray }
let[@def] is_base (b : bytes) (r : int) (v : int) = v = spot (across b) (nearest (side b) r) 0
let[@def] is_shape (b : bytes) (k : shape) = k.g = side b && k.across_ = across b && k.cells_ = cells b && Iarray.length k.bases = rows b && Fill.every (is_base b) k.bases 0 (rows b)

let[@inline] (nearest_of @ total) (g : wide) (i : int) : {a : int | a = nearest g i} = ghost_ (nearest_def g i); Int.Refined.div (2 * i + 1 + g) (2 * g)

(* The cell of pixel [p]. *)
let[@inline] (cell_at @ total) (b : accepted @ ghost) (j : {j : job | is_job b j}) (k : {k : shape | is_shape b k}) (p : {p : int | 0 <= p && p < pixels b}) :
    {c : int | c = cell_of b p && 0 <= c && c < cells b} =
  ghost_ (is_job_def b j; is_shape_def b k; accepted_is b; side_is b; cells_is b; cell_is b p; row_def j.w p; col_def j.w p);
  let r = Int.Refined.div p j.w in let c = Int.Refined.rem p j.w in
  ghost_ (Fill.every_at (is_base b) k.bases r 0 (rows b); is_base_def b r (Iarray.Refined.get k.bases r); spot_is (across b) (nearest (side b) r) (nearest (side b) c));
  Iarray.Refined.get k.bases r + nearest_of k.g c
