(* The step from 10 m to 25 m a second time, entry 216. Every old pixel of 10 m is cut into four squares of 5 m, so a new pixel of 25 m holds
   five rows of five such squares. The weights of the rule are numbers of these squares: 4, 2 and 1 for a pixel that is in the new one with
   all, half or a quarter of it. Nothing here speaks of weights, of halves or of the first old row of a new one. *)
open Walk_spec
open Window_spec
open Rule_spec
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws

module Square = struct
  (* The number in the square of row [y] and column [x], both in steps of 5 m. A square beyond the old grid has none, and neither has the class 0. *)
  let[@def] has (b : bytes) (y : int) (x : int) =
    let r = Int.Refined.div y 2 in let c = Int.Refined.div x 2 in
    if r < rows b && c < cols b then (let v = pixel b 0 r c in if v = 0 && arg b 2 = 0 then -1_000_000 else v) else -1_000_000
  (* What is asked of a square: does it have the class [k], is anything known, are there trees. *)
  type asks = Class of int | Known | Trees
  let[@def] yes (b : bytes) (a : asks) (y : int) (x : int) =
    let v = has b y x in
    match a with Class k -> if v = k then 1 else 0 | Known -> if v = -1_000_000 then 0 else 1 | Trees -> if (if arg b 2 = 1 then v = 1 else v = 6 || v = 13) then 1 else 0
  let[@def] line (b : bytes) (a : asks) (y : int) (x : int) = yes b a y x + yes b a y (x + 1) + yes b a y (x + 2) + yes b a y (x + 3) + yes b a y (x + 4)
  (* How many of the 25 squares of the new pixel. *)
  let[@def] number (b : bytes) (a : asks) (r : int) (c : int) =
    let y = 5 * r in let x = 5 * c in line b a y x + line b a (y + 1) x + line b a (y + 2) x + line b a (y + 3) x + line b a (y + 4) x
  (* No class of 1 to [n] has more squares than [k], and none below [k] has as many. *)
  let[@def] rec wins (b : bytes) (r : int) (c : int) (k : int) (n : int) =
    n <= 0 || (number b (Class n) r c <= number b (Class k) r c && (k <= n || number b (Class n) r c <> number b (Class k) r c) && wins b r c k (n - 1))
  [@@decreases let n : int = n in if 0 < n then n else 0]
end

type grid = {b : accepted | entry b = 216}

let (sides_right @ total) (b : grid) : {u : unit | out_rows b = new_side (rows b) && out_cols b = new_side (cols b) && 5 * out_rows b >= 2 * rows b && 5 * out_rows b <= 2 * rows b + 4
      && 5 * out_cols b >= 2 * cols b && 5 * out_cols b <= 2 * cols b + 4
      && 1 <= out_rows b && out_rows b <= rows b && 1 <= out_cols b && out_cols b <= cols b} =
  out_rows_def b; out_cols_def b; new_side_def (rows b); new_side_def (cols b); Program.accepted b

(* The number in one of the nine old pixels is that of its squares. *)
let (part_is @ total) (b : grid) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : {i : int | 0 <= i && i <= 2}) (j : {j : int | 0 <= j && j <= 2}) :
    {u : unit | (part_at b r c i j).v = Square.has b (2 * (old_first r + i)) (2 * (old_first c + j)) && Square.has b (2 * (old_first r + i) + 1) (2 * (old_first c + j)) = Square.has b (2 * (old_first r + i)) (2 * (old_first c + j))
      && Square.has b (2 * (old_first r + i)) (2 * (old_first c + j) + 1) = Square.has b (2 * (old_first r + i)) (2 * (old_first c + j)) && Square.has b (2 * (old_first r + i) + 1) (2 * (old_first c + j) + 1) = Square.has b (2 * (old_first r + i)) (2 * (old_first c + j))} =
  Program.accepted b; arguments_right_def b; yes_no_def (arg b 1);
  part_at_def b r c i j; old_first_def r; old_first_def c; let y = old_first r + i in let x = old_first c + j in
  maps_def 216;
  if y < rows b && x < cols b then begin pixel_is b 0 y x; known_def (cell b 0 (spot (cols b) y x)) end;
  Square.has_def b (2 * y) (2 * x); Square.has_def b (2 * y + 1) (2 * x); Square.has_def b (2 * y) (2 * x + 1); Square.has_def b (2 * y + 1) (2 * x + 1)

(* What one old pixel adds, for its number [v] and [q] squares. *)
let[@def] adds (b : bytes) (a : Square.asks) (v : int) (q : int) =
  match a with Square.Class k -> if v = k then q else 0 | Square.Known -> if v = -1_000_000 then 0 else q | Square.Trees -> if (if arg b 2 = 1 then v = 1 else v = 6 || v = 13) then q else 0
let[@def] rec sum_of (b : bytes) (a : Square.asks) (l : part list) : int = match l with [] -> 0 | p :: rest -> adds b a p.v p.quarters + sum_of b a rest

let (four_yes @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : {i : int | 0 <= i && i <= 2}) (j : {j : int | 0 <= j && j <= 2}) :
    {u : unit | let y = 2 * (old_first r + i) in let x = 2 * (old_first c + j) in let p = part_at b r c i j in let one = Square.yes b a y x in
      (one = 0 || one = 1) && Square.yes b a (y + 1) x = one && Square.yes b a y (x + 1) = one && Square.yes b a (y + 1) (x + 1) = one
      && adds b a p.v p.quarters = (if one = 1 then p.quarters else 0) && p.quarters = (if halves r i = 1 then halves c j else 2 * halves c j)} =
  part_is b r c i j; let y = 2 * (old_first r + i) in let x = 2 * (old_first c + j) in let p = part_at b r c i j in part_at_def b r c i j;
  Square.yes_def b a y x; Square.yes_def b a (y + 1) x; Square.yes_def b a y (x + 1); Square.yes_def b a (y + 1) (x + 1); adds_def b a p.v p.quarters

let (where @ total) (r : {r : int | 0 <= r && r <= 1_000_000_000}) :
    {u : unit | let y = 2 * old_first r in (y = 5 * r && halves r 0 = 2 && halves r 1 = 2 && halves r 2 = 1) || (y = 5 * r - 1 && halves r 0 = 1 && halves r 1 = 2 && halves r 2 = 2)} =
  old_first_def r; halves_def r 0; halves_def r 1; halves_def r 2

(* The five squares of one line, by the three old columns that they lie in. *)
let[@def] times (h : int) (v : int) = if h = 1 then v else 2 * v
let (line_is @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : {i : int | 0 <= i && i <= 2}) :
    {u : unit | let y = 2 * (old_first r + i) in let x = 2 * old_first c in
      let l = times (halves c 0) (Square.yes b a y x) + times (halves c 1) (Square.yes b a y (x + 2)) + times (halves c 2) (Square.yes b a y (x + 4)) in
      Square.line b a y (5 * c) = l && Square.line b a (y + 1) (5 * c) = l} =
  where c; four_yes b a r c i 0; four_yes b a r c i 1; four_yes b a r c i 2; let y = 2 * (old_first r + i) in let x = 2 * old_first c in
  times_def (halves c 0) (Square.yes b a y x); times_def (halves c 1) (Square.yes b a y (x + 2)); times_def (halves c 2) (Square.yes b a y (x + 4));
  Square.line_def b a y (5 * c); Square.line_def b a (y + 1) (5 * c)
(* Three old pixels in one direction have two whole ones and a half. *)
let (three @ total) (h0 : {h : int | h = 1 || h = 2}) (h2 : {h : int | h = 3 - h0}) (v0 : int) (v1 : int) (v2 : int) :
    {u : unit | times h0 v0 + times 2 v1 + times h2 v2 = (if h0 = 1 then v0 + 2 * v1 + 2 * v2 else 2 * v0 + 2 * v1 + v2)} =
  times_def h0 v0; times_def 2 v1; times_def h2 v2
let (thrice @ total) (h : {h : int | h = 1 || h = 2}) (v0 : int) (v1 : int) (v2 : int) : {u : unit | times h v0 + times h v1 + times h v2 = times h (v0 + v1 + v2)} =
  times_def h v0; times_def h v1; times_def h v2; times_def h (v0 + v1 + v2)
(* An old pixel adds as many squares as it has lines in the new one times columns. *)
let (part_adds @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : {i : int | 0 <= i && i <= 2}) (j : {j : int | 0 <= j && j <= 2}) :
    {u : unit | let p = part_at b r c i j in adds b a p.v p.quarters = times (halves r i) (times (halves c j) (Square.yes b a (2 * (old_first r + i)) (2 * old_first c + 2 * j)))} =
  four_yes b a r c i j; let v = Square.yes b a (2 * (old_first r + i)) (2 * old_first c + 2 * j) in times_def (halves c j) v; times_def (halves r i) (times (halves c j) v); halves_def r i; halves_def c j
let (row_adds @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : {i : int | 0 <= i && i <= 2}) (rest : part list) :
    {u : unit | sum_of b a (part_at b r c i 0 :: part_at b r c i 1 :: part_at b r c i 2 :: rest) = times (halves r i) (Square.line b a (2 * (old_first r + i)) (5 * c)) + sum_of b a rest} =
  line_is b a r c i; part_adds b a r c i 0; part_adds b a r c i 1; part_adds b a r c i 2;
  let p2 = part_at b r c i 2 :: rest in let p1 = part_at b r c i 1 :: p2 in sum_of_def b a p2; sum_of_def b a p1; sum_of_def b a (part_at b r c i 0 :: p1);
  let y = 2 * (old_first r + i) in let x = 2 * old_first c in
  let u0 = times (halves c 0) (Square.yes b a y x) in let u1 = times (halves c 1) (Square.yes b a y (x + 2)) in let u2 = times (halves c 2) (Square.yes b a y (x + 4)) in
  halves_def r i; thrice (halves r i) u0 u1 u2
let (rows_add @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {u : unit | let y = 2 * old_first r in sum_of b a (nine b r c) = times (halves r 0) (Square.line b a y (5 * c)) + times (halves r 1) (Square.line b a (y + 2) (5 * c)) + times (halves r 2) (Square.line b a (y + 4) (5 * c))} =
  nine_def b r c;
  let l2 = [part_at b r c 2 0; part_at b r c 2 1; part_at b r c 2 2] in let l1 = part_at b r c 1 0 :: part_at b r c 1 1 :: part_at b r c 1 2 :: l2 in
  row_adds b a r c 2 []; row_adds b a r c 1 l2; row_adds b a r c 0 l1; sum_of_def b a []
let (two_lines @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (i : {i : int | 0 <= i && i <= 2}) :
    {u : unit | let y = 2 * old_first r + 2 * i in Square.line b a (y + 1) (5 * c) = Square.line b a y (5 * c)} = line_is b a r c i
let (lines_add @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {u : unit | let y = 2 * old_first r in Square.number b a r c = times (halves r 0) (Square.line b a y (5 * c)) + times (halves r 1) (Square.line b a (y + 2) (5 * c)) + times (halves r 2) (Square.line b a (y + 4) (5 * c))} =
  where r; two_lines b a r c 0; two_lines b a r c 1; two_lines b a r c 2; Square.number_def b a r c;
  let y = 2 * old_first r in let x = 5 * c in let l0 = Square.line b a y x in let l1 = Square.line b a (y + 2) x in let l2 = Square.line b a (y + 4) x in
  let _ : {u : unit | Square.number b a r c = (if halves r 0 = 1 then l0 + 2 * l1 + 2 * l2 else 2 * l0 + 2 * l1 + l2)} = () in
  three (halves r 0) (halves r 2) l0 l1 l2
let (number_is @ total) (b : grid) (a : Square.asks) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {u : unit | Square.number b a r c = sum_of b a (nine b r c)} = rows_add b a r c; lines_add b a r c

let rec (weights @ total) (k : int) (l : part list) (b : bytes) :
    {u : unit | weight_of k l = sum_of b (Square.Class k) l && weight_known l = sum_of b Square.Known l && weight_known (asked l) = weight_known l && weight_of 1 (if arg b 2 = 1 then l else asked l) = sum_of b Square.Trees l} =
  sum_of_def b (Square.Class k) l; sum_of_def b Square.Known l; sum_of_def b Square.Trees l;
  weight_of_def k l; weight_known_def l; asked_def l; weight_of_def 1 l; weight_of_def 1 (asked l); weight_known_def (asked l);
  match l with [] -> () | p :: rest -> weights k rest b; adds_def b (Square.Class k) p.v p.quarters; adds_def b Square.Known p.v p.quarters; adds_def b Square.Trees p.v p.quarters;
    tree_of_def p.v; has_trees_def p.v; missing_def p.v; missing_def (tree_of p.v)

(* {1 The two votes} *)

(* The number of new pixels, without the turn at the end of [int]. *)
let (in_new @ total) (b : grid) : {u : unit | 0 < out_cols b && out_cols b <= 1_000_000_000 && 0 < out_rows b && out_rows b <= 1_000_000_000
      && Bigint.equal (Bigint.of_int (out_pixels b)) (Bigint.mul (Bigint.of_int (out_rows b)) (Bigint.of_int (out_cols b)))} =
  Program.accepted b; Program.new_grid b; sides_right b; out_pixels_def b;
  let h = Bigint.of_int (rows b) in let d = Bigint.of_int (cols b) in let h1 = Bigint.of_int (out_rows b) in let d1 = Bigint.of_int (out_cols b) in
  Size.places_def b; Window.Grid.inside 0Z h1 d1; Window.Nearer.grows h1 h d1; Window.Nearer.grows d1 d h; whole_def (Bigint.mul h1 d1)

let (place_new @ total) (b : grid) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < m.h}) (c : {c : int | 0 <= c && c < m.d}) :
    {u : unit | m.h = out_rows b && m.d = out_cols b && r <= 1_000_000_000 && c <= 1_000_000_000 && out m r c = coarser (arg b 1) (arg b 2) (nine b r c)} = ghost_ (
  opened b m; made_right_def b m; Program.accepted b; Program.new_grid b; sides_right b; out_def m r c; on_ground_def 216; out_pixels_def b; in_new b;
  let h = Bigint.of_int m.h in let d = Bigint.of_int m.d in
  let p = spot m.d r c in Window.spot_steps m.d r c; Window.Grid.inside (Bigint.of_int r) h d; whole_def (Bigint.( * ) h d);
  Forest.B.placed_def m.d r c p; Forest.place_of m.d p r c;
  Made.known_at (is_alone b) m.out (out_pixels b) p; is_alone_def b p (Walk_spec.at m.out p); alone_def b p)

(* How many rows and columns the new grid has: enough to hold the old one, and not one too many. *)
let (size_told @ total) (b : grid) (m : {m : made | made_from b m}) :
    {u : unit | 5 * m.h >= 2 * rows b && 5 * (m.h - 1) < 2 * rows b && 5 * m.d >= 2 * cols b && 5 * (m.d - 1) < 2 * cols b} = ghost_ (
  opened b m; made_right_def b m; Program.accepted b; sides_right b)

(* [vote] = [tree]: trees have more than half of the squares that are known. *)
let (tree_told @ total) (b : {b : grid | arg b 1 = 0}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < m.h}) (c : {c : int | 0 <= c && c < m.d}) :
    {u : unit | let trees = Square.number b Square.Trees r c in let all = Square.number b Square.Known r c in
      out m r c = (if all = 0 then -1_000_000 else if trees + trees > all then 1 else 0)} = ghost_ (
  place_new b m r c; let l = nine b r c in coarser_def 0 (arg b 2) l; weights 1 l b; number_is b Square.Trees r c; number_is b Square.Known r c;
  Program.accepted b; arguments_right_def b; yes_no_def 0)

let rec (heaviest_in @ total) (l : part list) (n : {n : int | 1 <= n}) : {u : unit | 1 <= heaviest l n && heaviest l n <= n} =
  heaviest_def l n; if 1 < n then heaviest_in l (n - 1) else ()
[@@decreases let n : int = n in n]
let rec (heaviest_wins @ total) (l : part list) (n : int) (j : {j : int | 1 <= j && j <= n}) :
    {u : unit | let k = heaviest l n in weight_of j l <= weight_of k l && (k <= j || weight_of j l < weight_of k l)} =
  heaviest_def l n; if 1 < n then begin heaviest_in l (n - 1); if j < n then heaviest_wins l (n - 1) j else () end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (classes @ total) (b : grid) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (k : int) :
    {u : unit | weight_of k (nine b r c) = Square.number b (Square.Class k) r c} = number_is b (Square.Class k) r c; weights k (nine b r c) b
let rec (winner_to @ total) (b : grid) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (k : {k : int | k = heaviest (nine b r c) 13}) (n : {n : int | n <= 13}) :
    {u : unit | Square.wins b r c k n} =
  Square.wins_def b r c k n; if 0 < n then begin classes b r c k; classes b r c n; heaviest_wins (nine b r c) 13 n; winner_to b r c k (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (wins_at @ total) (b : bytes) (r : int) (c : int) (k : int) (n : {n : int | Square.wins b r c k n}) (j : {j : int | 1 <= j && j <= n}) :
    {u : unit | Square.number b (Square.Class j) r c <= Square.number b (Square.Class k) r c && (k <= j || Square.number b (Square.Class j) r c <> Square.number b (Square.Class k) r c)} =
  Square.wins_def b r c k n; if j < n then wins_at b r c k (n - 1) j else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* One class of the 13 wins. *)
let (winner @ total) (b : grid) (r : {r : int | 0 <= r && r <= 1_000_000_000}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) : {k : int | 1 <= k && k <= 13 && Square.wins b r c k 13} =
  heaviest_in (nine b r c) 13; let k = heaviest (nine b r c) 13 in winner_to b r c k 13; k
(* [vote] = [class]: whatever class [k] wins, the pixel has trees when it is 6 or 13. *)
let (class_told @ total) (b : {b : grid | arg b 1 = 1}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < m.h}) (c : {c : int | 0 <= c && c < m.d})
    (k : {k : int | 1 <= k && k <= 13 && Square.wins b r c k 13}) :
    {u : unit | out m r c = (if Square.number b Square.Known r c = 0 then -1_000_000 else if k = 6 || k = 13 then 1 else 0)} = ghost_ (
  place_new b m r c; let l = nine b r c in coarser_def 1 (arg b 2) l; weights 1 l b; number_is b Square.Known r c;
  let w = heaviest l 13 in heaviest_in l 13; wins_at b r c k 13 w; heaviest_wins l 13 k; classes b r c k; classes b r c w; tree_of_def w; missing_def w; has_trees_def w)
