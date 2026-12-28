(* Which cells are found and kept, and their numbers, a second time: with the lists of figure_laws.ml in place of the sums, and with a list of cells. *)
open Place
open Input_spec
open Input
open Rule_spec
open Cells
open Sums
open Keep
open Read_laws
open Point_laws
open Figure_laws

(* The pixels of a cell that are inside. *)
let[@def] inside_of (b : bytes) (k : cell) : point list = pixels_of b (In_cell k)
let[@def] size_of_cell (b : bytes) (k : cell) : Bigint.t = length (inside_of b k)

let (number_on @ total) (b : accepted) (k : {k : cell | on b k}) : {u : unit | let c = place_number b k in 0 <= c && c < cells b && row (across b) c = k.a && col (across b) c = k.e} =
  accepted_is b; cells_is b; on_def b k; place_number_def b k; spot_on (down b) (across b) (cells b) k.a k.e
let (cell_at_number @ total) (b : accepted) (c : {c : int | 0 <= c && c < cells b}) : {k : cell | on b k && place_number b k = c && k === { a = row (across b) c; e = col (across b) c }} =
  accepted_is b; cells_is b; place_on (down b) (across b) (cells b) c; let k = { a = row (across b) c; e = col (across b) c } in on_def b k; place_number_def b k; k
let (size_told @ total) (b : accepted) (k : {k : cell | on b k}) : {u : unit | Bigint.of_int (size b (place_number b k)) = size_of_cell b k} =
  size_of_cell_def b k; inside_of_def b k; cell_on_def b (In_cell k); counted_by_def b (In_cell k); count_told b (In_cell k); size_def b (place_number b k)

(* {1 The largest size} *)

let rec (largest_above @ total) (b : accepted) (n : int) (c : {c : int | 0 <= c && c < n}) : {u : unit | size b c <= largest b n} = largest_def b n; if c = n - 1 then () else largest_above b (n - 1) c
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (largest_at @ total) (b : accepted) (n : {n : int | 0 < n && n <= cells b}) : {c : int | 0 <= c && c < n && size b c = largest b n} =
  largest_def b n; largest_def b 0; size_is b (n - 1);
  if n = 1 then 0 else begin let c = largest_at b (n - 1) in if largest b (n - 1) < size b (n - 1) then n - 1 else c end
[@@decreases let n : int = n in n]
let[@def] largest_size (b : bytes) : Bigint.t = Bigint.of_int (top b)
(* No cell has more pixels inside than the largest size, and one has as many. *)
let (largest_told @ total) (b : accepted) (k : {k : cell | on b k}) : {o : cell | on b o && size_of_cell b o = largest_size b && Bigint.( <= ) (size_of_cell b k) (largest_size b)} =
  largest_size_def b; top_def b; number_on b k; cells_is b; largest_above b (cells b) (place_number b k); size_told b k;
  let o = cell_at_number b (largest_at b (cells b)) in size_told b o; o

(* {1 Found and kept} *)

type status = Is_found | Is_kept
(* What is missing to the largest size is less than its thousandth part; or the cell has all of its [g] times [g] pixels. *)
let[@def] enough (b : bytes) (k : cell) =
  if Bigint.equal (Says.whole b) 0Z then Bigint.( < ) (Bigint.mul 1000Z (Bigint.sub (largest_size b) (size_of_cell b k))) (largest_size b)
  else Bigint.equal (size_of_cell b k) (Bigint.mul (Bigint.of_int (side b)) (Bigint.of_int (side b)))
let[@def] has (b : bytes) (s : status) (k : cell) = on b k && (match s with Is_found -> (match inside_of b k with [] -> false | _ -> true) | Is_kept -> enough b k)

let rec (length_is @ total) (l : point list) : {u : unit | Bigint.( <= ) 0Z (length l) && (length l = 0Z) = (match l with [] -> true | _ -> false)} = length_def l; match l with [] -> () | _ :: later -> length_is later
let[@def] status_at (b : bytes) (s : status) (c : int) = match s with Is_found -> 1 <= size b c | Is_kept -> kept b c
let (status_is @ total) (b : accepted) (s : status) (k : {k : cell | on b k}) : {u : unit | has b s k = status_at b s (place_number b k)} =
  accepted_is b; accepted_laid b; heads b; has_def b s k; size_told b k; let c = place_number b k in status_at_def b s c; length_is (inside_of b k); size_of_cell_def b k;
  enough_def b k; largest_size_def b; kept_def b c; size_is b c; square_def (side b); top_def b; largest_is b (cells b)

(* {1 Lists of cells} *)

let[@def] same_cell (k : cell) (o : cell) = k.a = o.a && k.e = o.e
let[@def] rec has_cell (l : cell list) (k : cell) = match l with [] -> false | o :: later -> same_cell o k || has_cell later k
(* By [a] and then [e], the last one first. *)
let[@def] after_cell (k : cell) (o : cell) = o.a < k.a || (o.a = k.a && o.e < k.e)
let[@def] rec cells_in_order (l : cell list) = match l with [] -> true | k :: later -> (match later with [] -> true | o :: _ -> after_cell k o) && cells_in_order later
let[@def] rec how_many (l : cell list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (how_many later)

(* Of the first [n] cells. *)
let[@def] rec listed (b : bytes) (s : status) (n : int) : cell list =
  if 0 < n then (let k = { a = row (across b) (n - 1); e = col (across b) (n - 1) } in if has b s k then k :: listed b s (n - 1) else listed b s (n - 1)) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] all_with (b : bytes) (s : status) = listed b s (cells b)

let (cell_order @ total) (b : accepted) (k : {k : cell | on b k}) (o : {o : cell | on b o}) :
    {u : unit | after_cell k o = (place_number b o < place_number b k) && same_cell k o = (place_number b k = place_number b o)} =
  accepted_is b; cells_is b; on_def b k; on_def b o; place_number_def b k; place_number_def b o; after_cell_def k o; same_cell_def k o; Place.in_order (across b) o.a o.e k.a k.e
let rec (listed_hold @ total) (b : accepted) (s : status) (n : {n : int | n <= cells b}) (k : cell) : {u : unit | has_cell (listed b s n) k = (has b s k && place_number b k < n)} =
  listed_def b s n; has_cell_def [] k; has_def b s k; if on b k then number_on b k else ();
  if 0 < n then begin
    let o = cell_at_number b (n - 1) in listed_hold b s (n - 1) k; has_cell_def (o :: listed b s (n - 1)) k; same_cell_def o k; if on b k then cell_order b o k else () end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (listed_order @ total) (b : accepted) (s : status) (n : {n : int | n <= cells b}) :
    {u : unit | let l = listed b s n in cells_in_order l && (match l with [] -> true | k :: _ -> on b k && place_number b k < n)} =
  listed_def b s n; cells_in_order_def [];
  if 0 < n then begin
    let k = cell_at_number b (n - 1) in listed_order b s (n - 1); let l = listed b s (n - 1) in cells_in_order_def (k :: l); match l with [] -> () | o :: _ -> cell_order b k o end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (listed_count @ total) (b : accepted) (s : status) (n : {n : int | n <= cells b}) :
    {u : unit | how_many (listed b s n) = Bigint.of_int (match s with Is_found -> found b n | Is_kept -> kept_in b n) && (match s with Is_found -> 0 <= found b n && (n < 0 || found b n <= n) | Is_kept -> true)} =
  listed_def b s n; how_many_def []; found_def b n; kept_in_def b n; accepted_is b; cells_is b;
  if 0 < n then begin
    let k = cell_at_number b (n - 1) in status_is b s k; status_at_def b s (n - 1); listed_count b s (n - 1); how_many_def (k :: listed b s (n - 1)); kept_in_is b (n - 1) end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The laws} *)

(* The list of the cells that are found, or kept, has each of them once, and its length is the number on the page. *)
let (cells_told @ total) (b : accepted) (s : status) (k : cell) :
    {u : unit | let l = all_with b s in has_cell l k = has b s k && cells_in_order l && how_many l = Bigint.of_int (match s with Is_found -> found b (cells b) | Is_kept -> kept_in b (cells b))} =
  all_with_def b s; cells_is b; listed_hold b s (cells b) k; listed_order b s (cells b); listed_count b s (cells b); has_def b s k; if on b k then number_on b k else ()

(* The number of a kept cell is the length of the list of the kept cells that do not come after it. A cell that is not kept has 0. *)
let[@def] up_to (b : bytes) (k : cell) : cell list = listed b Is_kept (place_number b k + 1)
let (number_told @ total) (b : accepted) (k : {k : cell | on b k}) (o : cell) :
    {u : unit | Bigint.of_int (number b (place_number b k)) = (if has b Is_kept k then how_many (up_to b k) else 0Z) && has_cell (up_to b k) o = (has b Is_kept o && not (after_cell o k)) && cells_in_order (up_to b k)} =
  number_on b k; let c = place_number b k in up_to_def b k; number_def b c; status_is b Is_kept k; status_at_def b Is_kept c; cells_is b; accepted_is b;
  listed_hold b Is_kept (c + 1) o; listed_order b Is_kept (c + 1); listed_count b Is_kept (c + 1); has_def b Is_kept o; if on b o then cell_order b o k else ()

let rec (kept_grow @ total) (b : bytes) (n : {n : int | 0 <= n && n <= 16_777_216}) (m : {m : int | 0 <= m && m <= n}) : {u : unit | kept_in b m <= kept_in b n} =
  kept_in_def b n; if m = n then () else begin kept_in_is b (n - 1); kept_grow b (n - 1) m end
[@@decreases let n : int = n in n]
(* A kept cell that comes later has a larger number. *)
let (number_grows @ total) (b : accepted) (k : {k : cell | has b Is_kept k}) (o : {o : cell | has b Is_kept o && after_cell o k}) : {u : unit | 0 < number b (place_number b k) && number b (place_number b k) < number b (place_number b o)} =
  has_def b Is_kept k; has_def b Is_kept o; number_on b k; number_on b o; cell_order b o k; status_is b Is_kept k; status_is b Is_kept o; let c = place_number b k in let d = place_number b o in
  status_at_def b Is_kept c; status_at_def b Is_kept d; number_is b c; number_def b c; number_def b d; kept_in_def b (d + 1); cells_is b; accepted_is b; kept_grow b d (c + 1); kept_in_is b d

(* So two kept cells with one number are the same cell. *)
let (number_once @ total) (b : accepted) (k : {k : cell | has b Is_kept k}) (o : {o : cell | has b Is_kept o && number b (place_number b o) = number b (place_number b k)}) : {u : unit | same_cell k o} =
  has_def b Is_kept k; has_def b Is_kept o; same_cell_def k o; after_cell_def k o; after_cell_def o k; if after_cell k o then number_grows b o k else if after_cell o k then number_grows b k o else ()

(* Every number from 1 to that of the kept cells belongs to one. *)
let rec (with_number @ total) (b : accepted) (n : {n : int | 0 <= n && n <= cells b}) (i : {i : int | 1 <= i && i <= kept_in b n}) : {k : cell | has b Is_kept k && number b (place_number b k) = i && place_number b k < n} =
  kept_in_def b n; if n = 0 then { a = 0; e = 0 } else begin
    cells_is b; accepted_is b; kept_in_is b (n - 1); let k = cell_at_number b (n - 1) in number_def b (n - 1);
    if kept b (n - 1) && i = kept_in b n then begin status_is b Is_kept k; status_at_def b Is_kept (n - 1); k end else with_number b (n - 1) i end
[@@decreases let n : int = n in n]

(* {1 The two maps} *)

(* A pixel outside has 0, and one inside the number of the cell around the point to which its row and its column belong. *)
let (map_told @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) (k : {k : cell | on b k && around b k p}) :
    {u : unit | number_at b (spot (cols b) p.r p.c) = (if Says.pixel b 0 p.r p.c = 1 then number b (place_number b k) else 0)} =
  point_in b p; let i = spot (cols b) p.r p.c in number_at_def b i; inside_def b i; told_pixel b 0 p.r p.c; around_is b k i
(* There is such a cell for each pixel. *)
let (cell_around @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) : {k : cell | on b k && around b k p} =
  point_in b p; let i = spot (cols b) p.r p.c in cell_is b i; side_is b; accepted_is b; let g = side b in
  let k = { a = nearest g p.r; e = nearest g p.c } in on_def b k; around_def b k p; belongs_is g p.r k.a; belongs_is g p.c k.e; k

(* What each code of the second map says of the three years, the other way round than the rule: from the code to the states. *)
let[@def] meaning (code : int) (first : int) (early : int) (late : int) =
  match code with
  | 3 -> late = 1
  | 2 -> early = 1 && late = 0
  | 1 -> first = 1 && early = 0 && late = 0
  | 0 -> first = 0 && early = 0 && late = 0
  | -1 -> late < 0 || (late = 0 && (early < 0 || (early = 0 && first < 0)))
  | _ -> false
(* A pixel has a code exactly when its meaning holds, wherever the pixel is: whether it is inside is not asked. *)
let (code_told @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) (v : int) :
    {u : unit | (code_at b (spot (cols b) p.r p.c) = v) = meaning v (Says.pixel b 1 p.r p.c) (Says.pixel b 3 p.r p.c) (Says.pixel b 4 p.r p.c)} =
  point_in b p; let i = spot (cols b) p.r p.c in told_pixel b 1 p.r p.c; told_pixel b 3 p.r p.c; told_pixel b 4 p.r p.c; allowed_is b 1 i; allowed_is b 3 i; allowed_is b 4 i;
  code_at_def b i; first_def b i; early_def b i; late_def b i; code_def (value b 1 i) (value b 3 i) (value b 4 i); meaning_def v (value b 1 i) (value b 3 i) (value b 4 i)
