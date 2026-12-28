(* The figures that are sums over pixels a second time. Each comes from a list of places, and the laws say which places are in it, by the numbers of the
   file: no place is there twice, and none is left out. A count is the length of its list, and a sum of densities is the sum over the list. *)
open Place
open Input_spec
open Input
open Rule_spec
open Cells
open Sums
open Read_laws
open Point_laws

type point = { r : int; c : int }
(* The cell around the point that is [a] sides south and [e] sides east of the corner; [e] is the letter b of the rule. *)
type cell = { a : int; e : int }
type which =
  | In_cell of cell | Known_in of cell | Lost_in of cell  (* the pixels of a cell that are inside; those of them where loss and density are known; and those of these with a loss *)
  | Unknown_forest | Known_forest | Lost_forest           (* the same of the forest inside, but first those where one of the two is not known *)

let[@def] judged (b : bytes) (p : point) = Says.pixel b (if Bigint.equal (Says.period b) 1Z then 3 else 4) p.r p.c
let[@def] unknown (b : bytes) (p : point) = judged b p = -1 || Says.pixel b 5 p.r p.c < 0
let[@def] around (b : bytes) (k : cell) (p : point) = belongs_to (side b) p.r k.a && belongs_to (side b) p.c k.e
let[@def] forest (b : bytes) (p : point) = Says.pixel b 0 p.r p.c = 1 && Says.pixel b 2 p.r p.c = 1
let[@def] belongs (b : bytes) (w : which) (p : point) =
  Says.on_grid b p.r p.c && (match w with
    | In_cell k -> Says.pixel b 0 p.r p.c = 1 && around b k p
    | Known_in k -> Says.pixel b 0 p.r p.c = 1 && around b k p && not (unknown b p)
    | Lost_in k -> Says.pixel b 0 p.r p.c = 1 && around b k p && not (unknown b p) && judged b p = 1
    | Unknown_forest -> forest b p && unknown b p
    | Known_forest -> forest b p && not (unknown b p)
    | Lost_forest -> forest b p && not (unknown b p) && judged b p = 1)

(* {1 Lists of places} *)

let[@def] same (p : point) (q : point) = p.r = q.r && p.c = q.c
let[@def] rec holds (l : point list) (p : point) = match l with [] -> false | q :: later -> same q p || holds later p
(* The places come one after the other in the order of the map, the last one first. So none is there twice. *)
let[@def] after (p : point) (q : point) = q.r < p.r || (q.r = p.r && q.c < p.c)
let[@def] rec in_order (l : point list) = match l with [] -> true | p :: later -> (match later with [] -> true | q :: _ -> after p q) && in_order later
let[@def] rec length (l : point list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (length later)
let[@def] rec densities (b : bytes) (l : point list) : Bigint.t = match l with [] -> 0Z | p :: later -> Bigint.add (Bigint.of_int (Says.pixel b 5 p.r p.c)) (densities b later)

let[@def] rec members (b : bytes) (w : which) (n : int) : point list =
  if 0 < n then (let p = { r = row (cols b) (n - 1); c = col (cols b) (n - 1) } in if belongs b w p then p :: members b w (n - 1) else members b w (n - 1)) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] pixels_of (b : bytes) (w : which) = members b w (pixels b)

(* {1 The definition in these words} *)

let[@def] on (b : bytes) (k : cell) = 0 <= k.a && k.a < down b && 0 <= k.e && k.e < across b
let[@def] place_number (b : bytes) (k : cell) = spot (across b) k.a k.e
let[@def] cell_on (b : bytes) (w : which) = match w with In_cell k | Known_in k | Lost_in k -> on b k | _ -> true
let[@def] counted_by (b : bytes) (w : which) : figure = match w with
  | In_cell k -> Size (place_number b k) | Known_in k -> Counted (place_number b k) | Lost_in k -> Lost (place_number b k) | Unknown_forest -> Unjudged | Known_forest -> Eligible | Lost_forest -> Seen
let[@def] added_by (b : bytes) (w : which) : figure = match w with Known_in k -> Expected (place_number b k) | _ -> Predicted

(* The place of a pixel and its number. *)
let (point_of @ total) (b : accepted) (i : {i : int | 0 <= i && i < pixels b}) : {p : point | p === { r = row (cols b) i; c = col (cols b) i } && Says.on_grid b p.r p.c && spot (cols b) p.r p.c = i} =
  accepted_is b; place_on (rows b) (cols b) (pixels b) i; let p = { r = row (cols b) i; c = col (cols b) i } in told_pixel b 0 p.r p.c; p
let (point_in @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) : {u : unit | let i = spot (cols b) p.r p.c in 0 <= i && i < pixels b && row (cols b) i = p.r && col (cols b) i = p.c && 0 <= p.r && p.r < rows b && 0 <= p.c && p.c < cols b} =
  accepted_laid b; on_grid_is b p.r p.c; told_pixel b 0 p.r p.c
let (order_is @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) (q : {q : point | Says.on_grid b q.r q.c}) : {u : unit | after p q = (spot (cols b) q.r q.c < spot (cols b) p.r p.c)} =
  point_in b p; point_in b q; accepted_is b; Place.in_order (cols b) q.r q.c p.r p.c; after_def p q

(* A pixel is in the cell with the number of the point to which its row and its column belong. *)
let (around_is @ total) (b : accepted) (k : {k : cell | on b k}) (i : {i : int | 0 <= i && i < pixels b}) :
    {u : unit | around b k { r = row (cols b) i; c = col (cols b) i } = (cell_of b i = place_number b k)} =
  accepted_is b; side_is b; cells_is b; cell_is b i; on_def b k; place_number_def b k; let g = side b in let r = row (cols b) i in let c = col (cols b) i in
  around_def b k { r; c }; belongs_is g r k.a; belongs_is g c k.e; Place.in_order (across b) (nearest g r) (nearest g c) k.a k.e

let (adds_told @ total) (b : accepted) (w : {w : which | cell_on b w}) (i : {i : int | 0 <= i && i < pixels b}) :
    {u : unit | let p = { r = row (cols b) i; c = col (cols b) i } in adds b (counted_by b w) i = (if belongs b w p then 1 else 0)
      && (match w with Known_in _ | Known_forest -> adds b (added_by b w) i = (if belongs b w p then Says.pixel b 5 p.r p.c else 0) | _ -> true)} =
  accepted_is b; accepted_laid b; heads b; let p = point_of b i in let r = p.r in let c = p.c in point_in b p;
  told_pixel b 0 r c; told_pixel b 2 r c; told_pixel b 3 r c; told_pixel b 4 r c; told_pixel b 5 r c; allowed_is b 3 i; allowed_is b 4 i; allowed_is b 5 i;
  cell_on_def b w; counted_by_def b w; added_by_def b w; adds_def b (counted_by b w) i; adds_def b (added_by b w) i; belongs_def b w p; judged_def b p; unknown_def b p; forest_def b p;
  able_def b i; both_known_def b i; loss_def b i; inside_def b i; start_def b i; early_def b i; late_def b i; density_def b i;
  match w with In_cell k | Known_in k | Lost_in k -> around_is b k i | _ -> ()

(* {1 The laws of a list} *)

let rec (members_hold @ total) (b : accepted) (w : which) (n : {n : int | n <= pixels b}) (p : point) :
    {u : unit | holds (members b w n) p = (belongs b w p && spot (cols b) p.r p.c < n)} =
  members_def b w n; holds_def [] p; belongs_def b w p; if Says.on_grid b p.r p.c then point_in b p else ();
  if 0 < n then begin
    let q = point_of b (n - 1) in members_hold b w (n - 1) p; holds_def (q :: members b w (n - 1)) p; same_def q p;
    if same q p then () else if Says.on_grid b p.r p.c then begin accepted_is b; point_in b p; point_in b q; Place.in_order (cols b) p.r p.c q.r q.c end else () end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (members_order @ total) (b : accepted) (w : which) (n : {n : int | n <= pixels b}) :
    {u : unit | let l = members b w n in in_order l && (match l with [] -> true | q :: _ -> Says.on_grid b q.r q.c && spot (cols b) q.r q.c < n)} =
  members_def b w n; in_order_def [];
  if 0 < n then begin
    let q = point_of b (n - 1) in members_order b w (n - 1); let l = members b w (n - 1) in in_order_def (q :: l); match l with [] -> () | o :: _ -> order_is b q o end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (members_count @ total) (b : accepted) (w : {w : which | cell_on b w}) (n : {n : int | n <= pixels b}) : {u : unit | Bigint.of_int (total b (counted_by b w) n) = length (members b w n)} =
  members_def b w n; length_def []; total_def b (counted_by b w) n; accepted_is b;
  if 0 < n then begin
    adds_told b w (n - 1); total_is b (counted_by b w) (n - 1); members_count b w (n - 1); length_def ({ r = row (cols b) (n - 1); c = col (cols b) (n - 1) } :: members b w (n - 1)) end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (members_densities @ total) (b : accepted) (w : {w : which | cell_on b w && (match w with Known_in _ | Known_forest -> true | _ -> false)}) (n : {n : int | n <= pixels b}) :
    {u : unit | Bigint.of_int (total b (added_by b w) n) = densities b (members b w n)} =
  members_def b w n; densities_def b []; total_def b (added_by b w) n; accepted_is b;
  if 0 < n then begin
    adds_told b w (n - 1); total_is b (added_by b w) (n - 1); adds_is b (added_by b w) (n - 1); members_densities b w (n - 1);
    densities_def b ({ r = row (cols b) (n - 1); c = col (cols b) (n - 1) } :: members b w (n - 1)) end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Each figure and its list} *)

(* Which places are in the list, for any place at all, and that each is there once. *)
let (list_told @ total) (b : accepted) (w : which) (p : point) : {u : unit | holds (pixels_of b w) p = belongs b w p && in_order (pixels_of b w)} =
  pixels_of_def b w; members_hold b w (pixels b) p; members_order b w (pixels b); belongs_def b w p; if Says.on_grid b p.r p.c then point_in b p else ()
(* The count is its length, *)
let (count_told @ total) (b : accepted) (w : {w : which | cell_on b w}) : {u : unit | Bigint.of_int (sum b (counted_by b w)) = length (pixels_of b w)} =
  pixels_of_def b w; sum_def b (counted_by b w); members_count b w (pixels b)
(* and the sum of the densities is that of its places. *)
let (densities_told @ total) (b : accepted) (w : {w : which | cell_on b w && (match w with Known_in _ | Known_forest -> true | _ -> false)}) : {u : unit | Bigint.of_int (sum b (added_by b w)) = densities b (pixels_of b w)} =
  pixels_of_def b w; sum_def b (added_by b w); members_densities b w (pixels b)
