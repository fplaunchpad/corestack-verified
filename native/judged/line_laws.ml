(* The lines of the page a second time: how many there are, which stands where, and what its numbers are, in the lists of figure_laws.ml and cell_laws.ml. *)
open Input_spec
open Input
open Rule_spec
open Output_spec
open Cells
open Sums
open Keep
open Read_laws
open Point_laws
open Figure_laws
open Cell_laws
open District_laws

let[@def] rec lines_in (l : line list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (lines_in later)
(* Line [i], from 0 on. *)
let[@def] rec line_at (l : line list) (i : Bigint.t) : line option = match l with [] -> None | x :: later -> if Bigint.equal i 0Z then Some x else line_at later (Bigint.sub i 1Z)
let[@def] all_lines (b : bytes) = head_from b 0

(* {1 The stretches of cells} *)

let[@def] kept_after (b : bytes) (c : int) : Bigint.t = Bigint.of_int (kept_in b (cells b) - kept_in b c)
let (kept_step @ total) (b : accepted) (c : {c : int | 0 <= c && c < cells b}) : {u : unit | kept_after b c = Bigint.add (if kept b c then 1Z else 0Z) (kept_after b (c + 1)) && Bigint.( <= ) 0Z (kept_after b (c + 1))
      && Bigint.( <= ) 0Z (kept_after b c)} =
  cells_is b; accepted_is b; kept_after_def b c; kept_after_def b (c + 1); kept_in_def b (c + 1); kept_in_is b c; kept_in_is b (c + 1); kept_grow b (cells b) (c + 1); kept_in_is b (cells b)

(* The line of the kept cell [d] stands as many places after the first as there are kept cells before it, and behind the last one stands what follows. *)
let rec (cells_then @ total) (b : accepted) (c : {c : int | 0 <= c && c <= cells b}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | line_at (cells_from b c) (Bigint.add (kept_after b c) i) === line_at (residuals_from b 0) i && lines_in (cells_from b c) = Bigint.add (kept_after b c) (lines_in (residuals_from b 0))} =
  cells_from_def b c; cells_is b;
  if c < cells b then begin
    kept_step b c; cells_then b (c + 1) i;
    if kept b c then begin let l = cell_line b c :: cells_from b (c + 1) in line_at_def l (Bigint.add (kept_after b c) i); lines_in_def l end else () end
  else kept_after_def b c
[@@decreases let n : int = cells b in let c : int = c in if c < n then n - c else 0]
let rec (residuals_then @ total) (b : accepted) (c : {c : int | 0 <= c && c <= cells b}) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | line_at (residuals_from b c) (Bigint.add (kept_after b c) i) === line_at (district_from b 0) i && lines_in (residuals_from b c) = Bigint.add (kept_after b c) (lines_in (district_from b 0))} =
  residuals_from_def b c; cells_is b;
  if c < cells b then begin
    kept_step b c; residuals_then b (c + 1) i;
    if kept b c then begin let l = residual_line b c :: residuals_from b (c + 1) in line_at_def l (Bigint.add (kept_after b c) i); lines_in_def l end else () end
  else kept_after_def b c
[@@decreases let n : int = cells b in let c : int = c in if c < n then n - c else 0]
let rec (cell_there @ total) (b : accepted) (c : {c : int | 0 <= c}) (d : {d : int | c <= d && d < cells b && kept b d}) :
    {u : unit | let i = Bigint.sub (kept_after b c) (kept_after b d) in line_at (cells_from b c) i === Some (cell_line b d) && line_at (residuals_from b c) i === Some (residual_line b d) && Bigint.( <= ) 0Z i} =
  cells_from_def b c; residuals_from_def b c; kept_step b c; kept_step b d; let i = Bigint.sub (kept_after b c) (kept_after b d) in
  let l = cell_line b c :: cells_from b (c + 1) in let r = residual_line b c :: residuals_from b (c + 1) in line_at_def l i; line_at_def r i;
  if c = d then () else cell_there b (c + 1) d
[@@decreases let d : int = d in let c : int = c in d - c]

let (district_lines @ total) (b : bytes) : {u : unit | let l = district_from b 0 in lines_in l = 8Z && line_at l 0Z === Some (district_line b 0) && line_at l 1Z === Some (district_line b 1) && line_at l 2Z === Some (district_line b 2)
      && line_at l 3Z === Some (district_line b 3) && line_at l 4Z === Some (district_line b 4) && line_at l 5Z === Some (district_line b 5) && line_at l 6Z === Some (district_line b 6) && line_at l 7Z === Some (district_line b 7)} =
  let rec (from @ total) (k : {k : int | 0 <= k && k <= 8}) (i : {i : int | k <= i && i <= 8}) : {u : unit | let l = district_from b k in lines_in l = Bigint.of_int (8 - k) && (i = 8 || line_at l (Bigint.of_int (i - k)) === Some (district_line b i))} =
    let l = district_from b k in district_from_def b k; lines_in_def l; line_at_def l (Bigint.of_int (i - k)); if k < 8 then from (k + 1) (if i = k then k + 1 else i) else ()
  [@@decreases let k : int = k in 8 - k] in
  from 0 0; from 0 1; from 0 2; from 0 3; from 0 4; from 0 5; from 0 6; from 0 7

(* {1 The laws} *)

let[@def] kept_cells (b : bytes) : Bigint.t = how_many (all_with b Is_kept)
let (start_of @ total) (b : accepted) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) : {u : unit | line_at (all_lines b) (Bigint.add 3Z i) === line_at (cells_from b 0) i && lines_in (all_lines b) = Bigint.add 3Z (lines_in (cells_from b 0))
      && line_at (all_lines b) 0Z === Some (head_line b 0) && line_at (all_lines b) 1Z === Some (head_line b 1) && line_at (all_lines b) 2Z === Some (head_line b 2) && kept_after b 0 = kept_cells b && Bigint.( <= ) 0Z (kept_cells b)} =
  all_lines_def b; head_from_def b 0; head_from_def b 1; head_from_def b 2; head_from_def b 3; let l0 = head_from b 0 in let l1 = head_from b 1 in let l2 = head_from b 2 in
  line_at_def l0 0Z; line_at_def l0 1Z; line_at_def l0 2Z; line_at_def l1 0Z; line_at_def l1 1Z; line_at_def l2 0Z; lines_in_def l0; lines_in_def l1; lines_in_def l2;
  line_at_def l0 (Bigint.add 3Z i); line_at_def l1 (Bigint.add 2Z i); line_at_def l2 (Bigint.add 1Z i);
  kept_cells_def b; cells_told b Is_kept { a = 0; e = 0 }; kept_after_def b 0; kept_in_def b 0; cells_is b; kept_step b 0

(* The first three lines, and how many there are: two for each kept cell, and eleven. *)
let (head_told @ total) (b : accepted) : {u : unit | let l = all_lines b in
      line_at l 0Z === Some { word = Side; numbers = [Bigint.of_int (side b)] } && line_at l 1Z === Some { word = Found; numbers = [how_many (all_with b Is_found)] }
      && line_at l 2Z === Some { word = Kept; numbers = [kept_cells b] } && lines_in l = Bigint.add 11Z (Bigint.mul 2Z (kept_cells b))} =
  start_of b 0Z; head_line_def b 0; head_line_def b 1; head_line_def b 2; one_def Side (side b); one_def Found (found b (cells b)); one_def Kept (kept_in b (cells b));
  kept_cells_def b; cells_told b Is_found { a = 0; e = 0 }; cells_told b Is_kept { a = 0; e = 0 }; cells_is b; cells_then b 0 0Z; residuals_then b 0 0Z; district_lines b

(* The numbers of the two lines of a kept cell. *)
let[@def] cell_says (b : bytes) (n : int) (k : cell) : Bigint.t list = [Bigint.of_int n; Bigint.of_int k.a; Bigint.of_int k.e; size_of_cell b k]
let[@def] residual_says (b : bytes) (n : int) (k : cell) : Bigint.t list =
  let known = pixels_of b (Known_in k) in let actual = area_of (pixels_of b (Lost_in k)) in [Bigint.of_int n; length known; actual; densities b known; Bigint.sub (densities b known) actual]
(* For each number from 1 to that of the kept cells there is one cell with it, its first line is line 2 + [n], and its second one comes as many lines later as there are kept cells. *)
let (cell_told @ total) (b : accepted) (n : {n : int | 1 <= n && Bigint.( <= ) (Bigint.of_int n) (kept_cells b)}) :
    {k : cell | has b Is_kept k && number b (place_number b k) = n
      && line_at (all_lines b) (Bigint.of_int (2 + n)) === Some { word = Cell; numbers = cell_says b n k }
      && line_at (all_lines b) (Bigint.add (kept_cells b) (Bigint.of_int (2 + n))) === Some { word = Residual; numbers = residual_says b n k }} =
  cells_is b; accepted_is b; kept_cells_def b; cells_told b Is_kept { a = 0; e = 0 };
  let k = with_number b (cells b) n in let c = place_number b k in
  has_def b Is_kept k; number_on b k; status_is b Is_kept k; status_at_def b Is_kept c; number_def b c; kept_in_def b (c + 1); kept_in_is b c;
  let i = Bigint.of_int (n - 1) in start_of b i; cell_there b 0 c; kept_after_def b 0; kept_after_def b c; kept_in_def b 0;
  start_of b (Bigint.add (kept_cells b) i); cells_then b 0 i;
  cell_line_def b c; cell_says_def b n k; size_told b k; residual_line_def b c; residual_says_def b n k;
  cell_on_def b (Known_in k); cell_on_def b (Lost_in k); counted_by_def b (Known_in k); counted_by_def b (Lost_in k); added_by_def b (Known_in k); count_told b (Known_in k); count_told b (Lost_in k); densities_told b (Known_in k);
  area_of_def (pixels_of b (Lost_in k)); count_is b (Lost c); area_def (sum b (Lost c)); sum_def b (Expected c); total_is b (Expected c) (pixels b);
  k

(* The last eight lines, with the figures of [District_laws.district_told]. *)
let (figures_told @ total) (b : accepted) : {u : unit | let l = all_lines b in let f = figures_of b in let at i = line_at l (Bigint.add (Bigint.mul 2Z (kept_cells b)) i) in
      at 3Z === Some { word = Unjudged; numbers = [f.unknown] } && at 4Z === Some { word = Eligible; numbers = [f.able] } && at 5Z === Some { word = Observed; numbers = [f.gone] } && at 6Z === Some { word = Predicted; numbers = [f.expected] }
      && at 7Z === Some { word = Difference; numbers = [f.more] } && at 8Z === Some { word = Error; numbers = [f.wrong_by] } && at 9Z === Some { word = Observed_share; numbers = [f.gone_share] } && at 10Z === Some { word = Predicted_share; numbers = [f.expected_share] }
      && district_is b f} =
  district_told b; figures_of_def b; district_lines b; start_of b 0Z; let k = kept_cells b in
  let (there @ total) (i : {i : int | 0 <= i && i < 8}) : {u : unit | line_at (all_lines b) (Bigint.add (Bigint.mul 2Z k) (Bigint.of_int (3 + i))) === line_at (district_from b 0) (Bigint.of_int i)} =
    let i = Bigint.of_int i in start_of b (Bigint.add (Bigint.mul 2Z k) i); cells_is b; cells_then b 0 (Bigint.add k i); residuals_then b 0 i in
  there 0; there 1; there 2; there 3; there 4; there 5; there 6; there 7;
  district_line_def b 0; district_line_def b 1; district_line_def b 2; district_line_def b 3; district_line_def b 4; district_line_def b 5; district_line_def b 6; district_line_def b 7;
  one_def Unjudged (sum b Rule_spec.Unjudged); one_def Eligible (area (sum b Rule_spec.Eligible)); one_def Observed (area (sum b Seen)); one_def Predicted (sum b Rule_spec.Predicted); one_def Difference (difference b)
