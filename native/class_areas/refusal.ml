(* What is refused, a second time: a refused input has something that is outside the ranges of section 2,
   and an accepted input has nothing of the kind. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Plain

(* {1 The table, by the length of its lists} *)

let[@def] rec size_of : ('a : immutable_data). 'a list @ immutable total -> Bigint.t = fun l -> match l with [] -> 0Z | _ :: later -> Bigint.add (size_of later) 1Z

let[@def] in_16_bits (v : int) = v > -32_769 && v < 32_768

let[@def] rec good_ranges (l : range list) = match l with [] -> true | a :: later -> good_ranges later && in_16_bits a.lo && in_16_bits a.hi && not (a.hi < a.lo)

let[@def] from_to (low : Bigint.t) (n : Bigint.t) (high : Bigint.t) = Bigint.( <= ) low n && Bigint.( <= ) n high

let[@def] rec good_tests (maps : int) (l : test list) =
  match l with [] -> true | t :: later -> good_tests maps later && not (t.map < 0 || t.map >= maps) && from_to 1Z (size_of t.ranges) 64Z && good_ranges t.ranges

let[@def] good_selection (maps : int) (s : selection) = not (s.word <> 1 && s.word <> 2) && Bigint.( <= ) (size_of s.tests) 20Z && good_tests maps s.tests

let[@def] rec good_terms (maps : int) (l : term list) = match l with [] -> true | t :: later -> good_terms maps later && t.weight > 0 && t.weight < 11 && good_selection maps t.what

let[@def] good_figure (maps : int) (f : figure) =
  from_to 1Z (size_of f.terms) 20Z && good_terms maps f.terms && (match f.below with Some b -> good_selection maps b | None -> true)

let[@def] rec good_figures (maps : int) (l : figure list) = match l with [] -> true | f :: later -> good_figures maps later && good_figure maps f

let[@def] rec good_fill (l : int list) = match l with [] -> true | v :: later -> good_fill later && (gap v || in_16_bits v)

let[@def] good_table (x : input @ immutable total) =
  let maps = Iarray.length x.maps in
  size_of x.fill = Bigint.of_int maps && good_fill x.fill && from_to 1Z (size_of x.figures) 200Z && good_figures maps x.figures

(* {1 One thing that is wrong}  With its place: a row, a row and a column, or a map, a row and a column. *)

type wrong =
  | Sheds | Rows | Cols | Too_many_pixels | Too_much_land | Table
  | Ground_rows | Ground_at of int
  | Id_rows | Id_cols of int | Id_at of int * int
  | Maps | Map_rows of int | Map_cols of int * int | Class_at of int * int * int

(* The areas of the pixels from row [r] on. *)
let[@def] rec land_from (x : input @ immutable total) (r : int) (n : int) : Bigint.t = if r < n then Bigint.add (Bigint.of_int (ground x r)) (land_from x (r + 1) n) else 0Z
[@@decreases let r : int = r in let n : int = n in if r < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int r) else 0Z]

let[@def] is_wrong (x : input @ immutable total) (w : wrong) =
  match w with
  | Sheds -> x.sheds <= 0 || x.sheds > 1_000_000
  | Rows -> x.rows <= 0 || x.rows > 1_000_000
  | Cols -> x.cols <= 0 || x.cols > 1_000_000
  | Too_many_pixels -> Bigint.( > ) (Bigint.mul (Bigint.of_int x.cols) (Bigint.of_int x.rows)) 1_000_000_000Z
  | Too_much_land -> Bigint.( > ) (Bigint.mul (land_from x 0 x.rows) (Bigint.of_int x.cols)) 10_000_000_000_000_000Z
  | Table -> not (good_table x)
  | Ground_rows -> Iarray.length x.ground <> x.rows
  | Ground_at r -> 0 <= r && r < Iarray.length x.ground && (ground x r <= 0 || ground x r > 100_000_000_000)
  | Id_rows -> Iarray.length x.ids <> x.rows
  | Id_cols r -> (match Vox_iarray.at x.ids r with Some row -> Iarray.length row <> x.cols | None -> false)
  | Id_at (r, c) -> (match Vox_iarray.at x.ids r with Some row -> (match Vox_iarray.at row c with Some v -> v < 0 || v > x.sheds | None -> false) | None -> false)
  | Maps -> Iarray.length x.maps = 0 || Iarray.length x.maps > 20
  | Map_rows m -> (match Vox_iarray.at x.maps m with Some g -> Iarray.length g <> x.rows | None -> false)
  | Map_cols (m, r) -> (match Vox_iarray.at x.maps m with Some g -> (match Vox_iarray.at g r with Some row -> Iarray.length row <> x.cols | None -> false) | None -> false)
  | Class_at (m, r, c) ->
    (match Vox_iarray.at x.maps m with
     | Some g -> (match Vox_iarray.at g r with Some row -> (match Vox_iarray.at row c with Some v -> not (gap v) && not (in_16_bits v) | None -> false) | None -> false)
     | None -> false)

(* {1 Both say the same of a table} *)

type few = {n : int | 0 <= n && n <= 1_000}

let rec (counts_up @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Bigint.( <= ) 0Z (size_of l)} = fun l -> size_of_def l; match l with [] -> () | _ :: later -> counts_up later

let rec (ranges_agree @ total) (most : few) (l : range list) : {u : unit | ranges_ok most l = (Bigint.( <= ) (size_of l) (Bigint.of_int most) && good_ranges l)} =
  ranges_ok_def most l; size_of_def l; good_ranges_def l; match l with [] -> () | a :: later -> in_16_bits_def a.lo; in_16_bits_def a.hi; counts_up later; if most > 0 then ranges_agree (most - 1) later else ()

let rec (tests_agree @ total) (maps : int) (most : few) (l : test list) : {u : unit | tests_ok maps most l = (Bigint.( <= ) (size_of l) (Bigint.of_int most) && good_tests maps l)} =
  tests_ok_def maps most l; size_of_def l; good_tests_def maps l;
  match l with
  | [] -> ()
  | t :: later ->
    counts_up later; ranges_agree 64 t.ranges; from_to_def 1Z (size_of t.ranges) 64Z; size_of_def t.ranges; (match t.ranges with [] -> () | _ :: l -> counts_up l);
    if most > 0 then tests_agree maps (most - 1) later else ()

let (selections_agree @ total) (maps : int) (s : selection) : {u : unit | selection_ok maps s = good_selection maps s} = selection_ok_def maps s; good_selection_def maps s; tests_agree maps 20 s.tests

let rec (terms_agree @ total) (maps : int) (most : few) (l : term list) : {u : unit | terms_ok maps most l = (Bigint.( <= ) (size_of l) (Bigint.of_int most) && good_terms maps l)} =
  terms_ok_def maps most l; size_of_def l; good_terms_def maps l;
  match l with [] -> () | t :: later -> counts_up later; selections_agree maps t.what; if most > 0 then terms_agree maps (most - 1) later else ()

let rec (figures_agree @ total) (maps : int) (most : few) (l : figure list) : {u : unit | figures_ok maps most l = (Bigint.( <= ) (size_of l) (Bigint.of_int most) && good_figures maps l)} =
  figures_ok_def maps most l; size_of_def l; good_figures_def maps l;
  match l with
  | [] -> ()
  | f :: later ->
    counts_up later; figure_ok_def maps f; good_figure_def maps f; terms_agree maps 20 f.terms; from_to_def 1Z (size_of f.terms) 20Z; size_of_def f.terms; (match f.terms with [] -> () | _ :: l -> counts_up l);
    (match f.below with None -> () | Some b -> selections_agree maps b); if most > 0 then figures_agree maps (most - 1) later else ()

let rec (fills_agree @ total) (maps : {m : int | 0 <= m}) (l : int list) : {u : unit | fill_ok maps l = (size_of l = Bigint.of_int maps && good_fill l)} =
  fill_ok_def maps l; size_of_def l; good_fill_def l;
  match l with [] -> () | v :: later -> counts_up later; class_ok_def v; gap_def v; in_16_bits_def v; if maps > 0 then fills_agree (maps - 1) later else ()

let (tables_agree @ total) (x : input) : {u : unit | table_ok x = good_table x} =
  let maps = Iarray.length x.maps in
  table_ok_def x; good_table_def x; fills_agree maps x.fill; figures_agree maps 200 x.figures; from_to_def 1Z (size_of x.figures) 200Z; size_of_def x.figures;
  match x.figures with [] -> () | _ :: l -> counts_up l

(* {1 The land} *)

let rec (land_is @ total) (x : input) (r : {r : int | 0 <= r}) (n : {n : int | r <= n && n = Iarray.length x.ground}) : {u : unit | Bigint.add (sum x.ground r) (land_from x r n) = sum x.ground n} =
  land_from_def x r n;
  if r < n then begin sum_def x.ground (r + 1); ground_def x r; item_def x.ground r; Vox_iarray.at_get x.ground r; land_is x (r + 1) n end else ()
[@@decreases let r : int = r in let n : int = n in n - r]

(* {1 The two directions} *)

(* An accepted input has nothing wrong, wherever one looks. *)
let (nothing_wrong @ total) (x : {x : input | accepted x}) (w : wrong) : {u : unit | not (is_wrong x w)} =
  accepted_def x; pixels_ok_def x; tables_agree x; is_wrong_def x w;
  match w with
  | Too_many_pixels -> product_def x.rows (Bigint.of_int x.cols)
  | Too_much_land -> product_def x.cols (sum x.ground x.rows); land_is x 0 x.rows; sum_def x.ground 0
  | Ground_at r -> if 0 <= r && r < x.rows then begin ground_at x r; ground_def x r; item_def x.ground r; Vox_iarray.at_get x.ground r end else ()
  | Id_cols r -> Vox_iarray.at_outside x.ids r; if 0 <= r && r < x.rows then ids_at x r 0 else ()
  | Id_at (r, c) ->
    Vox_iarray.at_outside x.ids r;
    if 0 <= r && r < x.rows then begin
      ids_at x r 0;
      match Vox_iarray.at x.ids r with
      | None -> ()
      | Some row -> Vox_iarray.at_outside row c; if 0 <= c && c < x.cols then begin ids_at x r c; item_def row c; Vox_iarray.at_get row c end else ()
    end else ()
  | Map_rows m ->
    Vox_iarray.at_outside x.maps m;
    if 0 <= m && m < Iarray.length x.maps then begin Fill.every_at ((grid_ok x.rows) x.cols) x.maps m 0 (Iarray.length x.maps); Vox_iarray.at_get x.maps m; grid_ok_def x.rows x.cols m (Iarray.Refined.get x.maps m) end else ()
  | Map_cols (m, r) ->
    Vox_iarray.at_outside x.maps m;
    if 0 <= m && m < Iarray.length x.maps then begin
      Fill.every_at ((grid_ok x.rows) x.cols) x.maps m 0 (Iarray.length x.maps); Vox_iarray.at_get x.maps m; let g = Iarray.Refined.get x.maps m in grid_ok_def x.rows x.cols m g;
      Vox_iarray.at_outside g r; if 0 <= r && r < x.rows then map_at x m r else ()
    end else ()
  | Class_at (m, r, c) ->
    Vox_iarray.at_outside x.maps m;
    if 0 <= m && m < Iarray.length x.maps then begin
      Fill.every_at ((grid_ok x.rows) x.cols) x.maps m 0 (Iarray.length x.maps); Vox_iarray.at_get x.maps m; let g = Iarray.Refined.get x.maps m in grid_ok_def x.rows x.cols m g;
      Vox_iarray.at_outside g r;
      if 0 <= r && r < x.rows then begin
        Fill.every_at (map_row_ok x.cols) g r 0 x.rows; Vox_iarray.at_get g r; let row = Iarray.Refined.get g r in map_row_ok_def x.cols r row; Vox_iarray.at_outside row c;
        if 0 <= c && c < x.cols then begin
          let v = Iarray.Refined.get row c in
          Fill.every_at map_ok row c 0 x.cols; Vox_iarray.at_get row c; map_ok_def c v; class_ok_def v; gap_def v; in_16_bits_def v
        end else ()
      end else ()
    end else ()
  | _ -> ()

(* A refused input has something wrong, and this is where. *)
let (what_is_wrong @ total) (x : {x : input | not (accepted x)}) : {w : wrong | is_wrong x w} =
  ghost_ (accepted_def x; pixels_ok_def x; tables_agree x; is_wrong_def x Sheds; is_wrong_def x Rows; is_wrong_def x Cols; is_wrong_def x Too_many_pixels; is_wrong_def x Too_much_land;
    is_wrong_def x Table; is_wrong_def x Ground_rows; is_wrong_def x Id_rows; is_wrong_def x Maps; product_def x.rows (Bigint.of_int x.cols); product_def x.cols (sum x.ground x.rows));
  if not (table_ok x) then Table
  else if x.sheds < 1 || 1_000_000 < x.sheds then Sheds
  else if x.rows < 1 || 1_000_000 < x.rows then Rows
  else if x.cols < 1 || 1_000_000 < x.cols then Cols
  else if not (Bigint.( <= ) (product x.rows (Bigint.of_int x.cols)) 1_000_000_000Z) then Too_many_pixels
  else if Iarray.length x.ground <> x.rows then Ground_rows
  else if not (Fill.every ground_ok x.ground 0 (Iarray.length x.ground)) then begin
    let r = Fill.place ground_ok x.ground 0 in
    ghost_ (Vox_iarray.at_get x.ground r; ground_ok_def r (Iarray.Refined.get x.ground r); ground_def x r; is_wrong_def x (Ground_at r)); Ground_at r
  end
  else if not (Bigint.( <= ) (product x.cols (sum x.ground x.rows)) 10_000_000_000_000_000Z) then begin ghost_ (land_is x 0 x.rows; sum_def x.ground 0); Too_much_land end
  else if Iarray.length x.ids <> x.rows then Id_rows
  else if not (Fill.every ((ids_row_ok x.sheds) x.cols) x.ids 0 (Iarray.length x.ids)) then begin
    let r = Fill.place ((ids_row_ok x.sheds) x.cols) x.ids 0 in
    let row = Iarray.Refined.get x.ids r in
    ghost_ (Vox_iarray.at_get x.ids r; ids_row_ok_def x.sheds x.cols r row; is_wrong_def x (Id_cols r));
    if Iarray.length row <> x.cols then Id_cols r
    else begin
      let c = Fill.place (id_ok x.sheds) row 0 in
      ghost_ (Vox_iarray.at_get row c; id_ok_def x.sheds c (Iarray.Refined.get row c); is_wrong_def x (Id_at (r, c))); Id_at (r, c)
    end
  end
  else if Iarray.length x.maps < 1 || 20 < Iarray.length x.maps then Maps
  else begin
    let m = Fill.place ((grid_ok x.rows) x.cols) x.maps 0 in
    let g = Iarray.Refined.get x.maps m in
    ghost_ (Vox_iarray.at_get x.maps m; grid_ok_def x.rows x.cols m g; is_wrong_def x (Map_rows m));
    if Iarray.length g <> x.rows then Map_rows m
    else begin
      let r = Fill.place (map_row_ok x.cols) g 0 in
      let row = Iarray.Refined.get g r in
      ghost_ (Vox_iarray.at_get g r; map_row_ok_def x.cols r row; is_wrong_def x (Map_cols (m, r)));
      if Iarray.length row <> x.cols then Map_cols (m, r)
      else begin
        let c = Fill.place map_ok row 0 in
        let v = ghost_ (Iarray.Refined.get row c) in
        ghost_ (Vox_iarray.at_get row c; map_ok_def c v; class_ok_def v; gap_def v; in_16_bits_def v; is_wrong_def x (Class_at (m, r, c))); Class_at (m, r, c)
      end
    end
  end
