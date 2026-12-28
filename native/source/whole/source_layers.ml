(* The arrays that the finished stages take: maps, soil, gradients and areas of the window. *)
open Stages
open Parts
open Shared_whole
open Source_spec
open Source_laws

type window = Outline_answer.window
type near = {n : int | -1_000_000_000_000 <= n && n <= 1_000_000_000_000}
type index = {i : int | 0 <= i && i <= 40_000}

(* {1 Soil and gradient} *)

module Target = struct
  open Bigint
  (* The rows and the columns of the window as a grid for [Regrid]. *)
  let[@def] rows (g : Outline_spec.grid) (row : int) (size : int) : Grid_spec.axis =
    let h : Bigint.t = g.half_height in { origin = of_int row * (2Z * h) - g.north; step = 2Z * h; size }
  let[@def] cols (g : Outline_spec.grid) (col : int) (size : int) : Grid_spec.axis =
    let h : Bigint.t = g.half_width in { origin = of_int col * (2Z * h) + g.west; step = 2Z * h; size }

  let (centres @ total) (g : Outline_spec.grid) (row : near) (col : near) (height : int) (width : int) (i : index) :
      {u : unit | Grid_spec.Twice.centre (rows g row height) i = -2Z * Outline_spec.centre_y g (Stdlib.( + ) row i)
        && Grid_spec.Twice.centre (cols g col width) i = 2Z * Outline_spec.centre_x g (Stdlib.( + ) col i)} =
    rows_def g row height; cols_def g col width; Grid_spec.Twice.centre_def (rows g row height) i;
      Grid_spec.Twice.centre_def (cols g col width) i;
    Outline_spec.centre_y_def g (Stdlib.( + ) row i); Outline_spec.centre_x_def g (Stdlib.( + ) col i);
    let expand (a : Bigint.t) (i : Bigint.t) (h : Bigint.t) :
        {u : unit | 2Z * (a * (2Z * h)) + (2Z * i + 1Z) * (2Z * h) = 2Z * ((2Z * (a + i) + 1Z) * h)} = () in
    expand (of_int row) (of_int i) g.half_height; expand (of_int col) (of_int i) g.half_width
end

type good_layer = {l : layer | Grid_spec.good l.rows && Grid_spec.good l.cols && l.rows.size <= 1_000_000_000_000
  && l.cols.size <= 1_000_000_000_000}

let (value @ total) (l : good_layer) (g : Outline_spec.grid) (w : {w : window | -999_999_999_999 < w.row
  && w.row <= 999_999_999_999
      && -999_999_999_999 < w.col && w.col <= 999_999_999_999 && w.height <= 40_000 && w.width <= 40_000})
    (row_of : {p : int iarray | Grid_spec.placed First l.rows (Target.rows g w.row w.height) p})
    (col_of : {p : int iarray | Grid_spec.placed First l.cols (Target.cols g w.col w.width) p})
    (source : {s : Regrid.grid | s.rows === l.rows && s.cols === l.cols})
    (target : {t : Regrid.grid | t.rows === Target.rows g w.row w.height && t.cols === Target.cols g w.col w.width})
    (i : {i : int | 0 <= i && i < w.height}) (c : {c : int | 0 <= c && c < w.width}) :
    {v : int | v = under l g (w.row + i) (w.col + c)} =
  ghost_ (Target.rows_def g w.row w.height; Target.cols_def g w.col w.width);
  let t = Regrid.take First source target (-1) l.cells row_of col_of i c in
  ghost_ (one_holder l.rows target.rows i t.y; one_holder l.cols target.cols c t.x;
          Target.centres g w.row w.col w.height w.width i; Target.centres g w.row w.col w.height w.width c;
          under_def l g (w.row + i) (w.col + c));
  t.value

let (cell @ total) (a : Land_spec.layer) (i : int) (c : int) : {v : int | v = Land_spec.under a i c} =
  ghost_ (Land_spec.under_def a i c);
  if 0 <= i && i < Iarray.length a then Join_kernel.get (Iarray.Refined.get a i) c else -1

let rec (check_cells @ total) (q : quantity) (s : scene) (a : Land_spec.layer) (i : int) (r : int) (col : int) (width : int)
    (value : ((c : {c : int | 0 <= c && c < width}) -> {v : int | v = wanted q s r (col + c)}) @ total) (n : {n : int | 0 <= n
      && n <= width}) :
    {b : bool | b = cells_held q s a i r col n} =
  ghost_ (cells_held_def q s a i r col n);
  if n = 0 then true else cell a i (n - 1) = value (n - 1) && check_cells q s a i r col width value (n - 1)
[@@decreases let n : int = n in n]

let rec (check_layer @ total) (q : quantity) (s : scene) (a : Land_spec.layer) (row : int) (height : int) (col : int)
  (width : {n : int | 0 <= n})
    (value : ((i : {i : int | 0 <= i && i < height}) -> (c : {c : int | 0 <= c && c < width}) -> {v : int | v =
      wanted q s (row + i) (col + c)}) @ total)
    (n : {n : int | 0 <= n && n <= height}) : {b : bool | b = layer_held q s a row n col width} =
  ghost_ (layer_held_def q s a row n col width);
  if n = 0 then true
  else begin
    let i : {i : int | 0 <= i && i < height && i = n - 1} = n - 1 in
    let r : {r : int | r = row + i} = row + i in
    let (of_row @ total) (c : {c : int | 0 <= c && c < width}) : {v : int | v = wanted q s r (col + c)} = value i c in
    check_cells q s a i r col width of_row width && check_layer q s a row height col width value i
  end
[@@decreases let n : int = n in n]

let wrong () = failwith "an array was filled wrongly"

let (bin @ total) (b : bins) (slope : int) : {v : int | v = gradient b slope} = gradient b slope

(* The layer of a window. Library code fills it, and then every cell is compared with the one under
   the centre of the pixel. *)
let layer (q : quantity) (s : scene) (l : {l : good_layer | l === (match q with Soil -> s.soil | Gradient -> s.slope)})
    (w : {w : window | fits s w}) : {a : Land_spec.layer | layer_held q s a w.row w.height w.col w.width} =
  ghost_ (fits_def s w; Outline_answer.window_right_def s.grid s.region w);
  let source : Regrid.grid = { rows = l.rows; cols = l.cols } in
  let target : Regrid.grid = { rows = Target.rows s.grid w.row w.height; cols = Target.cols s.grid w.col w.width } in
  let row_of = Regrid.sure_sources First source.rows target.rows in
  let col_of = Regrid.sure_sources First source.cols target.cols in
  let (value @ total) (i : {i : int | 0 <= i && i < w.height}) (c : {c : int | 0 <= c && c < w.width}) :
      {v : int | v = wanted q s (w.row + i) (w.col + c)} =
    ghost_ (wanted_def q s (w.row + i) (w.col + c));
    let v = value l s.grid w row_of col_of source target i c in
    match q with Soil -> v | Gradient -> bin s.bins v in
  let a : Land_spec.layer = Iarray.of_list (List.init w.height (fun i -> Regrid.list w.width (fun c ->
    if 0 <= i && i < w.height && 0 <= c && c < w.width then value i c else -1))) in
  if check_layer q s a w.row w.height w.col w.width value w.height then a else wrong ()

(* {1 Areas} *)

let[@inline] (area_of @ total) (g : ground) (r : int) : {v : int | v = (ground_at g) r} =
  ghost_ (ground_at_def g r); Join_kernel.get g.cm2 (r - g.first)

let[@inline] (is_good @ total) (a : int) : {b : bool | b = is_area a} = is_area a

(* The last of the [n] rows from row [row] on that has no area. *)
let rec (without @ total) (g : ground) (row : int) (n : {n : int | 0 <= n}) :
    {o : int option | match o with Some i -> 0 <= i && i < n && is_area ((ground_at g) (row + i)) =
      false | None -> all_areas g row n} =
  ghost_ (all_areas_def g row n);
  if n = 0 then None else if is_good (area_of g (row + (n - 1))) then without g row (n - 1) else Some (n - 1)
[@@decreases let n : int = n in n]

let rec (check_areas @ total) (cm2 : (int -> int) @ total) (row : int) (height : int)
    (value : ((i : {i : int | 0 <= i && i < height}) -> {v : int | v = cm2 (row + i)}) @ total) (a : Zone.areas)
    (n : {n : int | 0 <= n && n <= height && n <= Iarray.length a}) : {b : bool | b = ground_held cm2 a row n} =
  ghost_ (ground_held_def cm2 a row n);
  if n = 0 then true else Zone_kernel.ground a (n - 1) = value (n - 1) && check_areas cm2 row height value a (n - 1)
[@@decreases let n : int = n in n]

(* [value] gives the area of each of the [n] rows from row [row] on. *)
let areas (cm2 : (int -> int) @ total) (row : int) (n : {n : int | 0 <= n})
    (value : ((i : {i : int | 0 <= i && i < n}) -> {v : int | v = cm2 (row + i)}) @ total) :
    {a : Zone.areas | ground_held cm2 a row n} =
  let a = Zone_input.areas n (fun i -> if 0 <= i && i < n then value i else 0) in
  if Iarray.length a = n && check_areas cm2 row n value a n then a else wrong ()

(* {1 Maps} *)

let[@def] rec maps_listed (s : scene) (w : window) (l : cover list) (zs : Zone.rows list) =
  match l with
  | [] -> (match zs with [] -> true | _ :: _ -> false)
  | t :: rest -> (match zs with [] -> false | z :: zs -> map_held s w t z && maps_listed s w rest zs)

let rec map_list (s : scene) (w : {w : window | fits s w})
  (l : {l : cover list | all_whole l}) : {zs : Zone.rows list | maps_listed s w l zs} =
  ghost_ (all_whole_def l; fits_def s w);
  match l with
  | [] -> let none : Zone.rows list = [] in ghost_ (maps_listed_def s w l none); none
  | t :: rest ->
    let z = Outline_map.map s.grid s.region t.raster w in
    let zs : Zone.rows list = z :: map_list s w rest in
    ghost_ (map_held_def s w t z; maps_listed_def s w l zs); zs

type few = {n : int | 0 <= n && n <= 40_000}

(* There are at most 80 years. *)
let rec (few_years @ total) (l : cover list) (year : {y : int | 2017 <= y && y <= 2097 && years_from l y}) :
    {u : unit | 0 <= years_of l && years_of l <= 2097 - year} =
  years_from_def l year; years_of_def l; match l with [] -> () | _ :: rest -> few_years rest (year + 1)

let rec (maps_copied @ total) (s : scene) (w : window) (l : cover list) (year : {y : int | 2017 <= y && y <= 2097
  && years_from l y}) (maps : Pixel_spec.maps) (rest : Zone.rows list)
    (n : {n : few | Iarray.length maps = n || (Iarray.length maps <= n && rest === [])})
    (i : {i : int | 0 <= i && i <= Iarray.length maps && years_of l = n - i && maps_listed s w l (Outline_map.put maps i rest)}) :
    {u : unit | maps_held s w l maps i} =
  Outline_map.put_def maps i rest; maps_listed_def s w l (Outline_map.put maps i rest); maps_held_def s w l maps i;
    years_of_def l;
  years_from_def l year; Outline_map.item_def maps i;
  match l with
  | [] -> ()
  | _ :: more -> few_years more (year + 1); if i < Iarray.length maps then maps_copied s w more (year + 1) maps rest n (i + 1)
    else ()
[@@decreases let i : int = i in Iarray.length maps - i]

let maps (s : scene) (w : {w : window | fits s w}) (n : {n : few | all_whole s.covers && years_from s.covers 2017
  && years_of s.covers = n}) :
    {m : Pixel_spec.maps | maps_held s w s.covers m 0} =
  let maps, rest = Outline_map.copy (map_list s w s.covers) n in
  ghost_ (maps_copied s w s.covers 2017 maps rest n 0); maps
