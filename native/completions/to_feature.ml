(* Entry 222, distance-to-feature-raster: the distance of every pixel from the nearest road, drainage line or settlement.

   Distances are in millimetres. The width of a pixel is the root of its ground area, which each row has of its own. *)
open Spec
open Near_laws
open Distances

(* [Roads m]: a pixel with a road has 1. [Drainage m]: a pixel has the Strahler order of its line, and the orders 3 to 7
   count. [Settlements (tie, years)]: the land cover maps of three years, the latest last, of which the most frequent class
   is to be 1, built-up. *)
type feature = Roads of grid | Drainage of grid | Settlements of tie * grid iarray

(* [ground] has the square centimetres of a pixel of each row. *)
type input = { feature : feature; ground : int iarray }

(* {1 What is accepted} *)

(* Three maps of one shape. *)
let[@def] three (years : grid iarray) =
  if Iarray.length years = 3 then
    let i0 : {i : int | 0 <= i && i < Iarray.length years} = 0 in
    let i1 : {i : int | 0 <= i && i < Iarray.length years} = 1 in
    let i2 : {i : int | 0 <= i && i < Iarray.length years} = 2 in
    let a : grid = Iarray.Refined.get years i0 in
    let b : grid = Iarray.Refined.get years i1 in
    let c : grid = Iarray.Refined.get years i2 in
    is_map a && is_map b && is_map c && Iarray.length b = Iarray.length a && Iarray.length c = Iarray.length a
    && columns_in b = columns_in a && columns_in c = columns_in a
  else false

let[@def] first_rows (years : grid iarray) =
  if 0 < Iarray.length years then
    let i0 : {i : int | 0 <= i && i < Iarray.length years} = 0 in
    let a : grid = Iarray.Refined.get years i0 in
    Iarray.length a
  else 0
let[@def] first_columns (years : grid iarray) =
  if 0 < Iarray.length years then
    let i0 : {i : int | 0 <= i && i < Iarray.length years} = 0 in
    let a : grid = Iarray.Refined.get years i0 in
    columns_in a
  else 0

(* The rows and the columns of the maps. *)
let[@def] rows_in (f : feature) = match f with Roads m | Drainage m -> Iarray.length m | Settlements (_, years) -> first_rows years
let[@def] columns_of (f : feature) = match f with Roads m | Drainage m -> columns_in m | Settlements (_, years) -> first_columns years

let[@def] accepted (i : input) =
  (match i.feature with Roads m | Drainage m -> is_map m | Settlements (_, years) -> three years)
  && good_size (Ground i.ground) (rows_in i.feature)

(* {1 Definition} *)

(* What is marked: the layer belongs to the feature. *)
let[@def] is_layer (f : feature) (l : layer) : bool @ ghost = ghost_ (
  match f, l with
  | Roads m, Marked z -> is_mask { low = 1; high = 1; gap = None } m z
  | Drainage m, Marked z -> is_mask { low = 3; high = 7; gap = None } m z
  | Settlements (tie, years), Built_up (tie', years') -> tie === tie' && years === years'
  | _ -> false)

type maps = { layer : layer; distances : grid }

let[@def] measured (i : input) (r : maps) : bool @ ghost = ghost_ (
  is_layer i.feature r.layer && Iarray.length r.distances = rows_in i.feature
  && Fill.every (is_row r.layer (Ground i.ground) (rows_in i.feature) (columns_of i.feature)) r.distances 0 (rows_in i.feature))

(* Nothing when, and only when, the input is refused. *)
let[@def] right (i : input) (o : maps option) : bool @ ghost = ghost_ (
  match o with None -> not (accepted i) | Some r -> accepted i && measured i r)

(* {1 The program} *)

let (check_three @ total) (years : grid iarray) : {b : bool | b = three years} =
  ghost_ (three_def years);
  if Iarray.length years = 3 then begin
    let a = Iarray.Refined.get years 0 in let b = Iarray.Refined.get years 1 in let c = Iarray.Refined.get years 2 in
    check_map a && check_map b && check_map c && Iarray.length b = Iarray.length a && Iarray.length c = Iarray.length a
    && count_columns b = count_columns a && count_columns c = count_columns a
  end else false

type shape = #{ h : int; w : int }
let (shape @ total) (f : feature) : {s : shape | s.#h = rows_in f && s.#w = columns_of f} =
  ghost_ (rows_in_def f; columns_of_def f);
  match f with
  | Roads m | Drainage m -> #{ h = Iarray.length m; w = count_columns m }
  | Settlements (_, years) ->
    ghost_ (first_rows_def years; first_columns_def years);
    if 0 < Iarray.length years then begin let a = Iarray.Refined.get years 0 in #{ h = Iarray.length a; w = count_columns a } end
    else #{ h = 0; w = 0 }

let to_feature (i : input) : {o : maps option | right i o} =
  let f = i.feature in
  ghost_ (accepted_def i);
  let #{ h; w } = shape f in
  let fine = match f with Roads m | Drainage m -> check_map m | Settlements (_, years) -> check_three years in
  if fine && check_size (Ground i.ground) h then begin
    let layer = match f with
      | Roads m -> let z = mask { low = 1; high = 1; gap = None } m in Marked z
      | Drainage m -> let z = mask { low = 3; high = 7; gap = None } m in Marked z
      | Settlements (tie, years) -> Built_up (tie, years) in
    ghost_ (is_layer_def f layer; rows_in_def f; columns_of_def f;
      match f with
      | Roads m | Drainage m -> is_map_def m; columns_in_def m
      | Settlements (_, years) -> three_def years; first_rows_def years; first_columns_def years;
        let a = Iarray.Refined.get years 0 in is_map_def a; columns_in_def a);
    let distances = distances layer (Ground i.ground) h w in
    let r = { layer; distances } in
    ghost_ (measured_def i r; right_def i (Some r));
    Some r
  end else begin ghost_ (right_def i None); None end

(* {1 A second time, on the values of the maps} *)

let[@def] class_in (years : grid iarray) (k : int) (x : int) (y : int) = layer_cell years k x y
let[@def] is_class (v : int) = 0 < v && v < 14
let[@def] one_if (b : bool) = if b then 1 else 0

(* The most frequent class of three years is 1: two years have it; or one year has it and the other two do not agree on
   another class, and then it depends. When the other two have no class, it is 1. When not, 1 is the lowest class, and it
   is the latest when the last year with a class has it. *)
let[@def] built_up (tie : tie) (a : int) (b : int) (c : int) =
  let ones : int = one_if (a = 1) + one_if (b = 1) + one_if (c = 1) in
  let others : int = one_if (is_class a && a <> 1) + one_if (is_class b && b <> 1) + one_if (is_class c && c <> 1) in
  2 <= ones
  || (ones = 1
      && (others = 0
          || (not (is_class a && a <> 1 && (a = b || a = c)) && not (is_class b && b <> 1 && b = c)
              && (match tie with Lowest -> true | Latest -> c = 1 || (b = 1 && not (is_class c)) | No_class -> false))))

let[@def] is_feature (f : feature) (x : int) (y : int) =
  match f with
  | Roads m -> cell m x y = 1
  | Drainage m -> (match cell m x y with 3 | 4 | 5 | 6 | 7 -> true | _ -> false)
  | Settlements (tie, years) -> built_up tie (class_in years 0 x y) (class_in years 1 x y) (class_in years 2 x y)

let (built_up_is @ total) (tie : tie) (a : int) (b : int) (c : int) : {u : unit | built_up tie a b c = (usual tie a b c = 1)} =
  built_up_def tie a b c; usual_def tie a b c; votes_def a; votes_def b; votes_def c; is_class_def a; is_class_def b; is_class_def c;
  one_if_def (a = 1); one_if_def (b = 1); one_if_def (c = 1);
  one_if_def (is_class a && a <> 1); one_if_def (is_class b && b <> 1); one_if_def (is_class c && c <> 1);
  lower_def a b; lower_def (lower a b) c; votes_def (lower a b)

(* The pixels that the program marks are those of the feature. *)
let (feature_is @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (x : {x : int | 0 <= x && x < columns_of i.feature})
    (y : {y : int | 0 <= y && y < rows_in i.feature}) : {u : unit | yes r.layer x y = is_feature i.feature x y} =
  let f = i.feature in
  accepted_def i; measured_def i r; is_layer_def f r.layer; rows_in_def f; columns_of_def f; is_feature_def f x y;
  match f, r.layer with
  | Roads m, Marked z -> let k = { low = 1; high = 1; gap = None } in marked_says k m z x y; is_wanted_def k (cell m x y)
  | Drainage m, Marked z -> let k = { low = 3; high = 7; gap = None } in marked_says k m z x y; is_wanted_def k (cell m x y)
  | Settlements (tie, years), Built_up (_, _) ->
    yes_def r.layer x y; cover_def tie years x y; class_in_def years 0 x y; class_in_def years 1 x y; class_in_def years 2 x y;
    built_up_is tie (class_in years 0 x y) (class_in years 1 x y) (class_in years 2 x y)
  | _ -> ()

(* The square of the length in millimetres between two centres: the squared pixels between them, times the ground area of a
   pixel of row [y] in square centimetres, times 100. *)
module Length = struct
  open Bigint
  let[@def] span (ground : int iarray) (x : int) (y : int) (i : int) (j : int) =
    ((of_int i - of_int x) * (of_int i - of_int x) + (of_int j - of_int y) * (of_int j - of_int y)) * of_int (Values.item ground y) * 100Z
  let[@def] at_least (d : int) (span : Bigint.t) = of_int d * of_int d <= span
  let[@def] less_than_one_more (d : int) (span : Bigint.t) = span < (of_int d + 1Z) * (of_int d + 1Z)
  let (turned @ total) (a : Bigint.t) (p : Bigint.t) (q : Bigint.t) (r : Bigint.t) (s : Bigint.t) :
      {u : unit | (100Z * a) * ((p - q) * (p - q) + (r - s) * (r - s)) = ((q - p) * (q - p) + (s - r) * (s - r)) * a * 100Z} = ()
  let (none @ total) (d : {d : Bigint.t | 0Z <= d && d * d <= 0Z}) : {u : unit | d = 0Z} = if d = 0Z then () else ()
end

let (span_is @ total) (ground : int iarray) (y : int) (x : int) (i : int) (j : int) :
    {u : unit | Exact.apart (Exact.square_mm (Ground ground) y) x y i j = Length.span ground x y i j} =
  Exact.square_mm_def (Ground ground) y; Exact.apart_def (Exact.square_mm (Ground ground) y) x y i j; Length.span_def ground x y i j;
  Length.turned (Bigint.of_int (Values.item ground y)) (Bigint.of_int x) (Bigint.of_int i) (Bigint.of_int y) (Bigint.of_int j)

let (sizes @ total) (i : {i : input | accepted i}) :
    {u : unit | 0 <= rows_in i.feature && rows_in i.feature <= 1_000_000 && 0 <= columns_of i.feature && columns_of i.feature <= 1_000_000
      && good_size (Ground i.ground) (rows_in i.feature)} =
  let f = i.feature in
  accepted_def i; rows_in_def f; columns_of_def f;
  match f with
  | Roads m | Drainage m -> is_map_def m; columns_in_def m
  | Settlements (_, years) -> three_def years; first_rows_def years; first_columns_def years;
    let a = Iarray.Refined.get years 0 in is_map_def a; columns_in_def a

let (read @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < rows_in i.feature})
    (x : {x : int | 0 <= x && x < columns_of i.feature}) :
    {u : unit | is_distance r.layer (Ground i.ground) (rows_in i.feature) (columns_of i.feature) y x (cell r.distances x y)} =
  let h = rows_in i.feature in let w = columns_of i.feature in let l = r.layer in
  measured_def i r;
  let row = Iarray.Refined.get r.distances y in
  Fill.every_at (is_row l (Ground i.ground) h w) r.distances y 0 h; is_row_def l (Ground i.ground) h w y row;
  Fill.every_at (is_distance l (Ground i.ground) h w y) row x 0 w; cell_def r.distances x y; Values.item_def row x

(* A pixel [(x, y)] with a distance has a pixel of the feature at that distance, to less than a millimetre. *)
let (reached @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < rows_in i.feature})
    (x : {x : int | 0 <= x && x < columns_of i.feature && cell r.distances x y <> -1}) :
    {p : spot | 0 <= p.#column && p.#column < columns_of i.feature && 0 <= p.#line && p.#line < rows_in i.feature
      && is_feature i.feature p.#column p.#line && 0 <= cell r.distances x y
      && Length.at_least (cell r.distances x y) (Length.span i.ground x y p.#column p.#line)
      && Length.less_than_one_more (cell r.distances x y) (Length.span i.ground x y p.#column p.#line)} =
  let h = rows_in i.feature in let w = columns_of i.feature in let d = cell r.distances x y in
  read i r y x; sizes i;
  let p = is_reached r.layer (Ground i.ground) h w y x d in
  feature_is i r p.#column p.#line; span_is i.ground y x p.#column p.#line;
  let q = Length.span i.ground x y p.#column p.#line in
  Exact.is_root_def q d; Length.at_least_def d q; Length.less_than_one_more_def d q;
  p

(* No pixel [(a, b)] of the feature is nearer. When there is one, every pixel has a distance, and it has 0 itself. *)
let (nearest @ total) (i : input) (r : {r : maps | accepted i && measured i r}) (y : {y : int | 0 <= y && y < rows_in i.feature})
    (x : {x : int | 0 <= x && x < columns_of i.feature}) (a : {a : int | 0 <= a && a < columns_of i.feature})
    (b : {b : int | 0 <= b && b < rows_in i.feature && is_feature i.feature a b}) :
    {u : unit | 0 <= cell r.distances x y && Length.at_least (cell r.distances x y) (Length.span i.ground x y a b)
      && (a <> x || b <> y || cell r.distances x y = 0)} =
  let h = rows_in i.feature in let w = columns_of i.feature in let d = cell r.distances x y in
  read i r y x; sizes i; feature_is i r a b;
  none_nearer r.layer (Ground i.ground) h w y x d a b; span_is i.ground y x a b; Length.at_least_def d (Length.span i.ground x y a b);
  if a = x && b = y then begin Length.span_def i.ground x y a b; Length.none (Bigint.of_int d) end else ()
