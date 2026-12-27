(* Known answers, worked out by hand. Prints what is wrong and stops with 1. Not proved. *)
open Cropland_spec

let wrong = ref 0
let seen = ref 0
let check name (ok : bool) = incr seen; if not ok then begin incr wrong; print_endline ("wrong: " ^ name) end

(* {1 Shares}  A year is a list of classes and how many map pixels have each. *)

let year l =
  let n k = match List.assoc_opt k l with Some v -> v | None -> 0 in
  { n1 = n 1; n2 = n 2; n3 = n 3; n4 = n 4; n5 = n 5; n6 = n 6; n7 = n 7; n8 = n 8; n9 = n 9; n10 = n 10; n11 = n 11; n12 = n 12 }
let land_ name l (flag : bool) years_ =
  let t = List.map year l in check name (is_cropland t = flag && Cropland_meaning.rains_lead t = flag && years t = years_)
let () =
  land_ "all of it one crop in the rains" [[8, 5]] true 1;
  land_ "one crop later is not in the rains" [[9, 5]] false 1;
  land_ "two crops" [[10, 5]] true 1; land_ "three crops" [[11, 5]] true 1;
  land_ "no crop" [[1, 5]] false 1; land_ "no data" [[]; []] false 0; land_ "no map" [] false 0;
  land_ "level with trees" [[8, 5; 6, 5]] true 1; land_ "one pixel less than trees" [[8, 5; 6, 6]] false 1;
  List.iter (fun k -> land_ (Printf.sprintf "level with class %d" k) [[8, 5; k, 5]] true 1;
      land_ (Printf.sprintf "one less than class %d" k) [[8, 5; k, 6]] false 1) [1; 2; 3; 4; 5; 6; 7; 9; 12];
  land_ "the three together are more than trees" [[8, 2; 10, 2; 11, 2; 6, 5]] true 1;
  land_ "less than half, and more than any other" [[8, 4; 6, 3; 7, 3; 12, 3]] true 1;
  land_ "the later crop does not count with them" [[8, 3; 9, 4]] false 1;
  land_ "the other classes are not added up" [[8, 3; 6, 2; 12, 2; 1, 2]] true 1;
  land_ "each year counts as much as another, however few its pixels" [[6, 10]; [8, 1]] true 2;
  land_ "a third and two thirds against a half and a half" [[8, 1; 6, 2]; [8, 1; 6, 1]] false 2;
  land_ "1/3 + 1/6 + 1/2 against 1/3 + 1/2 + 1/2" [[8, 1; 5, 1; 6, 1]; [8, 1; 5, 1; 7, 1; 6, 3]; [8, 1; 6, 1]] false 3;
  land_ "2/3 + 1/3 against 1/3 + 2/3" [[8, 2; 6, 1]; [8, 1; 6, 2]] true 2;
  land_ "1/7 + 3/11 + 7/13 against 3/7 + 3/11 + 6/13" [[8, 1; 6, 3; 5, 3]; [8, 3; 6, 3; 5, 5]; [8, 7; 6, 6]] false 3;
  land_ "a year without data changes nothing" [[8, 5; 6, 5]; []; [8, 1; 6, 1]] true 2;
  land_ "sown in one year only" [[8, 1; 1, 9]; [1, 10]] false 2;
  let big = 1_000_000_000_000 in
  land_ "level with numbers beyond 63 bits" (List.init 8 (fun j -> [8, big - j; 6, big - j; 1, j])) true 8;
  land_ "one in 10^12 less" (List.init 8 (fun j -> [8, big - j; 6, big - j + (if j = 3 then 1 else 0); 1, j])) false 8

(* {1 Places}  Maps of one degree a pixel around 0, 0, whose first row has its centres on the equator. *)

let great = Sphere.great ()
let whole m = { m; e = 0 }
let halves m = { m; e = -1 }
let frame = { left = halves (-1); top = halves 1; wide = whole 1; high =
  whole 1 }     (* centres at 0, 1, 2, ... east and south *)
let text l = String.init (List.length l) (fun k -> Char.chr (List.nth l k))
let cover ?(frame = frame) ?(across = 4) ?(down = 1) ?(bytes = [8; 6; 8; 6]) year = { year; frame; raster = { across; down;
  bytes = text bytes } }
let years_from ?frame ?across ?down ?bytes first n = List.init n (fun j -> cover ?frame ?across ?down ?bytes (first + j))
let size : Outline_spec.positive = 111195051976652323058Z                               (* pixels of two degrees *)
let grid : Outline_spec.grid = { west = 0Z; north = great; half_width = size; half_height = size }
let figures ?(grid = grid) ?(images : Cells_spec.part = { row = 0; col = 0; down = 1; across = 2 }) covers =
  let i = { covers; grid; images } in Cropland_kernel.(run i (room i))
let known ?grid ?images covers = match figures ?grid ?images covers with Pixels f -> Iarray.to_list f.known | Refused _ -> []
let answer ?grid ?images covers =
  match figures ?grid ?images covers with
  | Pixels f -> Iarray.to_list f.cropland, Iarray.to_list f.seen
  | Refused c -> [match c with Years -> -1 | Numbers -> -2 | Frames -> -3 | Bytes -> -4 | Poles -> -5
    | Place -> -6 | Longitudes -> -7], []
let maps ?frame ?across ?down bytes = years_from ?frame ?across ?down ~bytes 2017 8
let is name got want = check name (got = want)
let () =
  let at r c = spot frame r c in
  check "the first centre is at 0, 0" (Bigint.((at 0 0).x = 0Z && (at 0 0).y = 0Z));
  check "the third is two degrees east" (Bigint.((at 0 2).x = 2Z * great && (at 0 2).y = 0Z));
  check "the next row is a degree south" (Bigint.((at 1 0).y = 0Z - great));
  is "a centre on a side belongs to the east" (answer (maps [6; 6; 8; 6])) ([0; 1], [8; 8]);
  is "and not to the west" (answer (maps [8; 6; 6; 6])) ([1; 0], [8; 8]);
  is "the side of the images 10^-15 m further east" (answer ~grid:{ grid with west = 1Z } (maps [6; 6; 8; 6])) ([1; 0], [8; 8]);
  is "a centre on a side belongs to the south" (answer ~images:{ row = 0; col = 0; down = 2; across =
    1 } (maps ~across:1 ~down:2 [6; 8])) ([0; 1], [8; 8]);
  is "the side of the images 10^-15 m further south" (answer ~grid:{ grid with north = Bigint.(great - 1Z) } ~images:{ row = 0;
    col = 0; down = 2; across = 1 } (maps ~across:1 ~down:2 [8; 8])) ([1; 0], [8; 0]);
  is "the side of the images 10^-15 m further north" (answer ~grid:{ grid with north = Bigint.(great + 1Z) } ~images:{ row = 0;
    col = 0; down = 2; across = 1 } (maps ~across:1 ~down:2 [8; 8])) ([1; 1], [8; 8]);
  is "images from the second column on" (answer ~images:{ row = 0; col = 1; down = 1; across = 2 } (maps [6; 6; 8; 6])) ([1;
    0], [8; 0]);
  is "images west of the corner" (answer ~images:{ row = 0; col = -1; down = 1; across = 2 } (maps [8; 6; 6; 6])) ([0; 1], [0;
    8]);
  is "images that the maps do not reach" (answer ~images:{ row = 5; col = 5; down = 1; across = 1 } (maps [8; 8; 8;
    8])) ([0], [0]);
  is "plantation is with the trees" (answer (maps [8; 13; 8; 13])) ([1; 1], [8; 8]);
  is "trees and plantation together are more" (answer ~images:{ row = 0; col = 0; down = 1; across = 1 }
    ~grid:{ grid with half_width = (222390103953304646116Z : Outline_spec.positive) } (maps [8; 13; 6; 0])) ([0], [8]);
  is "0, 14 and 255 are no data" (answer (maps [0; 14; 255; 8])) ([0; 1], [0; 8]);
  let mixed = List.mapi (fun j (t : cover) -> if j < 3 then cover ~bytes:[0; 0; 6; 6] t.year else t) (maps [8; 8; 8; 0]) in
  is "years without data are not counted" (answer mixed) ([1; 1], [5; 8]);
  let mixed = List.mapi (fun j (t : cover) -> if j < 5 then cover ~bytes:[0; 0; 6; 6] t.year else t) (maps [8; 8; 8; 0]) in
  is "sown in three years of eight" (answer mixed) ([1; 0], [3; 8])

let () =
  is "map pixels with data" (known (maps [8; 0; 14; 13])) [8; 8];
  is "map pixels with data, two in one image pixel and none in the other" (known (maps [8; 6; 0; 0])) [16; 0];
  is "map pixels with data in some years" (known (List.map (fun (t : cover) -> if t.year < 2020 then cover ~bytes:[0; 0; 6;
    6] t.year else t) (maps [8; 8; 8; 0]))) [10; 11];
  is "none beyond the maps" (known ~images:{ row = 5; col = 5; down = 1; across = 1 } (maps [8; 8; 8; 8])) [0]

(* {1 The cosine}  Two rows with their centres at 60 and 30 degrees north, 2 degrees east. There a degree of longitude is 0.5 and
   0.866 of one at the equator, so the centres are 1 and 1.73 of these from Greenwich. The image pixels are 1.5 wide. *)

let steep = { left = halves 3; top = whole 75; wide = whole 1; high = whole 30 }
let near a b = Bigint.(a - b < 1000Z && b - a < 1000Z)
let () =
  let a = spot steep 0 0 in let b = spot steep 1 0 in
  check "60 degrees north" (near a.x great && a.y = Bigint.(60Z * great));
  check "30 degrees north" (Bigint.(b.y = 30Z * great && 17320508Z * great < b.x * 10000000Z && b.x * 10000000Z < 17320509Z * great));
  let grid : Outline_spec.grid = { west = 0Z; north = Bigint.(75Z * great); half_width = (83396288982489242293Z :
    Outline_spec.positive); half_height = (1667925779649784845870Z : Outline_spec.positive) } in
  is "each row has its own cosine" (answer ~grid ~images:{ row = 0; col = 0; down = 2; across = 2 }
    (maps ~frame:steep ~across:1 ~down:2 [8; 8])) ([1; 0; 0; 1], [8; 0; 0; 8])

(* {1 Large maps}  All bytes are trees but for one, of a crop in the rains, at the end. *)

let () =
  let fine = { m = 1; e = -14 } in let frame = { left = whole 0; top = whole 0; wide = fine; high = fine } in
  let large across down =
    let bytes = String.init (across * down) (fun k -> Char.chr (if k = across * down - 1 then 8 else 6)) in
    List.init 8 (fun j -> { year = 2017 + j; frame; raster = { across; down; bytes } }) in
  let last_at across down =
    let s = spot frame (down - 1) (across - 1) in
    { grid with west = s.x; north = s.y }, ({ row = 0; col = 0; down = 1; across = 2 } : Cells_spec.part) in
  List.iter (fun (across, down) -> let grid, images = last_at across down in
      is (Printf.sprintf "%d columns and %d rows" across down) (answer ~grid ~images (large across down)) ([1; 0], [8; 0]))
    [1, 1; 10_001, 1; 20_001, 1; 1_000_000, 1; 1, 10_001; 1, 20_001; 2_001, 1_001]

(* {1 Refusals} *)

let () =
  let no name covers want = is name (answer covers) ([want], []) in
  let good = maps [8; 6; 8; 6] in
  no "no maps" [] (-1); no "seven years" (years_from 2017 7) (-1); no "nine years" (years_from 2017 9) (-1);
    no "from 2018 on" (years_from 2018 8) (-1);
  no "backwards" (List.rev good) (-1); no "a year twice" (cover 2017 :: years_from 2017 7) (-1);
  no "a pixel without a width" (years_from ~frame:{ frame with wide = whole 0 } 2017 8) (-2);
  no "rows from south to north" (years_from ~frame:{ frame with high = whole (-1) } 2017 8) (-2);
  no "a number that is too fine" (years_from ~frame:{ frame with left = { m = 1; e = -100 } } 2017 8) (-2);
  is "the finest that is taken" (answer (years_from ~frame:{ frame with left = { m = 0; e = -99 } } 2017 8)) ([1; 1], [8; 8]);
  no "one map further east" (List.map (fun (t : cover) -> if t.year = 2020 then { t with frame = { frame with left =
    whole 0 } } else t) good) (-3);
  no "one map of another height of pixels" (List.map (fun (t : cover) -> if t.year = 2024 then { t with frame =
    { frame with high = whole 2 } } else t) good) (-3);
  no "one map with two rows" (List.map (fun (t : cover) -> if t.year = 2024 then cover ~down:2 ~across:2 2024 else t) good) (-3);
  no "a byte too few" (years_from ~bytes:[8; 8; 8] 2017 8) (-4); no "a byte too many" (years_from ~bytes:[8; 8; 8; 8;
    8] 2017 8) (-4);
  no "no rows" (years_from ~down:0 ~bytes:[] 2017 8) (-4);
  no "north of the pole" (years_from ~frame:{ frame with top = whole 91 } 2017 8) (-5);
  let at frame = answer (maps ~frame ~across:1 ~down:1 [8]) in let given = ([0; 0], [0; 0]) in
  List.iter (fun d -> no (Printf.sprintf "%d degrees north" d) (maps ~frame:{ frame with top = whole d } ~across:1 ~down:1 [8]) (-5))
    [91; 180; 271; 300; 360; 440; -90; -91; -271; -300];
  is "up to the pole in the north" (at { frame with top = whole 90 }) given;
  is "up to the pole in the south" (at { frame with top = whole (-89) }) given;
  List.iter (fun d -> no (Printf.sprintf "%d degrees east" d) (maps ~frame:{ frame with left = whole d } ~across:1 ~down:1 [8]) (-7))
    [180; 181; 360; 1000; -181; -360];
  is "from 180 degrees west" (at { frame with left = whole (-180) }) given;
  is "up to 180 degrees east" (at { frame with left = whole 179 }) given;
  is "one value in two forms is two grids" (answer (List.map (fun (t : cover) -> if t.year = 2020 then { t with frame =
    { frame with wide = halves 2 } } else t) good)) ([-3], []);
  is "images without rows" (answer ~images:{ row = 0; col = 0; down = 0; across = 2 } good) ([-6], []);
  is "images too far away" (answer ~images:{ row = 1_000_001; col = 0; down = 1; across = 2 } good) ([-6], []);
  Printf.printf "%d of %d known answers\n" (!seen - !wrong) !seen; exit (if !wrong > 0 then 1 else 0)
