(* The code for section 6. The names are cleaned once and sorted by merging, each line gets the number of its river from a tree of the names, and a second tree has the lines of each
   river with their lengths: so no river goes through all lines. A length is worked out once for each line. The area that a polygon has in common with the outline is found with
   the quick remainders of native/shape_chains. *)
open Bigint
open Land_spec
open Body_spec
open Rivers_spec
open Share_code

let[@def transparent] key (x : line) : t list = In_texts.Words_spec.name_key x.name
let[@def transparent] has (k : t list) (l : t list list) : bool = In_texts.Sort.has k l
let[@def transparent] number_of (k : t list) (names : t list list) : t = In_texts.Rule_spec.place_in k 1Z names

let rec (keys_of @ total) (l : line list) : {r : t list list | r === line_keys l} = ghost_ (line_keys_def l); match l with [] -> [] | x :: r -> let k = key x in k :: keys_of r

(* {1 A row for each line}  The number of its river, the number of the line, and its length as a fraction. *)

let[@def] row (n : t) (i : t) (f : In_streams.Fraction_spec.fraction) : In_texts.Cell_spec.line =
  let d : t = f.In_streams.Fraction_spec.d in { In_texts.Cell_spec.nums = [ n; i; f.In_streams.Fraction_spec.n; d ]; one = In_texts.Cell_spec.Blank; two = In_texts.Cell_spec.Blank; odd = false }
let[@def] line_of (w : In_texts.Cell_spec.line) : t = In_texts.Cell_spec.field w.In_texts.Cell_spec.nums 1Z
let[@def] length_in (w : In_texts.Cell_spec.line) : In_streams.Fraction_spec.fraction =
  let d = In_texts.Cell_spec.field w.In_texts.Cell_spec.nums 3Z in if 0Z < d then { In_streams.Fraction_spec.n = In_texts.Cell_spec.field w.In_texts.Cell_spec.nums 2Z; d } else In_streams.Fraction_spec.whole 0Z
let (row_is @ total) (n : t) (i : t) (f : In_streams.Fraction_spec.fraction) : {u : unit | let w = row n i f in In_texts.Cell_spec.key w = n && line_of w = i && length_in w === f} =
  let w = row n i f in let d : t = f.In_streams.Fraction_spec.d in let a = f.In_streams.Fraction_spec.n in row_def n i f; In_texts.Cell_spec.key_def w; line_of_def w; length_in_def w;
  let s = [ d ] in let r = a :: s in let q = i :: r in let l = n :: q in
  In_texts.Cell_spec.field_def l 0Z; In_texts.Cell_spec.field_def l 1Z; In_texts.Cell_spec.field_def l 2Z; In_texts.Cell_spec.field_def l 3Z; In_texts.Cell_spec.field_def q 0Z; In_texts.Cell_spec.field_def q 1Z; In_texts.Cell_spec.field_def q 2Z;
  In_texts.Cell_spec.field_def r 0Z; In_texts.Cell_spec.field_def r 1Z; In_texts.Cell_spec.field_def s 0Z

(* The rows are those of the lines from number [i] on. The length of a line is what it adds to that of its river. *)
let[@def] rec are_rows (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (names : t list list) (i : t) (l : line list) (rows : In_texts.Cell_spec.line list) : bool @ ghost = ghost_ (
  match l, rows with
  | [], [] -> true
  | x :: r, w :: s ->
    In_texts.Cell_spec.key w = number_of (key x) names && line_of w = i
    && Vox_real.add (In_streams.Real_laws.value (length_in w)) (In_streams.Real_laws.value (river_length g e (key x) r)) === In_streams.Real_laws.value (river_length g e (key x) l) && are_rows g e names (i + 1Z) r s
  | _ -> false)
let rec (rows_of @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (names : {l : t list list | In_texts.Sort.rising l} @ ghost)
    (tree : {s : In_texts.Rank_laws.search | In_texts.Rank_laws.is_built s && In_texts.Rank_laws.flat s [] === names}) (i : t) (l : line list) (keys : {k : t list list | k === line_keys l}) :
    {r : In_texts.Cell_spec.line list | are_rows g e names i l r} =
  ghost_ (line_keys_def l);
  match l with
  | [] -> ghost_ (are_rows_def g e names i l []); []
  | x :: r ->
    (match keys with
     | [] -> []
     | k :: ks ->
       let f = closed (along_all g e (way_paths x.ways) (empty ()) (ghost_ (river_length g e k r))) in let n = In_texts.Rank_laws.find k 1Z tree in let w = row n i f in
       let more = rows_of g e (ghost_ names) tree (i + 1Z) r ks in
       ghost_ (In_texts.Rank_laws.find_told k 1Z tree; row_is n i f; river_length_def g e k l; In_texts.Sort.order_back k k; are_rows_def g e names i l (w :: more)); w :: more)

(* {1 The rows of one river} *)

let[@def] rec all_of (l : In_texts.Cell_spec.line list) : Vox_real.t @ ghost = ghost_ (match l with [] -> Vox_real.of_bigint 0Z | w :: r -> Vox_real.add (In_streams.Real_laws.value (length_in w)) (all_of r))
let rec (gather @ total) (l : In_texts.Cell_spec.line list) (a : sum) : {b : sum | worth b === Vox_real.add (worth a) (all_of l)} = ghost_ (all_of_def l); match l with [] -> a | w :: r -> gather r (put_on a (length_in w))
let[@def] first_line (l : In_texts.Cell_spec.line list) : t = match l with [] -> 0Z | w :: _ -> line_of w
(* Two names with one number are the same name. *)
let rec (one_number @ total) (a : t list) (b : t list) (i : {i : t | 1Z <= i}) (l : {l : t list list | has a l}) : {u : unit | (In_texts.Rule_spec.place_in a i l = In_texts.Rule_spec.place_in b i l) === (a === b)} =
  In_texts.Rule_spec.place_in_def a i l; In_texts.Rule_spec.place_in_def b i l; In_texts.Sort.has_def a l;
  match l with
  | [] -> ()
  | x :: r -> In_texts.Sort.one_of a x; In_texts.Sort.one_of b x; In_texts.Sort.one_of a b; In_texts.Rank_laws.no_place a (i + 1Z) r; In_texts.Rank_laws.no_place b (i + 1Z) r; if has a r then one_number a b (i + 1Z) r else ()
let rec (river_rows @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (names : t list list) (k : {k : t list | has k names}) (i : t) (l : line list) (rows : {r : In_texts.Cell_spec.line list | are_rows g e names i l r}) :
    {u : unit | let t = In_texts.Tree.those (number_of k names) rows in first_line t = In_texts.Rule_spec.place_in k i (line_keys l) && all_of t === In_streams.Real_laws.value (river_length g e k l)} =
  let n = number_of k names in let t = In_texts.Tree.those n rows in are_rows_def g e names i l rows; In_texts.Tree.those_def n rows; line_keys_def l; In_texts.Rule_spec.place_in_def k i (line_keys l); first_line_def t; all_of_def t;
  river_length_def g e k l; ghost_ (In_streams.Real_laws.whole_is 0Z);
  match l, rows with
  | x :: r, w :: s -> river_rows g e names k (i + 1Z) r s; one_number k (key x) 1Z names; In_texts.Sort.order_back k (key x)
  | _ -> ()

let[@def] rec all_in (part : t list list) (all : t list list) : bool = match part with [] -> true | k :: r -> has k all && all_in r all
let rec (more_in @ total) (part : t list list) (k : t list) (all : {a : t list list | all_in part a}) : {u : unit | all_in part (k :: all)} =
  all_in_def part all; all_in_def part (k :: all); match part with [] -> () | x :: r -> In_texts.Sort.has_def x (k :: all); more_in r k all
let rec (in_itself @ total) (l : t list list) : {u : unit | all_in l l} = all_in_def l l; match l with [] -> () | k :: r -> in_itself r; more_in r k r; In_texts.Sort.has_def k l; In_texts.Sort.one_of k k

let rec (quick_rivers @ total) (g : In_streams.Stream_spec.ground @ ghost) (e : In_streams.Region_spec.edge list list @ ghost) (l : line list @ ghost) (names : {n : t list list | In_texts.Sort.rising n} @ ghost)
    (tree : {s : In_texts.Rank_laws.search | In_texts.Rank_laws.is_built s && In_texts.Rank_laws.flat s [] === names}) (rows : {r : In_texts.Cell_spec.line list | are_rows g e names 1Z l r} @ ghost)
    (index : {i : In_texts.Tree.index | i === In_texts.Tree.index rows}) (part : {p : t list list | all_in p names}) (rest : t option list) : {r : t option list | r === rivers_out g e (line_keys l) l part rest} =
  ghost_ (rivers_out_def g e (line_keys l) l part rest; all_in_def part names);
  match part with
  | [] -> rest
  | k :: s ->
    let n = In_texts.Rank_laws.find k 1Z tree in let mine = In_texts.Tree.lines_at index n in let first = first_line mine in let f = closed (gather mine (empty ())) in
    ghost_ (In_texts.Rank_laws.find_told k 1Z tree; In_texts.Tree.index_told rows n; river_rows g e names k 1Z l rows; let h = river_length g e k l in in_mm_def f; in_mm_def h; over_same f h 1_000Z;
      nearest_same (In_streams.Fraction_spec.over f 1_000Z) (In_streams.Fraction_spec.over h 1_000Z));
    let v = in_mm f in let more = quick_rivers (ghost_ g) (ghost_ e) (ghost_ l) (ghost_ names) tree (ghost_ rows) index s rest in Some first :: Some v :: more

(* {1 The polygons} *)

let (quick_shared @ total) (s : Area_spec.surface) (u : t) (a : outline) (b : outline) : {r : Area_spec.fraction | r === Area_spec.shared s u a b} =
  ghost_ (Area_spec.shared_def s u a b);
  let other = Area_spec.near (Area_spec.shape_box a Area_spec.Nothing) b in let shape = Area_spec.near (Area_spec.shape_box other Area_spec.Nothing) a in
  match Area_spec.shape_box shape Area_spec.Nothing with
  | Area_spec.Nothing -> Area_spec.zero ()
  | Area_spec.Box (_, _, south, north) ->
    (match Area_spec.shape_box other Area_spec.Nothing with
     | Area_spec.Nothing -> Area_spec.zero ()
     | Area_spec.Box (_, _, south2, north2) -> Quick_area.quick_measured s u false (Area_spec.edges 0Z 1Z shape (Area_spec.edges (-1Z) (-1Z) other [])) (Area_spec.most south south2) (Area_spec.least north north2))
let rec (quick_lakes @ total) (o : outline) (l : lake list) (rest : t option list) : {r : t option list | r === lakes_out o l rest} =
  ghost_ (lakes_out_def o l rest); match l with [] -> rest | x :: r -> let v = Areas_spec.nearest (quick_shared Area_spec.Steps (Areas_spec.units ()) x.shore o) in Some v :: quick_lakes o r rest

(* {1 The answer} *)

let (quick_basin @ total) (q : basin) : {r : t option list | r === basin_answer q} =
  ghost_ (basin_answer_def q);
  match scales_of q.rim with
  | None -> []
  | Some k ->
    let g = scale_of k in let e = In_streams.Region_spec.edges_of (land_region q.rim) in let keys = keys_of q.lines in
    let names = In_texts.Sort.quick keys in ghost_ (In_texts.Sort.sorted_rises keys; in_itself names); let tree = In_texts.Rank_laws.tree_of names in
    let rows = rows_of g e (ghost_ names) tree 1Z q.lines keys in
    let lakes = quick_lakes q.rim q.lakes [ Some k.east; Some k.north; Some k.kx; Some k.ky ] in
    let more = quick_rivers (ghost_ g) (ghost_ e) (ghost_ q.lines) (ghost_ names) tree (ghost_ rows) (In_texts.Tree.index rows) names lakes in
    Some (In_texts.Rule_spec.tally names) :: more
