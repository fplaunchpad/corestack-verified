(* A question from the numbers of its line, and the numbers of its answer. Definition. README.md has the same as tables. *)
open Bigint
open Shape_spec
open Rule_spec

(* Bodies and drainage lines. *)
type drainage = { d_unit : t; lines : runs list; d_bodies : outline list }
(* Bodies, rivers and canals. *)
type types = { t_unit : t; t_limit : t; partial : partial; pick : pick; unnamed : unnamed; rivers : features; canals : features; t_bodies : outline list }
(* Bodies on two maps. Bodies that are pixels are on [small]. *)
type largest = { l_unit : t; fineness : fineness; small : grid; orders : map; catchments : map; l_bodies : body list }
type years = { score_by : score; layer : layer; y_bodies : shares list }
type corners = { c_unit : t; parts : parts; c_bodies : outline list }
type water_near = { w_unit : t; w_point : corner; w_limit : t; need : t; w_grid : grid; maps : codes list }
type watersheds = { s_unit : t; s_point : corner; s_limit : t; watersheds : outline list }
type question = Drainage of drainage | Type of types | Largest of largest | Years of years | Corner of corners | Water of water_near | Watersheds of watersheds

(* {1 Reading}  Each function gives what it read and the numbers after it, and nothing when the numbers do not fit. A count is at
   least 0 and stands before what it counts. *)

type 'a read = Read of 'a * t list | Unfit

let[@def] rec points (n : t) (l : t list) : run read =
  if n <= 0Z then Read ([], l)
  else match l with x :: y :: rest -> (match points (n - 1Z) rest with Read (r, l) -> Read ({ x; y } :: r, l) | Unfit -> Unfit) | _ -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] a_run (l : t list) : run read = match l with n :: rest when 0Z <= n -> points n rest | _ -> Unfit
let[@def] rec some_runs (n : t) (l : t list) : runs read =
  if n <= 0Z then Read ([], l) else match a_run l with Read (r, l) -> (match some_runs (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] a_runs (l : t list) : runs read = match l with n :: rest when 0Z <= n -> some_runs n rest | _ -> Unfit
let[@def] rec some_outlines (n : t) (l : t list) : outline read =
  if n <= 0Z then Read ([], l) else match a_runs l with Read (r, l) -> (match some_outlines (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
(* An outline, or a list of lines. *)
let[@def] an_outline (l : t list) : outline read = match l with n :: rest when 0Z <= n -> some_outlines n rest | _ -> Unfit
let[@def] rec some_bodies (n : t) (l : t list) : outline list read =
  if n <= 0Z then Read ([], l) else match an_outline l with Read (r, l) -> (match some_bodies (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] outlines (l : t list) : outline list read = match l with n :: rest when 0Z <= n -> some_bodies n rest | _ -> Unfit

(* 0 for a line, 1 for an outline, then the three fields, then the shape. *)
let[@def] a_feature (l : t list) : feature read =
  match l with
  | how :: f1 :: f2 :: f3 :: rest ->
    if how = 0Z then (match a_runs rest with Read (s, l) -> Read ({ f1; f2; f3; shape = Line s }, l) | Unfit -> Unfit)
    else if how = 1Z then (match an_outline rest with Read (s, l) -> Read ({ f1; f2; f3; shape = Outline s }, l) | Unfit -> Unfit) else Unfit
  | _ -> Unfit
let[@def] rec some_features (n : t) (l : t list) : feature list read =
  if n <= 0Z then Read ([], l) else match a_feature l with Read (r, l) -> (match some_features (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
(* The count -1 stands for a list that is absent. *)
let[@def] features (l : t list) : features read =
  match l with
  | n :: rest -> if n = -1Z then Read (Absent, rest) else if 0Z <= n then (match some_features n rest with Read (s, l) -> Read (Present s, l) | Unfit -> Unfit) else Unfit
  | [] -> Unfit

let[@def] rec numbers (n : t) (l : t list) : t list read =
  if n <= 0Z then Read ([], l) else match l with v :: rest -> (match numbers (n - 1Z) rest with Read (r, l) -> Read (v :: r, l) | Unfit -> Unfit) | [] -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] counted (l : t list) : t list read = match l with n :: rest when 0Z <= n -> numbers n rest | _ -> Unfit

(* 0 when no number of the map is marked as no data, or 1 and the number that is. *)
let[@def] a_mark (l : t list) : t option read =
  match l with
  | has :: rest -> if has = 0Z then Read (None, rest) else if has = 1Z then (match rest with v :: rest -> Read (Some v, rest) | [] -> Unfit) else Unfit
  | [] -> Unfit
(* Rows, columns, corner and size of a pixel, the mark, and the numbers row after row. *)
let[@def] a_map (l : t list) : map read =
  match l with
  | rows :: cols :: x0 :: y0 :: dx :: dy :: rest when 0Z <= rows && 0Z <= cols ->
    (match a_mark rest with
     | Read (marked, l) -> (match numbers (rows * cols) l with Read (values, l) -> Read ({ grid = { x0; y0; dx; dy }; rows; cols; marked; values }, l) | Unfit -> Unfit)
     | Unfit -> Unfit)
  | _ -> Unfit

let[@def] rec pixels (n : t) (l : t list) : pixel list read =
  if n <= 0Z then Read ([], l)
  else match l with row :: col :: rest -> (match pixels (n - 1Z) rest with Read (r, l) -> Read ({ row; col } :: r, l) | Unfit -> Unfit) | _ -> Unfit
[@@decreases if n < 0Z then 0Z else n]
(* 0, a count and the pixels, or 1 and an outline. *)
let[@def] a_body (l : t list) : body read =
  match l with
  | how :: rest ->
    if how = 0Z then (match rest with n :: rest when 0Z <= n -> (match pixels n rest with Read (p, l) -> Read (Pixels p, l) | Unfit -> Unfit) | _ -> Unfit)
    else if how = 1Z then (match an_outline rest with Read (o, l) -> Read (Drawn o, l) | Unfit -> Unfit) else Unfit
  | [] -> Unfit
let[@def] rec some_pixel_bodies (n : t) (l : t list) : body list read =
  if n <= 0Z then Read ([], l) else match a_body l with Read (r, l) -> (match some_pixel_bodies (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] pixel_bodies (l : t list) : body list read = match l with n :: rest when 0Z <= n -> some_pixel_bodies n rest | _ -> Unfit

(* Three lists, each with its length. *)
let[@def] a_share (l : t list) : shares read =
  match counted l with
  | Read (k, l) -> (match counted l with Read (kr, l) -> (match counted l with Read (krz, l) -> Read ({ k; kr; krz }, l) | Unfit -> Unfit) | Unfit -> Unfit)
  | Unfit -> Unfit
let[@def] rec some_shares (n : t) (l : t list) : shares list read =
  if n <= 0Z then Read ([], l) else match a_share l with Read (r, l) -> (match some_shares (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] all_shares_of (l : t list) : shares list read = match l with n :: rest when 0Z <= n -> some_shares n rest | _ -> Unfit

let[@def] a_code_map (l : t list) : codes read =
  match l with
  | c_rows :: c_cols :: rest when 0Z <= c_rows && 0Z <= c_cols -> (match numbers (c_rows * c_cols) rest with Read (codes, l) -> Read ({ c_rows; c_cols; codes }, l) | Unfit -> Unfit)
  | _ -> Unfit
let[@def] rec some_code_maps (n : t) (l : t list) : codes list read =
  if n <= 0Z then Read ([], l) else match a_code_map l with Read (r, l) -> (match some_code_maps (n - 1Z) l with Read (s, l) -> Read (r :: s, l) | Unfit -> Unfit) | Unfit -> Unfit
[@@decreases if n < 0Z then 0Z else n]
let[@def] code_maps (l : t list) : codes list read = match l with n :: rest when 0Z <= n -> some_code_maps n rest | _ -> Unfit

(* Nothing stands after a question. The first number is the kind, and of two choices 0 is the first. *)
let[@def] choice (v : t) = v = 0Z || v = 1Z
let[@def] read (l : t list) : question option =
  match l with
  | [] -> None
  | what :: rest ->
    if what = 1Z then
      (match rest with
       | u :: rest -> (match an_outline rest with Read (lines, l) -> (match outlines l with Read (bodies, []) -> Some (Drainage { d_unit = u; lines; d_bodies = bodies }) | _ -> None) | Unfit -> None)
       | _ -> None)
    else if what = 2Z then
      (match rest with
       | u :: limit :: partial :: pick :: unnamed :: rest when choice partial && choice pick && choice unnamed ->
         (match features rest with
          | Read (rivers, l) ->
            (match features l with
             | Read (canals, l) ->
               (match outlines l with
                | Read (bodies, []) ->
                  Some (Type { t_unit = u; t_limit = limit; partial = (if partial = 0Z then Plain else Unknown_when_absent); pick = (if pick = 0Z then Nearest else First);
                               unnamed = (if unnamed = 0Z then Accept else Skip); rivers; canals; t_bodies = bodies })
                | _ -> None)
             | Unfit -> None)
          | Unfit -> None)
       | _ -> None)
    else if what = 3Z then
      (match rest with
       | u :: fineness :: x0 :: y0 :: dx :: dy :: rest when choice fineness ->
         (match a_map rest with
          | Read (orders, l) ->
            (match a_map l with
             | Read (catchments, l) ->
               (match pixel_bodies l with
                | Read (bodies, []) -> Some (Largest { l_unit = u; fineness = (if fineness = 0Z then Fine else Coarse); small = { x0; y0; dx; dy }; orders; catchments; l_bodies = bodies })
                | _ -> None)
             | Unfit -> None)
          | Unfit -> None)
       | _ -> None)
    else if what = 4Z then
      (match rest with
       | score :: layer :: rest when choice score && choice layer ->
         (match all_shares_of rest with Read (bodies, []) -> Some (Years { score_by = (if score = 0Z then Lead else Sum); layer = (if layer = 0Z then Top else Votes); y_bodies = bodies }) | _ -> None)
       | _ -> None)
    else if what = 5Z then
      (match rest with
       | u :: parts :: rest when choice parts -> (match outlines rest with Read (bodies, []) -> Some (Corner { c_unit = u; parts = (if parts = 0Z then All else First_part); c_bodies = bodies }) | _ -> None)
       | _ -> None)
    else if what = 6Z then
      (match rest with
       | u :: x :: y :: limit :: need :: x0 :: y0 :: dx :: dy :: rest ->
         (match code_maps rest with Read (maps, []) -> Some (Water { w_unit = u; w_point = { x; y }; w_limit = limit; need; w_grid = { x0; y0; dx; dy }; maps }) | _ -> None)
       | _ -> None)
    else if what = 7Z then
      (match rest with
       | u :: x :: y :: limit :: rest -> (match outlines rest with Read (watersheds, []) -> Some (Watersheds { s_unit = u; s_point = { x; y }; s_limit = limit; watersheds }) | _ -> None)
       | _ -> None)
    else None

(* {1 What is refused of a whole question}  0 when nothing is. *)

let[@def] limit_good (limit : t) = 0Z <= limit && limit <= 10_000Z
let[@def] fault (q : question) : t =
  match q with
  | Drainage d -> if d.d_unit < 1Z then 3Z else 0Z
  | Corner c -> if c.c_unit < 1Z then 3Z else 0Z
  | Type q -> if q.t_unit < 1Z then 3Z else if not (limit_good q.t_limit) then 4Z else 0Z
  | Largest q -> if q.l_unit < 1Z then 3Z else if not (grid_good q.small && grid_good q.orders.grid && grid_good q.catchments.grid) then 6Z else 0Z
  | Years q -> if not (same_lengths q.y_bodies) then 10Z else if not (all_shares q.y_bodies) then 11Z else 0Z
  | Water q ->
    if q.w_unit < 1Z then 3Z else if not (limit_good q.w_limit) then 4Z else if not (in_range q.w_unit q.w_point) then 5Z else if not (grid_good q.w_grid) then 6Z
    else if (match q.maps with [] -> true | _ -> false) then 7Z else if not (all_sized (size_of q.maps) q.maps) then 8Z else if q.need < 1Z || how_many q.maps < q.need then 9Z else 0Z
  | Watersheds q -> if q.s_unit < 1Z then 3Z else if not (limit_good q.s_limit) then 4Z else if not (in_range q.s_unit q.s_point) then 5Z else 0Z

(* {1 The numbers of an answer}  Those of each body first say why it is refused, or 0. *)

let[@def] drainage_entry (u : t) (lines : runs list) (body : outline) (onto : t list) : t list =
  let w = body_fault u body in let w = if w <> 0Z then w else lines_fault u lines in
  if w <> 0Z then w :: -1Z :: onto else 0Z :: flag (on_lines body lines) :: onto
let[@def] rec drainage_entries (u : t) (lines : runs list) (bodies : outline list) : t list =
  match bodies with [] -> [] | b :: rest -> drainage_entry u lines b (drainage_entries u lines rest)

let[@def] match_numbers (u : t) (kind : kind) (onto : t list) : t list =
  match kind with
  | River m -> 1Z :: m.index :: m.feature.f1 :: m.feature.f2 :: m.feature.f3 :: -1Z :: -1Z :: -1Z :: millimetres u m.far :: onto
  | Canal m -> 2Z :: m.index :: -1Z :: -1Z :: -1Z :: m.feature.f1 :: m.feature.f2 :: m.feature.f3 :: millimetres u m.far :: onto
  | Unknown -> 0Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: onto
  | Individual -> 3Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: onto
let[@def] type_of (k : scales) (u : t) (limit : t) (partial : partial) (pick : pick) (unnamed : unnamed) (rivers : features) (canals : features) (body : outline) : kind =
  kind_of partial rivers canals (match_from k u limit pick unnamed body 0Z (listed rivers) None) (match_from k u limit pick unnamed body 0Z (listed canals) None)
let[@def] type_fault (u : t) (rivers : features) (canals : features) (body : outline) : t =
  let w = centred_fault u body in if w <> 0Z then w else let w = features_fault u (listed rivers) in if w <> 0Z then w else features_fault u (listed canals)
let[@def] type_entry (u : t) (limit : t) (partial : partial) (pick : pick) (unnamed : unnamed) (rivers : features) (canals : features) (body : outline) (onto : t list) : t list =
  let w = type_fault u rivers canals body in
  if w <> 0Z then w :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: onto
  else
    let k = scales (billion ()) (centre u (of_outline body)).y in
    0Z :: match_numbers u (type_of k u limit partial pick unnamed rivers canals body) (flag k.sure :: onto)
let[@def] rec type_entries (u : t) (limit : t) (partial : partial) (pick : pick) (unnamed : unnamed) (rivers : features) (canals : features) (bodies : outline list) : t list =
  match bodies with [] -> [] | b :: rest -> type_entry u limit partial pick unnamed rivers canals b (type_entries u limit partial pick unnamed rivers canals rest)

let[@def] largest_of (f : fineness) (small : grid) (m : map) (b : body) : t option =
  match f, b with
  | Fine, Pixels l -> largest_fine small m l None
  | _ -> largest_coarse (doubled (drawn small b)) m 0Z 0Z m.values None
let[@def] largest_entry (u : t) (f : fineness) (small : grid) (orders : map) (catchments : map) (b : body) (onto : t list) : t list =
  let w = largest_fault u small f b in
  if w <> 0Z then w :: -1Z :: -1Z :: -1Z :: onto
  else let n = largest_of f small orders b in let c = largest_of f small catchments b in 0Z :: or_missing n :: or_missing c :: fits n c :: onto
let[@def] rec largest_entries (u : t) (f : fineness) (small : grid) (orders : map) (catchments : map) (bodies : body list) : t list =
  match bodies with [] -> [] | b :: rest -> largest_entry u f small orders catchments b (largest_entries u f small orders catchments rest)

let[@def] rec year_entries (l : year list) : t list = match l with [] -> [] | y :: rest -> y.year :: (if y.year = -1Z then -1Z else y.score) :: year_entries rest

let[@def] corner_entry (u : t) (parts : parts) (body : outline) (onto : t list) : t list =
  let w = centred_fault u body in
  let refused = w :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: -1Z :: onto in
  if w <> 0Z then refused
  else
    let c = centre u (of_outline body) in let k = scales (billion ()) c.y in
    match farthest k u parts c body with
    | Some f -> 0Z :: f.part :: f.place :: f.corner.x :: f.corner.y :: nearest_root f.away (billion () * u * (billion () * u)) :: flag k.sure :: onto
    | None -> refused
let[@def] rec corner_entries (u : t) (parts : parts) (bodies : outline list) : t list =
  match bodies with [] -> [] | b :: rest -> corner_entry u parts b (corner_entries u parts rest)

(* Positions are over twice the unit. *)
let[@def] water_numbers (u : t) (g : grid) (p : corner) (reach : bool) (sure : bool) (f : found) : t list =
  match f with
  | Here q -> [ 1Z; flag reach; flag sure; 0Z; q.row; q.col; 2Z * p.x; 2Z * p.y ]
  | Near w -> let m = middle g w.w_row w.w_col in [ 2Z; flag reach; flag sure; nearest_root w.w_away (2Z * u * (2Z * u)); w.w_row; w.w_col; m.x; m.y ]
  | None_near -> [ 0Z; flag reach; flag sure; -1Z; -1Z; -1Z; -1Z; -1Z ]

(* A watershed that is not near has no entry. [i] is its number. *)
let[@def] watershed_entry (k : scales) (u : t) (p : corner) (limit : t) (i : t) (o : outline) (onto : t list) : t list =
  let w = body_fault u o in
  if w <> 0Z then i :: w :: -1Z :: onto
  else match distance k o (Line [ [ p ] ]) with Some d when within limit u d -> i :: 0Z :: millimetres u d :: onto | _ -> onto
let[@def] rec watershed_entries (k : scales) (u : t) (p : corner) (limit : t) (i : t) (l : outline list) : t list =
  match l with [] -> [] | o :: rest -> watershed_entry k u p limit i o (watershed_entries k u p limit (i + 1Z) rest)

let[@def] answer (q : question) : t list =
  match q with
  | Drainage q -> drainage_entries q.d_unit q.lines q.d_bodies
  | Type q -> flag (not (is_absent q.rivers)) :: flag (not (is_absent q.canals)) :: type_entries q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals q.t_bodies
  | Largest q -> largest_entries q.l_unit q.fineness q.small q.orders q.catchments q.l_bodies
  | Years q -> let l = best_years q.score_by q.y_bodies in layer_year q.layer l :: year_entries l
  | Corner q -> corner_entries q.c_unit q.parts q.c_bodies
  | Water q ->
    let k = scales q.w_unit q.w_point.y in
    water_numbers q.w_unit q.w_grid q.w_point (reaches k q.w_grid q.w_unit q.w_point q.w_limit (size_of q.maps)) k.sure (nearest_water k q.w_grid q.w_unit q.w_point q.w_limit q.need q.maps)
  | Watersheds q -> let k = scales q.s_unit q.s_point.y in flag k.sure :: watershed_entries k q.s_unit q.s_point q.s_limit 0Z q.watersheds

(* The numbers of the line for a question: 1 when the line has a word that is no whole number, 2 when its numbers are no question, then
   the faults of the question, and 0 before an answer. *)
let[@def] reply (l : t list option) : t list =
  match l with None -> [ 1Z ] | Some l -> (match read l with None -> [ 2Z ] | Some q -> let w = fault q in if w <> 0Z then [ w ] else 0Z :: answer q)
