(* Sections 5 and 8 of the rule: the definition says what plain_rules.ml says. *)
open Bigint
open Shape_spec
open Rule_spec
open Plain_shapes
open Plain_bodies
open Plain_rules
open Shape_laws
open Body_laws

(* {1 Pixels} *)

let (middle_is @ total) (g : grid) (r : t) (c : t) : {u : unit | middle g r c === twice_middle g r c} =
  middle_def g r c; twice_middle_def g r c;
  let _ : {u : unit | (2Z * c + 1Z) * g.dx = c * g.dx + (c + 1Z) * g.dx} = () in let _ : {u : unit | (2Z * r + 1Z) * g.dy = r * g.dy + (r + 1Z) * g.dy} = () in ()
(* A number is in one step of a stair, and only in one. *)
let (step_is @ total) (a : t) (d : {d : t | 0Z < d}) (i : t) : {u : unit | Stdlib.( = ) (i = a / d) (i * d <= a && a < (i + 1Z) * d) && a / d * d <= a && a < (a / d + 1Z) * d} =
  let q = a / d in divided a d;
  let _ : {u : unit | q * d = d * q} = () in
  if i < q then begin times_up (i + 1Z) q d end else if q < i then times_up (q + 1Z) i d else ()
let rec (nth_is @ total) (l : t list) (i : {i : t | 0Z <= i}) : {u : unit | nth l i === item l i} = nth_def l i; item_def l i; match l with [] -> () | _ :: rest -> if i <= 0Z then () else nth_is rest (i - 1Z)
let (index_up @ total) (r : {r : t | 0Z <= r}) (cols : {n : t | 0Z <= n}) (c : {c : t | 0Z <= c}) : {u : unit | 0Z <= r * cols + c} = ()

(* The place of a point, as the definition divides, is the pixel that has it. *)
let (place_is @ total) (m : {m : map | grid_good m.grid}) (p : corner) (r : t) (c : t) :
    {u : unit | match place_of m p with
      | Some i -> let c' = (p.x - 2Z * m.grid.x0) / (2Z * m.grid.dx) in let r' = (2Z * m.grid.y0 - p.y) / (2Z * m.grid.dy) in
        pixel_has m r' c' p && i = r' * m.cols + c' && (not (pixel_has m r c p) || (r = r' && c = c'))
      | None -> not (pixel_has m r c p)} =
  let x = p.x - 2Z * m.grid.x0 in let y = 2Z * m.grid.y0 - p.y in let dx = 2Z * m.grid.dx in let dy = 2Z * m.grid.dy in
  let c' = x / dx in let r' = y / dy in
  grid_good_def m.grid; place_of_def m p; pixel_has_def m r c p; pixel_has_def m r' c' p; step_is x dx c; step_is y dy r;
  let _ : {u : unit | c * dx = 2Z * (c * m.grid.dx) && (c + 1Z) * dx = 2Z * ((c + 1Z) * m.grid.dx)} = () in
  let _ : {u : unit | r * dy = 2Z * (r * m.grid.dy) && (r + 1Z) * dy = 2Z * ((r + 1Z) * m.grid.dy)} = () in
  let _ : {u : unit | c' * dx = 2Z * (c' * m.grid.dx) && (c' + 1Z) * dx = 2Z * ((c' + 1Z) * m.grid.dx)} = () in
  let _ : {u : unit | r' * dy = 2Z * (r' * m.grid.dy) && (r' + 1Z) * dy = 2Z * ((r' + 1Z) * m.grid.dy)} = () in ()

(* {1 Section 5: the largest number} *)

(* [best] is among the numbers seen, at [at] unless it is the earlier [old], and no smaller than [old] and than [other]. *)
let (larger_is @ total) (m : map) (v : t) (best : t option) :
    {u : unit | larger m v best === (if v = -1Z || (match m.marked with Some w -> w = v | None -> false) then best else match best with Some b when v <= b -> best | _ -> Some v)} =
  larger_def m v best; is_missing_def m v
let[@def] at_least_as (a : t option) (b : t option) = match a, b with _, None -> true | None, Some _ -> false | Some v, Some w -> w <= v

let rec (fine_is @ total) (small : grid) (m : {m : map | grid_good m.grid}) (l : pixel list) (best : t option) (o : seen) :
    {s : seen | let v = largest_fine small m l best in at_least_as v best && at_least_as v (fine_value small m l o) && (v === best || (match v with Some _ -> fine_value small m l s === v | None -> false))} =
  let v = ghost_ (largest_fine small m l best) in
  ghost_ (largest_fine_def small m l best; at_least_as_def v best; at_least_as_def v (fine_value small m l o); fine_value_def small m l o; item_def l o.n);
  match l with
  | [] -> { n = 0Z; r = 0Z; c = 0Z }
  | p :: rest ->
    let q = middle small p.row p.col in
    let c' = (if m.grid.dx <= 0Z then 0Z else (q.x - 2Z * m.grid.x0) / (2Z * m.grid.dx)) in let r' = (if m.grid.dy <= 0Z then 0Z else (2Z * m.grid.y0 - q.y) / (2Z * m.grid.dy)) in
    let here = { n = 0Z; r = r'; c = c' } in
    let next = (match at_point m q with None -> best | Some w -> larger m w best) in
    let o' = { o with n = o.n - 1Z } in
    let s = fine_is small m rest next o' in let s' = { s with n = s.n + 1Z } in
    ghost_ (grid_good_def m.grid; middle_is small p.row p.col; place_is m q o.r o.c; at_point_def m q; (match at_point m q with Some w -> larger_is m w best | None -> ());
      pixel_has_def m r' c' q; (match place_of m q with Some i -> index_up r' m.cols c'; nth_is m.values i | None -> ());
      value_of_def m r' c'; value_of_def m o.r o.c; fine_value_def small m l here; item_def l 0Z; fine_value_def small m l s'; fine_value_def small m rest s; item_def l s'.n; item_def rest s.n;
      fine_value_def small m rest o'; at_least_as_def v next; at_least_as_def next best; at_least_as_def v (fine_value small m rest o'));
    if (match next, best with Some a, Some b -> a <> b | Some _, None -> true | _ -> false) && (match largest_fine small m rest next, next with Some a, Some b -> a = b | _ -> false) then here else s'

(* {2 Coarse} *)

let rec (met_twice_is @ total) (p : corner) (r : run) (a : corner) (b : corner) : {u : unit | met p (around (doubled_corner a) (doubled_corner b) (doubled_run r)) = met_twice p (around a b r)} =
  around_def a b r; around_def (doubled_corner a) (doubled_corner b) (doubled_run r); doubled_run_def r; doubled_corner_def a; doubled_corner_def b;
  met_twice_def p (around a b r); met_def p (around (doubled_corner a) (doubled_corner b) (doubled_run r)); met_def p []; met_twice_def p [];
  match r with
  | [] -> meets_def p { a = doubled_corner b; b = doubled_corner a }
  | c :: rest -> doubled_corner_def c; meets_def p { a = doubled_corner b; b = doubled_corner c }; met_twice_is p rest a c
let rec (met_twice_append @ total) (p : corner) (l : side list) (m : side list) : {u : unit | met_twice p (append l m) = met_twice p l + met_twice p m} =
  append_def l m; met_twice_def p l; met_twice_def p (append l m); match l with [] -> () | _ :: rest -> met_twice_append p rest m
let rec (part_twice @ total) (p : corner) (l : runs) : {u : unit | met p (part_sides (doubled_runs l)) = met_twice p (part_sides l)} =
  doubled_runs_def l; part_sides_def l; part_sides_def (doubled_runs l); met_def p []; met_twice_def p [];
  match l with
  | [] -> ()
  | r :: rest ->
    part_twice p rest; ring_sides_def r; ring_sides_def (doubled_run r); doubled_run_def r;
    met_append p (ring_sides (doubled_run r)) (part_sides (doubled_runs rest)); met_twice_append p (ring_sides r) (part_sides rest);
    (match r with [] -> () | a :: more -> met_twice_is p more a a)
let rec (half_open_is @ total) (p : corner) (o : outline) (n : t) :
    {i : t | (match item o n with Some l -> half_open p (doubled o) || not (odd (met_twice p (part_sides l))) | None -> true)
      && (not (half_open p (doubled o)) || (match item o i with Some l -> odd (met_twice p (part_sides l)) | None -> false))} =
  ghost_ (doubled_def o; half_open_def p (doubled o); item_def o n; item_def o 0Z);
  match o with
  | [] -> 0Z
  | l :: rest ->
    ghost_ (odd_rings_is p (doubled_runs l); part_twice p l);
    if in_odd_rings p (doubled_runs l) then 0Z else begin let i = half_open_is p rest (n - 1Z) in ghost_ (item_def o (i + 1Z); item_def rest i); i + 1Z end

(* One step on in a row, or to the start of the next. *)
let (one_less @ total) (r : t) (c : t) (r' : t) (c' : t) (cols : t) : {u : unit | (r' - (r + 1Z)) * cols + (c' - 0Z) = (r' - r) * cols + (c' - (cols - 1Z)) - 1Z} = ()
(* A step of nothing stays in the row and the column. *)
let (same_step @ total) (r : t) (c : t) (r' : t) (c' : t) (cols : {n : t | 0Z < n && 0Z <= c && c < n && 0Z <= c' && c' < n}) : {u : unit | (r' - r) * cols + (c' - c) <> 0Z || (r = r' && c = c')} =
  if r < r' then times_up 1Z (r' - r) cols else if r' < r then times_up (r' - r) (-1Z) cols else ()
let rec (before_all @ total) (l : t list) (i : t) : {u : unit | 0Z <= i || item l i === None} = item_def l i
let rec (coarse_is @ total) (o : outline) (m : map) (r : t) (c : {c : t | 0Z <= c}) (l : {l : t list | c < m.cols || l === []}) (best : t option) (z : seen) :
    {s : seen | let v = largest_coarse (doubled o) m r c l best in at_least_as v best
      && (match item l ((z.r - r) * m.cols + (z.c - c)), item o z.n with
          | Some w, Some part when 0Z <= z.c && z.c < m.cols && odd (met_twice (twice_middle m.grid z.r z.c) (part_sides part)) && not (is_missing m w) -> at_least_as v (Some w)
          | _ -> true)
      && (v === best || (match v, item o s.n, item l ((s.r - r) * m.cols + (s.c - c)) with
          | Some v, Some part, Some w -> v = w && not (is_missing m v) && 0Z <= s.c && s.c < m.cols && odd (met_twice (twice_middle m.grid s.r s.c) (part_sides part)) | _ -> false))} =
  let v = ghost_ (largest_coarse (doubled o) m r c l best) in
  let k = ghost_ ((z.r - r) * m.cols + (z.c - c)) in
  ghost_ (largest_coarse_def (doubled o) m r c l best; at_least_as_def v best; item_def l k);
  match l with
  | [] -> z
  | w :: rest ->
    let p = middle m.grid r c in
    let i = half_open_is p o z.n in
    let next = if half_open p (doubled o) then larger m w best else best in
    ghost_ (middle_is m.grid r c; larger_def m w best; at_least_as_def next best; item_def l 0Z);
    let s = (if c + 1Z < m.cols then begin
        coarse_is o m r (c + 1Z) rest next z end
      else begin ghost_ (one_less r c z.r z.c m.cols); coarse_is o m (r + 1Z) 0Z rest next z end) in
    let changed = half_open p (doubled o) && not (is_missing m w) && (match best with Some b -> b < w | None -> true) in
    let last = (if c + 1Z < m.cols then largest_coarse (doubled o) m r (c + 1Z) rest next else largest_coarse (doubled o) m (r + 1Z) 0Z rest next) in
    let here = { n = i; r; c } in
    ghost_ (at_least_as_def v next; item_def l ((s.r - r) * m.cols + (s.c - c)); one_less r c s.r s.c m.cols; at_least_as_def v (Some w); before_all rest ((s.r - r) * m.cols + (s.c - c) - 1Z);
      if 0Z < m.cols && 0Z <= z.c && z.c < m.cols then same_step r c z.r z.c m.cols else ());
    if changed && (match last with Some a -> a = w | None -> false) then here else s

(* With the whole map to go through, a column number is in range unless the map has no numbers. *)
let (whole_map @ total) (m : {m : map | Read_laws.map_whole m.rows m.cols m.values}) : {u : unit | 0Z < m.cols || m.values === []} =
  Read_laws.map_whole_def m.rows m.cols m.values; Read_laws.size_def m.values; match m.values with [] -> () | _ :: rest -> Read_laws.size_up rest
let (coarse_told @ total) (o : outline) (m : {m : map | Read_laws.map_whole m.rows m.cols m.values}) (z : seen) :
    {s : seen | is_largest (largest_coarse (doubled o) m 0Z 0Z m.values None) (coarse_value o m s) (coarse_value o m z)} =
  let v = ghost_ (largest_coarse (doubled o) m 0Z 0Z m.values None) in
  ghost_ (whole_map m); let s = coarse_is o m 0Z 0Z m.values None z in
  ghost_ (let look (s : seen) : {u : unit | coarse_value o m s === (match item o s.n, item m.values ((s.r - 0Z) * m.cols + (s.c - 0Z)) with
      | Some part, Some w when 0Z <= s.c && s.c < m.cols && odd (met_twice (twice_middle m.grid s.r s.c) (part_sides part)) && not (is_missing m w) -> Some w | _ -> None)} =
      coarse_value_def o m s; value_of_def m s.r s.c; (match item m.values (s.r * m.cols + s.c) with Some w -> is_missing_def m w | None -> ()) in
    look s; look z; is_largest_def v (coarse_value o m s) (coarse_value o m z); at_least_as_def v (coarse_value o m z));
  s
let (tile_is @ total) (g : grid) (p : pixel) : {u : unit | square_of g p === tile g p} =
  square_of_def g p; tile_def g p; let _ : {u : unit | (p.col + 1Z) * g.dx = p.col * g.dx + g.dx} = () in let _ : {u : unit | (p.row + 1Z) * g.dy = p.row * g.dy + g.dy} = () in ()
let rec (tiles_are @ total) (g : grid) (l : pixel list) : {u : unit | squares g l === tiles g l} = squares_def g l; tiles_def g l; match l with [] -> () | p :: rest -> tile_is g p; tiles_are g rest
let (largest_told @ total) (f : fineness) (small : grid) (m : {m : map | grid_good m.grid && Read_laws.map_whole m.rows m.cols m.values}) (b : body) (z : seen) :
    {s : seen | largest_says f small m b (Question_spec.largest_of f small m b) s z} =
  let v = ghost_ (Question_spec.largest_of f small m b) in
  ghost_ (Question_spec.largest_of_def f small m b; drawn_def small b);
  let s = (match f, b with
    | Fine, Pixels l -> let s = fine_is small m l None z in ghost_ (at_least_as_def v (fine_value small m l z); is_largest_def v (fine_value small m l s) (fine_value small m l z)); s
    | _, Pixels l -> ghost_ (tiles_are small l); coarse_told (tiles small l) m z
    | _, Drawn o -> coarse_told o m z) in
  ghost_ (largest_says_def f small m b v s z); s

let rec (power_up @ total) (n : t) : {u : unit | 1Z <= power2 n} = power2_def n; if n <= 0Z then () else power_up (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (fits_are @ total) (size : {s : t | 1Z <= s}) (n : {n : t | 1Z <= n}) (c : t) : {u : unit | Stdlib.( = ) (fits_from size n c) (size * power2 (n - 1Z) <= c)} =
  fits_from_def size n c; power2_def (n - 1Z); power_up (n - 1Z);
  if c < size then times_up 1Z (power2 (n - 1Z)) size
  else if n <= 1Z then () else begin fits_are (2Z * size) (n - 1Z) c; let p = ghost_ (power2 (n - 1Z - 1Z)) in let _ : {u : unit | 2Z * size * p = size * (2Z * p)} = () in () end
[@@decreases n]
let (fits_told @ total) (order : t option) (catchment : t option) : {u : unit | fits_says order catchment (fits order catchment)} =
  fits_def order catchment; fits_says_def order catchment (fits order catchment);
  match order, catchment with Some n, Some c -> if 1Z <= n then begin fits_are 9Z n c; flag_def (fits_from 9Z n c) end else () | _ -> ()

(* {1 Section 8} *)

let rec (dry_is @ total) (maps : codes list) (i : {i : t | 0Z <= i}) : {u : unit | dry_maps maps i + wet_maps maps i = map_count maps} =
  dry_maps_def maps i; wet_maps_def maps i; map_count_def maps;
  match maps with [] -> () | m :: rest -> nth_is m.codes i; (match nth m.codes i with Some c -> is_water_def c | None -> ()); dry_is rest i
let (wet_is @ total) (need : t) (maps : codes list) (rows : t) (cols : t) (r : {r : t | 0Z <= r}) (c : {c : t | 0Z <= c}) :
    {u : unit | not (r < rows && c < cols) || Stdlib.( = ) (wet need maps (r * cols + c)) (has_water need maps rows cols r c)} =
  if r < rows && c < cols then begin index_up r cols c; dry_is maps (r * cols + c); wet_def need maps (r * cols + c); has_water_def need maps rows cols r c end else ()
let (gap_is @ total) (k : scales) (g : grid) (p : corner) (r : t) (c : t) : {u : unit | to_middle k g p r c = middle_gap k g p r c} =
  to_middle_def k g p r c; middle_gap_def k g p r c; middle_is g r c; let m = middle g r c in
  let e = (m.x - 2Z * p.x) * k.east in let n = (m.y - 2Z * p.y) * k.north in Number_spec.square_def e n;
  let e' = ghost_ (k.east * (2Z * p.x - m.x)) in let n' = ghost_ (k.north * (2Z * p.y - m.y)) in
  let _ : {u : unit | e' = -1Z * e} = () in let _ : {u : unit | n' = -1Z * n} = () in let _ : {u : unit | e' * e' = e * e} = () in let _ : {u : unit | n' * n' = n * n} = () in ()
let (reach_is @ total) (limit : t) (u : t) (d : t) : {v : unit | Stdlib.( = ) (in_reach limit u d) (close_enough limit u d)} =
  in_reach_def limit u d; close_enough_def limit u d; let _ : {v : unit | 2Z * u * (limit * 1000Z) = 1000Z * limit * (2Z * u)} = () in ()

(* [b] is the nearest water among the pixels before row [r] and column [c]. *)
let[@def] near_so_far (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) (rows : t) (cols : t) (r : t) (c : t) (b : water option) (r' : t) (c' : t) =
  let other = before r' c' r c && has_water need maps rows cols r' c' && close_enough limit u (middle_gap k g p r' c') in
  match b with
  | None -> not other
  | Some w ->
    before w.w_row w.w_col r c && has_water need maps rows cols w.w_row w.w_col && w.w_away = middle_gap k g p w.w_row w.w_col && close_enough limit u w.w_away
    && (not other || (let d = middle_gap k g p r' c' in w.w_away <= d && (w.w_away < d || not (before r' c' w.w_row w.w_col))))
let (one_pixel @ total) (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) (rows : t) (cols : t) (r : {r : t | 0Z <= r && r < rows}) (c : {c : t | 0Z <= c && c < cols}) (r' : t) (c' : t)
    (b : {b : water option | near_so_far k g u p limit need maps rows cols r c b r' c'}) :
    {v : unit | let next = (if wet need maps (r * cols + c) then (let d = to_middle k g p r c in if in_reach limit u d && nearer b d then Some { w_row = r; w_col = c; w_away = d } else b) else b) in
      near_so_far k g u p limit need maps rows cols r (c + 1Z) next r' c' && (c + 1Z < cols || near_so_far k g u p limit need maps rows cols (r + 1Z) 0Z next r' c')} =
  let d = to_middle k g p r c in
  let next = (if wet need maps (r * cols + c) then (if in_reach limit u d && nearer b d then Some { w_row = r; w_col = c; w_away = d } else b) else b) in
  wet_is need maps rows cols r c; gap_is k g p r c; reach_is limit u d; nearer_def b d;
  near_so_far_def k g u p limit need maps rows cols r c b r' c'; near_so_far_def k g u p limit need maps rows cols r (c + 1Z) next r' c'; near_so_far_def k g u p limit need maps rows cols (r + 1Z) 0Z next r' c';
  before_def r' c' r c; before_def r' c' r (c + 1Z); before_def r' c' (r + 1Z) 0Z; before_def r c r (c + 1Z); before_def r c (r + 1Z) 0Z; before_def r' c' r c; has_water_def need maps rows cols r' c';
  match b with Some w -> before_def w.w_row w.w_col r c; before_def w.w_row w.w_col r (c + 1Z); before_def w.w_row w.w_col (r + 1Z) 0Z; before_def r' c' w.w_row w.w_col | None -> ()
let rec (water_is @ total) (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) (rows : t) (cols : t) (r : {r : t | 0Z <= r}) (c : {c : t | 0Z <= c && (c = 0Z || c < cols)}) (r' : t) (c' : t)
    (b : {b : water option | near_so_far k g u p limit need maps rows cols r c b r' c'}) :
    {v : unit | let w = water_from k g u p limit need maps rows cols r c b in
      near_so_far k g u p limit need maps rows cols (if r < rows then rows else r) 0Z w r' c' || (cols <= 0Z && w === b)} =
  water_from_def k g u p limit need maps rows cols r c b;
  if rows <= r || cols <= c then begin near_so_far_def k g u p limit need maps rows cols r c b r' c'; near_so_far_def k g u p limit need maps rows cols r 0Z b r' c'; before_def r' c' r c; before_def r' c' r 0Z; has_water_def need maps rows cols r' c';
      (match b with Some w -> has_water_def need maps rows cols w.w_row w.w_col; before_def w.w_row w.w_col r c; before_def w.w_row w.w_col r 0Z | None -> ()) end
  else begin
    one_pixel k g u p limit need maps rows cols r c r' c' b;
    let next = (if wet need maps (r * cols + c) then (let d = to_middle k g p r c in if in_reach limit u d && nearer b d then Some { w_row = r; w_col = c; w_away = d } else b) else b) in
    if c + 1Z < cols then water_is k g u p limit need maps rows cols r (c + 1Z) r' c' next else water_is k g u p limit need maps rows cols (r + 1Z) 0Z r' c' next end
[@@decreases if rows <= r || cols <= c then 0Z else (rows - r) * cols - c]

let (own_is @ total) (g : {g : grid | grid_good g}) (p : corner) (r : t) (c : t) : {u : unit | let q = own_pixel g p in point_in g p q.row q.col && Stdlib.( = ) (point_in g p r c) (r = q.row && c = q.col)} =
  let q = own_pixel g p in own_pixel_def g p; grid_good_def g; point_in_def g p r c; point_in_def g p q.row q.col; step_is (p.x - g.x0) g.dx c; step_is (g.y0 - p.y) g.dy r
let (water_told @ total) (k : scales) (g : {g : grid | grid_good g}) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) (r : t) (c : t) :
    {v : unit | let z = size_of maps in water_says k g u p limit need maps z.row z.col (nearest_water k g u p limit need maps) r c} =
  let z = size_of maps in let q = own_pixel g p in let f = nearest_water k g u p limit need maps in
  nearest_water_def k g u p limit need maps; water_says_def k g u p limit need maps z.row z.col f r c; on_map_def z q; own_is g p r c;
  has_water_def need maps z.row z.col q.row q.col; has_water_def need maps z.row z.col r c;
  (if 0Z <= q.row && 0Z <= q.col then wet_is need maps z.row z.col q.row q.col else ());
  near_so_far_def k g u p limit need maps z.row z.col 0Z 0Z None r c; before_def r c 0Z 0Z;
  water_is k g u p limit need maps z.row z.col 0Z 0Z r c None;
  let w = water_from k g u p limit need maps z.row z.col 0Z 0Z None in
  let last = if 0Z < z.row then z.row else 0Z in
  near_so_far_def k g u p limit need maps z.row z.col last 0Z w r c; before_def r c last 0Z;
  close_enough_def limit u (middle_gap k g p r c); (match w with Some w -> close_enough_def limit u w.w_away | None -> ())

let (reaches_told @ total) (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (size : pixel) : {v : unit | reaches_says k g u p limit size.row size.col (reaches k g u p limit size)} =
  reaches_def k g u p limit size; reaches_says_def k g u p limit size.row size.col (reaches k g u p limit size);
  let east = ghost_ (g.x0 + size.col * g.dx) in let south = ghost_ (g.y0 - size.row * g.dy) in
  let _ : {v : unit | (p.x - g.x0) * k.east = k.east * p.x - k.east * g.x0} = () in let _ : {v : unit | (east - p.x) * k.east = k.east * east - k.east * p.x} = () in
  let _ : {v : unit | (g.y0 - p.y) * k.north = k.north * g.y0 - k.north * p.y} = () in let _ : {v : unit | (p.y - south) * k.north = k.north * p.y - k.north * south} = () in
  let _ : {v : unit | 1000Z * limit * u = u * (limit * 1000Z)} = () in ()
