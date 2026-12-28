(* The answer of the definition has the numbers that plain_answers.ml asks for. *)
open Bigint
open Shape_spec
open Rule_spec
open Question_spec
open Plain_shapes
open Plain_bodies
open Plain_rules
open Plain_answers
open Body_laws

(* {1 What is refused of a whole question} *)

let rec (lengths_up @ total) (l : t list) : {u : unit | 0Z <= Rule_spec.length l} = length_def l; match l with [] -> () | _ :: rest -> lengths_up rest
let rec (there_is @ total) (l : t list) (i : t) : {u : unit | Stdlib.( = ) (is_there (item l i)) (0Z <= i && i < Rule_spec.length l)} =
  length_def l; item_def l i; is_there_def (item l i); lengths_up l; match l with [] -> () | _ :: rest -> lengths_up rest; there_is rest (i - 1Z); is_there_def (item rest (i - 1Z))
let (fault_at @ total) (n : t) (which : t) (i : t) : {w : fault_place | w.n = n && w.which = which && w.i = i} = { n; which; i }
let rec (lengths_told @ total) (l : shares list) : {w : fault_place | same_lengths l || odd_lengths l w} =
  ghost_ (same_lengths_def l; item_def l 0Z);
  match l with
  | [] -> fault_at 0Z 0Z 0Z
  | s :: rest ->
    let a = Rule_spec.length s.k in let b = Rule_spec.length s.kr in let c = Rule_spec.length s.krz in
    ghost_ (same_length_def s; lengths_up s.k; lengths_up s.kr; lengths_up s.krz);
    if a = b && b = c then begin let v = lengths_told rest in let w = fault_at (v.n + 1Z) v.which v.i in ghost_ (odd_lengths_def rest v; odd_lengths_def l w; item_def l w.n; item_def rest v.n); w end
    else begin
      let i = (if a <= b && a <= c then a else if b <= c then b else c) in let w = fault_at 0Z 0Z i in
      ghost_ (odd_lengths_def l w; there_is s.k i; there_is s.kr i; there_is s.krz i); w end
let rec (lengths_even @ total) (l : {l : shares list | same_lengths l}) (w : fault_place) : {u : unit | not (odd_lengths l w)} =
  same_lengths_def l; odd_lengths_def l w; item_def l w.n;
  match l with [] -> () | s :: rest -> same_length_def s; there_is s.k w.i; there_is s.kr w.i; there_is s.krz w.i; let v = { w with n = w.n - 1Z } in lengths_even rest v; odd_lengths_def rest v

let rec (share_out @ total) (l : t list) : {i : t | are_shares l || (match item l i with Some v -> v < -1Z || 10_000Z < v | None -> false)} =
  ghost_ (are_shares_def l; item_def l 0Z);
  match l with [] -> 0Z | v :: rest -> if v < -1Z || 10_000Z < v then 0Z else begin let i = share_out rest in ghost_ (item_def l (i + 1Z); item_def rest i); i + 1Z end
let rec (shares_told @ total) (l : shares list) : {w : fault_place | all_shares l || bad_share l w} =
  ghost_ (all_shares_def l; item_def l 0Z);
  match l with
  | [] -> fault_at 0Z 0Z 0Z
  | s :: rest ->
    if are_shares s.k && are_shares s.kr && are_shares s.krz then begin
      let v = shares_told rest in let w = fault_at (v.n + 1Z) v.which v.i in ghost_ (bad_share_def rest v; bad_share_def l w; item_def l w.n; item_def rest v.n); w end
    else begin
      let which = (if not (are_shares s.k) then 1Z else if not (are_shares s.kr) then 2Z else 3Z) in
      let i = (if not (are_shares s.k) then share_out s.k else if not (are_shares s.kr) then share_out s.kr else share_out s.krz) in
      let w = fault_at 0Z which i in ghost_ (bad_share_def l w; list_of_def s which); w end
let rec (shares_stay @ total) (l : {l : shares list | all_shares l}) (w : fault_place) : {u : unit | not (bad_share l w)} =
  all_shares_def l; bad_share_def l w; item_def l w.n;
  match l with [] -> () | s :: rest -> list_of_def s w.which; Best_laws.share_low (list_of s w.which) w.i; let v = { w with n = w.n - 1Z } in shares_stay rest v; bad_share_def rest v

let rec (sizes_told @ total) (z : pixel) (l : codes list) : {n : t | all_sized z l || (match item l n with Some m -> m.c_rows <> z.row || m.c_cols <> z.col | None -> false)} =
  ghost_ (all_sized_def z l; item_def l 0Z);
  match l with [] -> 0Z | m :: rest -> if m.c_rows = z.row && m.c_cols = z.col then begin let n = sizes_told z rest in ghost_ (item_def l (n + 1Z); item_def rest n); n + 1Z end else 0Z
let rec (sizes_same @ total) (z : pixel) (l : {l : codes list | all_sized z l}) (n : t) : {u : unit | match item l n with Some m -> m.c_rows = z.row && m.c_cols = z.col | None -> true} =
  all_sized_def z l; item_def l n; match l with [] -> () | _ :: rest -> sizes_same z rest (n - 1Z)
let (first_map @ total) (l : codes list) : {u : unit | match item l 0Z, l with Some m, _ :: _ -> size_of l === { row = m.c_rows; col = m.c_cols } | None, [] -> true | _ -> false} = size_of_def l; item_def l 0Z
let rec (count_is @ total) (l : codes list) : {u : unit | map_count l = how_many l} = map_count_def l; how_many_def l; match l with [] -> () | _ :: rest -> count_is rest

let (run_told @ total) (q : question) (w' : fault_place @ ghost) : {w : fault_place | run_refused q (fault q) w w'} @ real =
  let w = (match q with
    | Years q -> if same_lengths q.y_bodies then shares_told q.y_bodies else lengths_told q.y_bodies
    | Water q -> fault_at (sizes_told (size_of q.maps) q.maps) 0Z 0Z
    | _ -> fault_at 0Z 0Z 0Z) in
  ghost_ (fault_def q; run_refused_def q (fault q) w w';
    match q with
    | Drainage _ | Corner _ -> ()
    | Type q -> limit_good_def q.t_limit; bad_limit_def q.t_limit
    | Largest q -> grid_good_def q.small; grid_good_def q.orders.grid; grid_good_def q.catchments.grid; no_size_def q.small; no_size_def q.orders.grid; no_size_def q.catchments.grid
    | Years q -> if same_lengths q.y_bodies then begin lengths_even q.y_bodies w'; if all_shares q.y_bodies then shares_stay q.y_bodies w' else () end else ()
    | Water q -> limit_good_def q.w_limit; bad_limit_def q.w_limit; beyond_is q.w_unit q.w_point; grid_good_def q.w_grid; no_size_def q.w_grid; is_empty_def q.maps; first_map q.maps; count_is q.maps; bad_need_def q.need q.maps;
      odd_map_def q.maps w; odd_map_def q.maps w'; if all_sized (size_of q.maps) q.maps then sizes_same (size_of q.maps) q.maps w'.n else ()
    | Watersheds q -> limit_good_def q.s_limit; bad_limit_def q.s_limit; beyond_is q.s_unit q.s_point);
  w

(* {1 The numbers of one body} *)

let (flag_is @ total) (b : bool) : {u : unit | flag b = truth b} = flag_def b; truth_def b
let empty_seen : seen = { n = 0Z; r = 0Z; c = 0Z }
let blank_proof : proof = { a = nowhere; b = nowhere; i = 0Z; v = nowhere; why = Of_sides (0Z, 0Z); centre = { x = 0Z; y = 0Z }; k = { east = 0Z; north = 0Z; sure = false }; root = 0Z; river = None; canal = None; near = { above = 0Z; below = 1Z }; to_river = { apart_by = None; how = Of_sides (0Z, 0Z) }; to_canal = { apart_by = None; how = Of_sides (0Z, 0Z) }; seen1 = empty_seen; seen2 = empty_seen }

let (drainage_told @ total) (u : t) (lines : runs list) (body : outline) (onto : t list) (o : others @ ghost) :
    {z : proof | match drainage_entry u lines body onto with why :: touch :: rest -> drainage_row u lines body why touch z o && rest === onto | _ -> false} @ real =
  let x = ghost_ o.any in let w = body_told u body (ghost_ x.v') (ghost_ x.w') in let f = body_fault u body in
  let s = Rule_laws.lines_told u lines x in let g = lines_fault u lines in
  let h = Rule_laws.lines_touch body lines x in
  let refused = f <> 0Z || g <> 0Z in
  let z = { blank_proof with a = w.v1; b = w.v2; i = (if refused then s.i else h.i); v = s.v; why = h.why } in
  ghost_ (drainage_entry_def u lines body onto; let t = flag (on_lines body lines) in
    let why = if f <> 0Z then f else g in drainage_row_def u lines body why (if why = 0Z then t else -1Z) z o;
    line_refused_def u lines 0Z s.i s.v x; line_refused_def u lines 0Z z.i z.v x); z

let (is_length_told @ total) (u : {u : t | 0Z < u}) (d : {d : square | is_square d}) : {v : unit | is_length u d (millimetres u d)} =
  is_square_def d; is_length_def u d (millimetres u d); millimetres_def u d; let _ : {v : unit | 0Z < u * u} = () in let b = d.below * (u * u) in let _ : {v : unit | 0Z < b} = () in nearest_root_is d.above b

let (listed_is @ total) (f : features) : {u : unit | listed f === listed_items f && Stdlib.( = ) (is_present f) (not (is_absent f))} = listed_def f; listed_items_def f; is_present_def f; is_absent_def f
(* That nothing is refused does not depend on what would show it. *)
let (none_refused @ total) (u : t) (l : feature list) (i : t) (v : place) (i' : t) (v' : place) (x : {x : any | feature_refused u l 0Z i v x}) : {w : unit | feature_refused u l 0Z i' v' x} =
  feature_refused_def u l 0Z i v x; feature_refused_def u l 0Z i' v' x; match item l x.n' with Some g -> shape_refused_def u g.shape 0Z v x.v'; shape_refused_def u g.shape 0Z v' x.v' | None -> ()
let (type_told @ total) (q : {q : types | 0Z < q.t_unit}) (body : outline) (onto : t list) (j : t) (o : others @ ghost) :
    {z : proof | match type_entry q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals body onto with
      | why :: kind :: index :: r1 :: r2 :: r3 :: c1 :: c2 :: c3 :: mm :: sure :: rest -> type_says q body { why; kind; index; r1; r2; r3; c1; c2; c3; mm; sure } j z o && rest === onto
      | _ -> false} @ real =
  let u = q.t_unit in let x = ghost_ o.any in let c = centre u (of_outline body) in
  let w = centred_told u body (ghost_ x.v') (ghost_ x.w') in let k = scales (billion ()) c.y in let root = scales_are (billion ()) c.y in
  let rivers = listed q.rivers in let canals = listed q.canals in
  let f = centred_fault u body in let g = features_fault u rivers in let h = ghost_ (features_fault u canals) in
  let s = Rule_laws.features_told u rivers x in let t = Rule_laws.features_told u canals x in
  let river = match_from k u q.t_limit q.pick q.unnamed body 0Z rivers None in let canal = match_from k u q.t_limit q.pick q.unnamed body 0Z canals None in
  let late = f = 0Z && g = 0Z in
  (* The one of the two that is given out. *)
  let other = Of_sides (0Z, 0Z) in
  let why_of (m : match_ option) : {why : common | match m with Some m -> distance_says k body m.feature.shape (distance k body m.feature.shape) why x.v' x.in' x.i' x.j' | None -> true} =
    match m with Some m -> Shape_laws.distance_is k body m.feature.shape (ghost_ x.v') (ghost_ x.in') (ghost_ x.i') (ghost_ x.j') | None -> other in
  let why = (match river with Some _ -> why_of river | None -> why_of canal) in
  let z = { blank_proof with a = w.v1; b = w.v2; i = (if late then t.i else s.i); v = (if late then t.v else s.v); why; centre = c; k; root; river; canal; to_river = Rule_laws.gap_of k body rivers j x; to_canal = Rule_laws.gap_of k body canals j x } in
  ghost_ (
    billion_def (); listed_is q.rivers; listed_is q.canals; type_entry_def q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals body onto; type_fault_def u q.rivers q.canals body;
    type_of_def k u q.t_limit q.partial q.pick q.unnamed q.rivers q.canals body;
    (if g = 0Z then none_refused u rivers s.i s.v z.i z.v x else ()); (if h = 0Z then none_refused u canals t.i t.v z.i z.v x else ());
    Rule_laws.match_shown k u q.t_limit q.pick q.unnamed body rivers j x z.to_river; Rule_laws.match_shown k u q.t_limit q.pick q.unnamed body canals j x z.to_canal;
    listed_def q.rivers; listed_def q.canals; is_absent_def q.rivers; is_absent_def q.canals; Rule_laws.absent_gives_none k u q.t_limit q.pick q.unnamed body;
    Rule_laws.kind_told q.partial q.rivers q.canals river canal;
    let kind = kind_of q.partial q.rivers q.canals river canal in
    match_numbers_def u kind (flag k.sure :: onto); flag_is k.sure;
    (match river with Some m -> Rule_laws.match_told k u q.t_limit q.pick q.unnamed body rivers j; Rule_laws.match_fits_def k u q.t_limit q.pick q.unnamed body rivers river j; Rule_laws.square_is k u q.t_limit q.unnamed body rivers m.index; Rule_laws.seen_square_def k u q.t_limit q.unnamed body m.feature; is_length_told u m.far | None -> ());
    (match canal with Some m -> Rule_laws.match_told k u q.t_limit q.pick q.unnamed body canals j; Rule_laws.match_fits_def k u q.t_limit q.pick q.unnamed body canals canal j; Rule_laws.square_is k u q.t_limit q.unnamed body canals m.index; Rule_laws.seen_square_def k u q.t_limit q.unnamed body m.feature; is_length_told u m.far | None -> ());
    kind_says_def q.partial (is_present q.rivers) (is_present q.canals) river canal kind;
    match type_entry q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals body onto with
    | why :: kind :: index :: r1 :: r2 :: r3 :: c1 :: c2 :: c3 :: mm :: sure :: _ ->
      let r = { why; kind; index; r1; r2; r3; c1; c2; c3; mm; sure } in type_says_def q body r j z o; kind_number_def q body r z x; no_match_def r
    | _ -> ());
  z

let (pixels_refused @ total) (small : grid) (b : Rule_spec.body) : {v : unit | drawn small b === outline_of small b} = drawn_def small b; outline_of_def small b; match b with Pixels l -> Map_laws.tiles_are small l | Drawn _ -> ()
let[@def] value_ok (v : t option) = match v with Some v -> v <> -1Z | None -> true
let (none_or @ total) (v : {v : t option | value_ok v}) : {u : unit | number_or_none (or_missing v) === v} = value_ok_def v; or_missing_def v; number_or_none_def (or_missing v)
let (seen_ok @ total) (f : fineness) (small : grid) (m : map) (b : Rule_spec.body) (best : t option) (s : seen) (n : {n : seen | largest_says f small m b best s n}) : {u : unit | value_ok best} =
  value_ok_def best; largest_says_def f small m b best s n; value_of_def m s.r s.c;
  match b with
  | Pixels l -> let o = tiles small l in is_largest_def best (coarse_value o m s) (coarse_value o m n); is_largest_def best (fine_value small m l s) (fine_value small m l n); coarse_value_def o m s; fine_value_def small m l s
  | Drawn o -> is_largest_def best (coarse_value o m s) (coarse_value o m n); coarse_value_def o m s
let (largest_told @ total) (q : {q : largest | grid_good q.orders.grid && grid_good q.catchments.grid && Place_laws.all_filled (Largest q)}) (b : Rule_spec.body) (onto : t list) (o : others @ ghost) :
    {z : proof | match largest_entry q.l_unit q.fineness q.small q.orders q.catchments b onto with why :: order :: catchment :: fits :: rest -> largest_row q b why order catchment fits z o && rest === onto | _ -> false} @ real =
  let u = q.l_unit in let x = ghost_ o.any in let d = drawn q.small b in
  let w = body_told u d (ghost_ x.v') (ghost_ x.w') in
  ghost_ (Place_laws.all_filled_def (Largest q); pixels_refused q.small b);
  let s = Map_laws.largest_told q.fineness q.small q.orders b (ghost_ o.seen) in let t = Map_laws.largest_told q.fineness q.small q.catchments b (ghost_ o.seen) in
  let z = { blank_proof with a = w.v1; b = w.v2; seen1 = s; seen2 = t } in
  ghost_ (
    largest_entry_def u q.fineness q.small q.orders q.catchments b onto; largest_fault_def u q.small q.fineness b; is_fine_def q.fineness; is_drawn_def b;
    let n = largest_of q.fineness q.small q.orders b in let c = largest_of q.fineness q.small q.catchments b in
    seen_ok q.fineness q.small q.orders b n s o.seen; seen_ok q.fineness q.small q.catchments b c t o.seen; none_or n; none_or c; Map_laws.fits_told n c;
    match largest_entry q.l_unit q.fineness q.small q.orders q.catchments b onto with why :: order :: catchment :: fits :: _ -> largest_row_def q b why order catchment fits z o | _ -> ());
  z

let (corner_told @ total) (u : {u : t | 0Z < u}) (parts : parts) (body : outline) (onto : t list) (o : others @ ghost) :
    {z : proof | match corner_entry u parts body onto with why :: part :: place :: x :: y :: mm :: sure :: rest -> corner_says u parts body { why; part; place; x; y; mm; sure } z o && rest === onto | _ -> false} @ real =
  let x = ghost_ o.any in let c = centre u (of_outline body) in let w = centred_told u body (ghost_ x.v') (ghost_ x.w') in let k = scales (billion ()) c.y in let root = scales_are (billion ()) c.y in
  let z = { blank_proof with a = w.v1; b = w.v2; centre = c; k; root } in
  ghost_ (
    billion_def (); corner_entry_def u parts body onto; flag_is k.sure; centred_fault_def u body; body_fault_def u body;
    if centred_fault u body = 0Z then begin
      Best_laws.some_farthest k u parts c body; Best_laws.farthest_told k u parts c body x.i' x.j';
      match farthest k u parts c body with
      | Some f ->
        farthest_says_def k u parts c body f x.i' x.j'; corner_gap_def k u c f.corner;
        let s = { above = f.away; below = 1Z } in is_square_def s; let nano = 1_000_000_000Z * u in
        let _ : {v : unit | let e = k.east * (1_000_000_000Z * f.corner.x - u * c.x) in let n = k.north * (1_000_000_000Z * f.corner.y - u * c.y) in 0Z <= e * e && 0Z <= n * n} = () in
        let _ : {v : unit | 0Z < nano} = () in is_length_told nano s; is_length_def nano s (millimetres nano s); is_length_def nano s (nearest_root f.away (nano * nano)); millimetres_def nano s
      | None -> ()
    end else ();
    match corner_entry u parts body onto with
    | why :: part :: place :: x :: y :: mm :: sure :: _ -> corner_says_def u parts body { why; part; place; x; y; mm; sure } z o
    | _ -> ());
  z

let (water_told @ total) (q : {q : water_near | 0Z < q.w_unit && grid_good q.w_grid && not (is_empty q.maps)}) (o : others @ ghost) :
    {z : proof | match answer (Water q) with [ how; reaches; sure; mm; row; col; x; y ] -> water_row_says q { how; reaches; sure; mm; row; col; x; y } z o.any | _ -> false} @ real =
  let u = q.w_unit in let x = ghost_ o.any in let p = q.w_point in let g = q.w_grid in let k = scales u p.y in let root = scales_are u p.y in
  let z = { blank_proof with k; root } in
  ghost_ (
    let size = size_of q.maps in first_map q.maps; is_empty_def q.maps; answer_def (Water q); flag_is k.sure;
    let b = reaches k g u p q.w_limit size in flag_def b; Map_laws.reaches_told k g u p q.w_limit size; Map_laws.water_told k g u p q.w_limit q.need q.maps x.i' x.j';
    let f = nearest_water k g u p q.w_limit q.need q.maps in water_numbers_def u g p b k.sure f;
    (match f with
     | Near w ->
       water_says_def k g u p q.w_limit q.need q.maps size.row size.col f x.i' x.j'; Map_laws.middle_is g w.w_row w.w_col; middle_gap_def k g p w.w_row w.w_col;
       let c = twice_middle g w.w_row w.w_col in
       let _ : {v : unit | let e = k.east * (2Z * p.x - c.x) in let n = k.north * (2Z * p.y - c.y) in 0Z <= e * e && 0Z <= n * n} = () in
       let s = { above = w.w_away; below = 1Z } in is_square_def s; let two = 2Z * u in is_length_told two s; is_length_def two s (millimetres two s); is_length_def two s (nearest_root w.w_away (two * two)); millimetres_def two s
     | _ -> ());
    match answer (Water q) with [ how; reaches; sure; mm; row; col; px; y ] -> water_row_says_def q { how; reaches; sure; mm; row; col; x = px; y } z x | _ -> ());
  z

(* {1 The place of each body in the answer} *)

let (all_of @ total) (l : t list) : {u : unit | after_first l 0Z === l} = after_first_def l 0Z
let (skip1 @ total) (a : t) (l : t list) (n : {n : t | 1Z <= n}) : {u : unit | after_first (a :: l) n === after_first l (n - 1Z)} = after_first_def (a :: l) n
let (skip2 @ total) (a : t) (b : t) (l : t list) (n : {n : t | 2Z <= n}) : {u : unit | after_first (a :: b :: l) n === after_first l (n - 2Z)} = skip1 a (b :: l) n; skip1 b l (n - 1Z)
let (skip3 @ total) (a : t) (b : t) (c : t) (l : t list) (n : {n : t | 3Z <= n}) : {u : unit | after_first (a :: b :: c :: l) n === after_first l (n - 3Z)} = skip2 a b (c :: l) n; skip1 c l (n - 2Z)
let (skip4 @ total) (a : t) (b : t) (c : t) (d : t) (l : t list) (n : {n : t | 4Z <= n}) : {u : unit | after_first (a :: b :: c :: d :: l) n === after_first l (n - 4Z)} = skip2 a b (c :: d :: l) n; skip2 c d l (n - 2Z)
let (skip7 @ total) (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) (g : t) (l : t list) (n : {n : t | 7Z <= n}) : {u : unit | after_first (a :: b :: c :: d :: e :: f :: g :: l) n === after_first l (n - 7Z)} =
  skip4 a b c d (e :: f :: g :: l) n; skip3 e f g l (n - 4Z)
let (skip11 @ total) (a : t) (b : t) (c : t) (d : t) (e : t) (f : t) (g : t) (h : t) (i : t) (j : t) (k : t) (l : t list) (n : {n : t | 11Z <= n}) :
    {u : unit | after_first (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: l) n === after_first l (n - 11Z)} = skip7 a b c d e f g (h :: i :: j :: k :: l) n; skip4 h i j k l (n - 7Z)
let (none_left @ total) (n : {n : t | 0Z <= n}) : {u : unit | after_first ([] : t list) n === []} = after_first_def ([] : t list) n

let rec (drainage_place @ total) (u : t) (lines : runs list) (l : outline list) (n : t) (o : others @ ghost) :
    {z : proof | match item l n, after_first (drainage_entries u lines l) (2Z * n) with Some b, why :: touch :: _ -> drainage_row u lines b why touch z o | Some _, _ -> false | None, rest -> ended n rest} @ real =
  let all = ghost_ (drainage_entries u lines l) in
  ghost_ (drainage_entries_def u lines l; item_def l n; ended_def n (after_first all (2Z * n)); is_empty_def (after_first all (2Z * n)));
  match l with
  | [] -> ghost_ (if 0Z <= n then none_left (2Z * n) else ()); blank_proof
  | b :: rest ->
    if n < 0Z then blank_proof
    else begin
      let more = drainage_entries u lines rest in let z = drainage_told u lines b more o in
      if n = 0Z then begin ghost_ (all_of all); z end
      else begin ghost_ (match all with why :: touch :: later -> skip2 why touch later (2Z * n); ended_def (n - 1Z) (after_first more (2Z * (n - 1Z))) | _ -> ()); drainage_place u lines rest (n - 1Z) o end
    end
let rec (type_place @ total) (q : {q : types | 0Z < q.t_unit}) (l : outline list) (n : t) (j : t) (o : others @ ghost) :
    {z : proof | match item l n, after_first (type_entries q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals l) (11Z * n) with
      | Some b, why :: kind :: index :: r1 :: r2 :: r3 :: c1 :: c2 :: c3 :: mm :: sure :: _ -> type_says q b { why; kind; index; r1; r2; r3; c1; c2; c3; mm; sure } j z o
      | Some _, _ -> false | None, rest -> ended n rest} @ real =
  let all = ghost_ (type_entries q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals l) in
  ghost_ (type_entries_def q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals l; item_def l n; ended_def n (after_first all (11Z * n)); is_empty_def (after_first all (11Z * n)));
  match l with
  | [] -> ghost_ (if 0Z <= n then none_left (11Z * n) else ()); blank_proof
  | b :: rest ->
    if n < 0Z then blank_proof
    else begin
      let more = type_entries q.t_unit q.t_limit q.partial q.pick q.unnamed q.rivers q.canals rest in let z = type_told q b more j o in
      if n = 0Z then begin ghost_ (all_of all); z end
      else begin
        ghost_ (match all with a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: later -> skip11 a b c d e f g h i j k later (11Z * n); ended_def (n - 1Z) (after_first more (11Z * (n - 1Z))) | _ -> ());
        type_place q rest (n - 1Z) j o end
    end
let rec (largest_place @ total) (q : {q : largest | grid_good q.orders.grid && grid_good q.catchments.grid && Place_laws.all_filled (Largest q)}) (l : Rule_spec.body list) (n : t) (o : others @ ghost) :
    {z : proof | match item l n, after_first (largest_entries q.l_unit q.fineness q.small q.orders q.catchments l) (4Z * n) with
      | Some b, why :: order :: catchment :: fits :: _ -> largest_row q b why order catchment fits z o | Some _, _ -> false | None, rest -> ended n rest} @ real =
  let all = ghost_ (largest_entries q.l_unit q.fineness q.small q.orders q.catchments l) in
  ghost_ (largest_entries_def q.l_unit q.fineness q.small q.orders q.catchments l; item_def l n; ended_def n (after_first all (4Z * n)); is_empty_def (after_first all (4Z * n)));
  match l with
  | [] -> ghost_ (if 0Z <= n then none_left (4Z * n) else ()); blank_proof
  | b :: rest ->
    if n < 0Z then blank_proof
    else begin
      let more = largest_entries q.l_unit q.fineness q.small q.orders q.catchments rest in let z = largest_told q b more o in
      if n = 0Z then begin ghost_ (all_of all); z end
      else begin ghost_ (match all with a :: b :: c :: d :: later -> skip4 a b c d later (4Z * n); ended_def (n - 1Z) (after_first more (4Z * (n - 1Z))) | _ -> ()); largest_place q rest (n - 1Z) o end
    end
let rec (corner_place @ total) (u : {u : t | 0Z < u}) (parts : parts) (l : outline list) (n : t) (o : others @ ghost) :
    {z : proof | match item l n, after_first (corner_entries u parts l) (7Z * n) with
      | Some b, why :: part :: place :: x :: y :: mm :: sure :: _ -> corner_says u parts b { why; part; place; x; y; mm; sure } z o | Some _, _ -> false | None, rest -> ended n rest} @ real =
  let all = ghost_ (corner_entries u parts l) in
  ghost_ (corner_entries_def u parts l; item_def l n; ended_def n (after_first all (7Z * n)); is_empty_def (after_first all (7Z * n)));
  match l with
  | [] -> ghost_ (if 0Z <= n then none_left (7Z * n) else ()); blank_proof
  | b :: rest ->
    if n < 0Z then blank_proof
    else begin
      let more = corner_entries u parts rest in let z = corner_told u parts b more o in
      if n = 0Z then begin ghost_ (all_of all); z end
      else begin ghost_ (match all with a :: b :: c :: d :: e :: f :: g :: later -> skip7 a b c d e f g later (7Z * n); ended_def (n - 1Z) (after_first more (7Z * (n - 1Z))) | _ -> ()); corner_place u parts rest (n - 1Z) o end
    end
let rec (year_place @ total) (l : year list) (n : t) :
    {u : unit | match item l n, after_first (year_entries l) (2Z * n) with Some y, best :: score :: _ -> best = y.year && score = (if y.year = -1Z then -1Z else y.score) | Some _, _ -> false | None, rest -> ended n rest} =
  let all = year_entries l in
  year_entries_def l; item_def l n; ended_def n (after_first all (2Z * n)); is_empty_def (after_first all (2Z * n));
  match l with
  | [] -> if 0Z <= n then none_left (2Z * n) else ()
  | _ :: rest ->
    if n < 0Z then () else if n = 0Z then all_of all
    else (match all with a :: b :: later -> skip2 a b later (2Z * n); year_place rest (n - 1Z); ended_def (n - 1Z) (after_first later (2Z * (n - 1Z))) | _ -> ())

(* {1 The entries of watersheds}  [l] are the watersheds from number [i] on. *)

let[@def] square_near (k : scales) (u : t) (limit : t) (p : corner) (o : outline) : square option = match distance k o (Line [ [ p ] ]) with Some d when within limit u d -> Some d | _ -> None
let (near_is @ total) (k : scales) (u : t) (limit : t) (p : corner) (o : outline) (g : {g : gap | g.apart_by === distance k o (Line [ [ p ] ])}) :
    {v : unit | square_near k u limit p o === when_near limit u g && (match square_near k u limit p o with Some d -> is_square d && g.apart_by === Some d && in_metres limit u d | None -> true)} =
  let s = Line [ [ p ] ] in
  square_near_def k u limit p o; when_near_def limit u g; let _ = Shape_laws.distance_told k o s in Shape_laws.good_def (distance k o s);
  match distance k o s with Some d -> Rule_laws.metres_are limit u d | None -> ()
let[@def] is_shown (k : scales) (u : t) (limit : t) (p : corner) (o : outline) = body_fault u o <> 0Z || (match square_near k u limit p o with Some _ -> true | None -> false)
(* The entry of one watershed. *)
let (shed_told @ total) (k : scales) (u : {u : t | 0Z < u}) (p : corner) (limit : t) (i : t) (w : outline) (onto : t list) (x : any @ ghost) :
    {z : proof | z.k === k && (if is_shown k u limit p w then (match watershed_entry k u p limit i w onto with index :: why :: mm :: rest -> index = i && shed_says k u p limit w why mm z x && rest === onto | _ -> false)
      else watershed_entry k u p limit i w onto === onto && body_refused u w 0Z z.a z.b x.v' x.w' && gap_says k w (Line [ [ p ] ]) z.to_river x && when_near limit u z.to_river === None)} @ real =
  let v = body_told u w (ghost_ x.v') (ghost_ x.w') in let why = Shape_laws.distance_is k w (Line [ [ p ] ]) (ghost_ x.v') (ghost_ x.in') (ghost_ x.i') (ghost_ x.j') in
  let gap = { apart_by = distance k w (Line [ [ p ] ]); how = why } in
  let z = { blank_proof with a = v.v1; b = v.v2; k; why; near = (match gap.apart_by with Some d -> d | None -> blank_proof.near); to_river = gap } in
  ghost_ (is_shown_def k u limit p w; watershed_entry_def k u p limit i w onto; square_near_def k u limit p w; near_is k u limit p w gap; gap_says_def k w (Line [ [ p ] ]) gap x;
    (match square_near k u limit p w with Some d -> is_length_told u d | None -> ());
    match watershed_entry k u p limit i w onto with _ :: why :: mm :: _ -> shed_says_def k u p limit w why mm z x | _ -> ()); z

let rec (first_low @ total) (k : scales) (u : {u : t | 0Z < u}) (p : corner) (limit : t) (i : t) (l : outline list) (x : any) :
    {v : unit | match watershed_entries k u p limit i l with [] -> true | index :: _ -> i <= index} =
  watershed_entries_def k u p limit i l;
  match l with [] -> () | w :: rest -> first_low k u p limit (i + 1Z) rest x; let _ = shed_told k u p limit i w (watershed_entries k u p limit (i + 1Z) rest) x in ()
let rec (shed_place @ total) (k : scales) (u : {u : t | 0Z < u}) (p : corner) (limit : t) (i : t) (l : outline list) (n : {n : t | 0Z <= n}) (x : any @ ghost) :
    {z : proof | z.k === k && (match after_first (watershed_entries k u p limit i l) (3Z * n) with
      | index :: why :: mm :: more -> i <= index && (match item l (index - i) with Some w -> shed_says k u p limit w why mm z x | None -> false) && (match more with next :: _ -> index < next | [] -> true)
      | [] -> true | _ -> false)} @ real =
  let all = ghost_ (watershed_entries k u p limit i l) in
  ghost_ (watershed_entries_def k u p limit i l);
  match l with
  | [] -> ghost_ (none_left (3Z * n)); { blank_proof with k }
  | w :: rest ->
    let more = watershed_entries k u p limit (i + 1Z) rest in let z = shed_told k u p limit i w more x in
    let shown = is_shown k u limit p w in
    ghost_ (first_low k u p limit (i + 1Z) rest x; item_def l 0Z);
    if shown && n = 0Z then begin ghost_ (all_of all); z end
    else begin
      let n' = if shown then n - 1Z else n in
      let y = shed_place k u p limit (i + 1Z) rest n' x in
      ghost_ ((match all with a :: b :: c :: later -> if shown then skip3 a b c later (3Z * n) else () | _ -> ());
        match after_first more (3Z * n') with index :: _ -> item_def l (index - i) | [] -> ());
      y
    end
(* The number of the entry of watershed [m], when it has one. *)
let rec (shed_listed @ total) (k : scales) (u : {u : t | 0Z < u}) (p : corner) (limit : t) (i : t) (l : outline list) (m : t) (x : any @ ghost) :
    {z : proof | match item l (m - i) with
      | Some w -> (match after_first (watershed_entries k u p limit i l) (3Z * z.i) with index :: _ -> 0Z <= z.i && index = m | [] -> false) || (body_refused u w 0Z z.a z.b x.v' x.w' && gap_says k w (Line [ [ p ] ]) z.to_river x && when_near limit u z.to_river === None)
      | None -> true} @ real =
  let all = ghost_ (watershed_entries k u p limit i l) in
  ghost_ (watershed_entries_def k u p limit i l; item_def l (m - i));
  match l with
  | [] -> blank_proof
  | w :: rest ->
    let more = watershed_entries k u p limit (i + 1Z) rest in let z = shed_told k u p limit i w more x in
    if m = i then begin ghost_ (all_of all); { z with i = 0Z } end
    else begin
      let y = shed_listed k u p limit (i + 1Z) rest m x in
      let shown = is_shown k u limit p w in
      let j = if shown && 0Z <= y.i then y.i + 1Z else y.i in
      ghost_ (match all with a :: b :: c :: later -> if shown && 0Z <= y.i then skip3 a b c later (3Z * j) else () | _ -> ());
      { y with i = j }
    end

(* {1 The whole answer} *)

let (answer_told @ total) (q : {q : question | fault q = 0Z && Place_laws.all_filled q}) (which : numbers) (o : others @ ghost) : {z : proof | says q (answer q) which z o} @ real =
  let x = ghost_ o.any in let n = which.body_no in let m = which.shed_no in let f = which.other_no in
  ghost_ (fault_def q; answer_def q);
  match q with
  | Drainage d -> let z = drainage_place d.d_unit d.lines d.d_bodies n o in ghost_ (says_def q (answer q) which z o); z
  | Type d -> let z = type_place d d.t_bodies n f o in ghost_ (says_def q (answer q) which z o; listed_is d.rivers; listed_is d.canals; flag_is (not (is_absent d.rivers)); flag_is (not (is_absent d.canals))); z
  | Largest d -> let z = largest_place d d.l_bodies n o in ghost_ (says_def q (answer q) which z o); z
  | Corner d -> let z = corner_place d.c_unit d.parts d.c_bodies n o in ghost_ (says_def q (answer q) which z o); z
  | Water d -> ghost_ (is_empty_def d.maps); let z = water_told d o in ghost_ (says_def q (answer q) which z o); z
  | Years d ->
    let l = best_years d.score_by d.y_bodies in
    ghost_ (Best_laws.years_true d.score_by d.y_bodies; Best_laws.years_of d.score_by d.y_bodies n; Best_laws.shares_all_good d.y_bodies n; year_place l n);
    let b = Best_laws.layer_told d.layer l (ghost_ x.j') in
    let latest = (match item d.y_bodies n with Some s -> Best_laws.best_told d.score_by s (ghost_ x.j') | None -> 0Z) in
    let z = { blank_proof with i = b; root = latest } in ghost_ (says_def q (answer q) which z o); z
  | Watersheds d ->
    let u = d.s_unit in let k = scales u d.s_point.y in let root = scales_are u d.s_point.y in
    let row = (if 0Z <= n then shed_place k u d.s_point d.s_limit 0Z d.watersheds n x else { blank_proof with k }) in
    let any = shed_listed k u d.s_point d.s_limit 0Z d.watersheds m x in
    ghost_ (flag_is k.sure);
    let z = { row with k; root; i = any.i; to_river = any.to_river } in
    ghost_ (
      let l = watershed_entries k u d.s_point d.s_limit 0Z d.watersheds in
      ended_def n (after_first l (3Z * n)); is_empty_def (after_first l (3Z * n)); says_def q (answer q) which z o;
      (match after_first l (3Z * n) with
       | index :: why :: mm :: _ -> watershed_row_def d index why mm z x; (match item d.watersheds index with Some w -> shed_says_def k u d.s_point d.s_limit w why mm row x; shed_says_def k u d.s_point d.s_limit w why mm z x | None -> ())
       | _ -> ());
      match item d.watersheds m with Some w -> body_refused_def u w 0Z any.a any.b x.v' x.w'; body_refused_def u w 0Z z.a z.b x.v' x.w' | None -> ());
    z
