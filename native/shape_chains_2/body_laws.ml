(* The two statements of section 5 say the same, no second answer is right, and what each step hands to the next one is what it found. *)
open Bigint
open Land_spec
open In_places
open Handed
open Plain
open Villages_plain
open Body_spec
open Body_plain

(* {1 The outline that native/zones is given}  is that of the question: the numbers of the machine in between change nothing. *)

let (corner_same @ total) (c : {c : Area_spec.corner | is_place c}) : {u : unit | Villages_spec.back (corner_of c) === { In_zones.Outline_spec.x = c.Area_spec.x; y = c.Area_spec.y }} =
  let k = corner_of c in Villages_spec.back_def k; corner_of_def c; is_place_def c; in__def (-180_000_000_000_000_000Z) c.Area_spec.x 180_000_000_000_000_000Z; in__def (-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z;
  small_def c.Area_spec.x; small_def c.Area_spec.y
let rec (ring_same @ total) (r : {r : ring | ring_fits r}) : {u : unit | zone_ring r === Villages_spec.ring_back (ring_of r)} =
  ring_fits_def r; zone_ring_def r; ring_of_def r; Villages_spec.ring_back_def (ring_of r); match r with [] -> () | c :: s -> corner_same c; ring_same s
let rec (part_same @ total) (p : {p : part | part_fits p}) : {u : unit | zone_part p === Villages_spec.part_back (part_of p)} =
  part_fits_def p; zone_part_def p; part_of_def p; Villages_spec.part_back_def (part_of p); match p with [] -> () | r :: s -> ring_same r; part_same s
let rec (land_same @ total) (o : {o : outline | land_fits o}) : {u : unit | zone_land o === Villages_spec.land_back (land_of o)} =
  land_fits_def o; zone_land_def o; land_of_def o; Villages_spec.land_back_def (land_of o); match o with [] -> () | p :: s -> part_same p; land_same s

(* {1 The box around the corners}  is at most 2 degrees wide and high just when no corner is farther than that from another one. *)

let rec (box_and @ total) (b : In_zones.Outline_spec.box) (r : Form_spec.corner list) (l : Form_spec.corner list) :
    {u : unit | In_zones.Outline_spec.ring_box b (Villages_spec.ring_back (corners_in r l)) === In_zones.Outline_spec.ring_box (In_zones.Outline_spec.ring_box b (Villages_spec.ring_back r)) (Villages_spec.ring_back l)} =
  corners_in_def r l; Villages_spec.ring_back_def r; Villages_spec.ring_back_def (corners_in r l); In_zones.Outline_spec.ring_box_def b (Villages_spec.ring_back r); In_zones.Outline_spec.ring_box_def b (Villages_spec.ring_back (corners_in r l));
  match r with [] -> () | c :: s -> box_and (In_zones.Outline_spec.wider b (Villages_spec.back c)) s l
let rec (part_box_is @ total) (b : In_zones.Outline_spec.box) (p : Form_spec.corner list list) (l : Form_spec.corner list) :
    {u : unit | In_zones.Outline_spec.ring_box b (Villages_spec.ring_back (corners_in_part p l)) === In_zones.Outline_spec.ring_box (In_zones.Outline_spec.part_box b (Villages_spec.part_back p)) (Villages_spec.ring_back l)} =
  corners_in_part_def p l; Villages_spec.part_back_def p; In_zones.Outline_spec.part_box_def b (Villages_spec.part_back p);
  match p with [] -> () | r :: s -> box_and b r (corners_in_part s l); part_box_is (In_zones.Outline_spec.ring_box b (Villages_spec.ring_back r)) s l
let rec (land_box_is @ total) (b : In_zones.Outline_spec.box) (o : Form_spec.outline) :
    {u : unit | In_zones.Outline_spec.ring_box b (Villages_spec.ring_back (all_corners o)) === In_zones.Outline_spec.all_box b (Villages_spec.land_back o)} =
  all_corners_def o; Villages_spec.land_back_def o; In_zones.Outline_spec.all_box_def b (Villages_spec.land_back o);
  match o with
  | [] -> Villages_spec.ring_back_def []; In_zones.Outline_spec.ring_box_def b []
  | p :: s -> part_box_is b p (all_corners s); land_box_is (In_zones.Outline_spec.part_box b (Villages_spec.part_back p)) s

let[@def] at (axis : t) (c : Form_spec.corner) : t = if axis = 0Z then of_int c.Form_spec.x else of_int c.Form_spec.y
let[@def] rec has (axis : t) (v : t) (l : Form_spec.corner list) : bool = match l with [] -> false | c :: s -> at axis c = v || has axis v s
let[@def transparent] within (west : t) (east : t) (south : t) (north : t) (c : Form_spec.corner) : bool = west <= of_int c.Form_spec.x && of_int c.Form_spec.x <= east && south <= of_int c.Form_spec.y && of_int c.Form_spec.y <= north
let[@def] rec all_within (west : t) (east : t) (south : t) (north : t) (l : Form_spec.corner list) : bool = match l with [] -> true | c :: s -> within west east south north c && all_within west east south north s
type sides = { w : t; e : t; s : t; n : t }
let[@def] is_box (b : In_zones.Outline_spec.box) (k : sides) : bool = match b with In_zones.Outline_spec.Nothing -> false | In_zones.Outline_spec.Box (l, h) -> l.In_zones.Outline_spec.x = k.w && l.In_zones.Outline_spec.y = k.s && h.In_zones.Outline_spec.x = k.e && h.In_zones.Outline_spec.y = k.n
(* The box around the corners [l] and around the box [k]: it holds all of them, and each of its sides is a side of [k] or goes through a corner. *)
let rec (boxed @ total) (b : In_zones.Outline_spec.box) (k : {k : sides | is_box b k}) (l : Form_spec.corner list) :
    {r : sides | is_box (In_zones.Outline_spec.ring_box b (Villages_spec.ring_back l)) r && all_within r.w r.e r.s r.n l && r.w <= k.w && k.e <= r.e && r.s <= k.s && k.n <= r.n
       && (r.w = k.w || has 0Z r.w l) && (r.e = k.e || has 0Z r.e l) && (r.s = k.s || has 1Z r.s l) && (r.n = k.n || has 1Z r.n l)} =
  is_box_def b k; Villages_spec.ring_back_def l; In_zones.Outline_spec.ring_box_def b (Villages_spec.ring_back l);
  match l with
  | [] -> all_within_def k.w k.e k.s k.n l; k
  | c :: later ->
    let v = Villages_spec.back c in Villages_spec.back_def c; let d = In_zones.Outline_spec.wider b v in In_zones.Outline_spec.wider_def b v; let x = of_int c.Form_spec.x in let y = of_int c.Form_spec.y in
    let m = { w = (if x < k.w then x else k.w); e = (if k.e < x then x else k.e); s = (if y < k.s then y else k.s); n = (if k.n < y then y else k.n) } in is_box_def d m;
    let r = boxed d m later in all_within_def r.w r.e r.s r.n l; has_def 0Z r.w l; has_def 0Z r.e l; has_def 1Z r.s l; has_def 1Z r.n l; at_def 0Z c; at_def 1Z c; r

let rec (none_from @ total) (k : {k : sides | k.e - k.w <= 2_000_000_000_000_000Z && k.n - k.s <= 2_000_000_000_000_000Z}) (c : {c : Form_spec.corner | within k.w k.e k.s k.n c})
    (l : {l : Form_spec.corner list | all_within k.w k.e k.s k.n l}) : {u : unit | not (one_beyond c l)} =
  one_beyond_def c l; all_within_def k.w k.e k.s k.n l; match l with [] -> () | d :: s -> is_beyond_def c d; none_from k c s
let rec (none_beyond @ total) (k : {k : sides | k.e - k.w <= 2_000_000_000_000_000Z && k.n - k.s <= 2_000_000_000_000_000Z}) (m : {m : Form_spec.corner list | all_within k.w k.e k.s k.n m})
    (l : {l : Form_spec.corner list | all_within k.w k.e k.s k.n l}) : {u : unit | not (some_beyond m l)} =
  some_beyond_def m l; all_within_def k.w k.e k.s k.n m; match m with [] -> () | c :: s -> none_from k c l; none_beyond k s l
let rec (one_there @ total) (axis : {a : t | a = 0Z || a = 1Z}) (c : Form_spec.corner) (v : {v : t | at axis c + 2_000_000_000_000_000Z < v}) (l : {l : Form_spec.corner list | has axis v l}) : {u : unit | one_beyond c l} =
  one_beyond_def c l; has_def axis v l; at_def axis c; match l with [] -> () | d :: s -> at_def axis d; is_beyond_def c d; if at axis d = v then () else one_there axis c v s
let rec (some_there @ total) (axis : {a : t | a = 0Z || a = 1Z}) (w : t) (v : {v : t | w + 2_000_000_000_000_000Z < v}) (m : {m : Form_spec.corner list | has axis w m}) (l : {l : Form_spec.corner list | has axis v l}) : {u : unit | some_beyond m l} =
  some_beyond_def m l; has_def axis w m; match m with [] -> () | c :: s -> if at axis c = w then one_there axis c v l else some_there axis w v s l
let (narrow_is @ total) (o : Form_spec.outline) :
    {u : unit | (let l = all_corners o in some_beyond l l) === not (In_zones.Outline_spec.narrow 1_000_000_000_000_000Z (In_zones.Outline_spec.all_box In_zones.Outline_spec.Nothing (Villages_spec.land_back o)))} =
  let l = all_corners o in let b = In_zones.Outline_spec.ring_box In_zones.Outline_spec.Nothing (Villages_spec.ring_back l) in
  land_box_is In_zones.Outline_spec.Nothing o; In_zones.Outline_spec.narrow_def 1_000_000_000_000_000Z b; Villages_spec.ring_back_def l; In_zones.Outline_spec.ring_box_def In_zones.Outline_spec.Nothing (Villages_spec.ring_back l);
  match l with
  | [] -> some_beyond_def l l
  | c :: later ->
    let v = Villages_spec.back c in Villages_spec.back_def c; let d = In_zones.Outline_spec.wider In_zones.Outline_spec.Nothing v in In_zones.Outline_spec.wider_def In_zones.Outline_spec.Nothing v;
    let x = of_int c.Form_spec.x in let y = of_int c.Form_spec.y in let k = { w = x; e = x; s = y; n = y } in is_box_def d k;
    let r = boxed d k later in is_box_def b r; all_within_def r.w r.e r.s r.n l; has_def 0Z r.w l; has_def 0Z r.e l; has_def 1Z r.s l; has_def 1Z r.n l; at_def 0Z c; at_def 1Z c;
    if 2_000_000_000_000_000Z < r.e - r.w then some_there 0Z r.w r.e l l else if 2_000_000_000_000_000Z < r.n - r.s then some_there 1Z r.s r.n l l else none_beyond r l l

(* {1 The centre and the scales} *)

let (middle_is @ total) (o : {o : Form_spec.outline | 0Z < land_total 0Z o}) (axis : {k : t | 1Z <= k && k <= 2Z}) (v : t option) :
    {u : unit | near_to o axis v === (v === Some (middle o axis)) && (let c = In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z (In_zones.Outline_spec.of_outline (Villages_spec.land_back o)) in
       middle o axis = (if axis = 1Z then c.In_zones.Outline_spec.cx else c.In_zones.Outline_spec.cy))} =
  let s = In_zones.Outline_spec.of_outline (Villages_spec.land_back o) in Centre_laws.near_is o axis v; middle_def o axis; Centre_laws.land_is 0Z o; Centre_laws.land_is axis o; Centre_laws.sum_of_def 0Z s; Centre_laws.sum_of_def axis s;
  In_zones.Outline_spec.centre_of_def 1_000_000_000_000_000Z s

(* The number whose root is taken is not far from 1, so that the root is above 0. *)
let (shrink_large @ total) (y : t) : {u : unit | 1Z <= Real_spec.shrink y} =
  Real_spec.shrink_def y; Real_spec.one_def (); Real_spec.e_above_def (); Real_spec.e_below_def (); Real_spec.flat_def ();
  let c = Real_spec.cosine (Real_spec.angle y) in let q = c * c / Real_spec.one () in
  let _ : {u : unit | 0Z <= c * c} = () in let _ : {u : unit | 0Z <= q} = () in
  let v = Real_spec.e_above () * (Real_spec.one () - q) in let _ : {u : unit | v <= Real_spec.one () * Real_spec.e_above ()} = () in ()
let (one_root @ total) (n : t) (r : {r : t | 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)}) (q : {q : t | 0Z <= q && q * q <= n && n < (q + 1Z) * (q + 1Z)}) : {u : unit | r = q} =
  let below (i : {i : t | 0Z <= i}) (j : {j : t | i + 1Z <= j}) : {u : unit | (i + 1Z) * (i + 1Z) <= j * j} = () in if r < q then below r q else if q < r then below q r else ()
(* Both parts of a fraction can be taken 10^9 times. *)
let (billion_times @ total) (n : t) (d : {d : t | 0Z < d}) (v : t) : {u : unit | is_nearest n d v === (v = Real_spec.nearest (1_000_000_000Z * n) (1_000_000_000Z * d))} =
  let p = 1_000_000_000Z * n in let q = 1_000_000_000Z * d in Real_spec.nearest_def p q; Areas_laws.nearest_is p q v; is_nearest_def n d v; is_nearest_def p q v; let _ : {u : unit | v * q = 1_000_000_000Z * (v * d)} = () in ()
let (above_none @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (scales_are @ total) (y : t) (kx : t option) (ky : t option) : {u : unit | are_scales y kx ky === (let k = In_zones.Zone.scales y in kx === Some k.In_zones.Zone_spec.east && ky === Some k.In_zones.Zone_spec.north)} =
  are_scales_def y kx ky; let k = In_zones.Zone.scales y in In_zones.Zone_spec.scales_right_def y k; Real_spec.is_root_def y k.In_zones.Zone_spec.root; shrink_large y; Real_spec.one_def (); let n = Real_spec.shrink y * Real_spec.one () in
  let _ : {u : unit | 1Z <= n} = () in let r = In_zones.Zone.root_of n in whole_root_def n; one_root n r k.In_zones.Zone_spec.root; let _ : {u : unit | 0Z < r} = () in
  Real_spec.ten20_def (); Real_spec.e_below_def (); Real_spec.flat_def (); Real_spec.east_below_def r; Real_spec.north_below_def y r; Real_spec.scale_east_def y r; Real_spec.scale_north_def y r;
  let _ : {u : unit | 0Z < Real_spec.east_below r} = () in above_none (180Z * Real_spec.ten20 () * Real_spec.e_below ()) (Real_spec.shrink y); above_none (180Z * Real_spec.ten20 () * Real_spec.e_below () * Real_spec.shrink y) r;
  match kx, ky with Some a, Some b -> billion_times (Real_spec.east_above y) (Real_spec.east_below r) a; billion_times (Real_spec.north_above ()) (Real_spec.north_below y r) b | _ -> ()

let (scaled_is @ total) (o : {o : outline | land_fits o}) :
    {u : unit | match scales_of o with
     | None -> not (has_scales (land_of o))
     | Some k -> has_scales (land_of o) && 0Z < land_total 0Z (land_of o) && k.east = middle (land_of o) 1Z && k.north = middle (land_of o) 2Z
         && (let s = In_zones.Zone.scales k.north in k.kx = s.In_zones.Zone_spec.east && k.ky = s.In_zones.Zone_spec.north)} =
  let l = land_of o in let z = zone_land o in let s = In_zones.Outline_spec.of_outline z in scales_of_def o; has_scales_def l; land_same o; Centre_laws.land_is 0Z l; Centre_laws.sum_of_def 0Z s; narrow_is l;
  if land_total 0Z l <= 0Z then ()
  else begin
    middle_is l 1Z None; middle_is l 2Z None; In_zones.Outline_spec.centre_in_def (In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z s);
    outside_def (-180_000_000_000Z) (middle l 1Z) 180_000_000_000Z; outside_def (-60_000_000_000Z) (middle l 2Z) 60_000_000_000Z end

(* {1 The exact area}  compared with a whole number. *)

let (size_told @ total) (n : t) (d : {d : t | 0Z < d}) (s : t) : {u : unit | (n / d < s) === (n < s * d)} =
  let q = n / d in let _ : {u : unit | d * q <= n && n < d * q + d} = () in
  let products (i : t) (j : {j : t | i <= j}) : {u : unit | i * d <= j * d} = () in if q < s then products (q + 1Z) s else products s q
let (field_right @ total) (o : outline) : {u : unit | let f = field o in 0Z < f.In_shapes.Cell_spec.d} =
  let l = In_shapes.Cell_spec.cells_of (shape_land o) in field_def o; In_shapes.Area_laws.cells_good (shape_land o); let _ = In_shapes.Quick_area.sums_of In_shapes.Shape_spec.Odd None l in ()

(* {1 The pixels}  A body matters for them only by its scales, its margin and `take`. *)

let[@def transparent] same_margin (b : In_shapes.Map_spec.body) (e : In_shapes.Map_spec.body) : bool @ ghost = ghost_ (
  b.In_shapes.Map_spec.kx = e.In_shapes.Map_spec.kx && b.In_shapes.Map_spec.ky = e.In_shapes.Map_spec.ky && b.In_shapes.Map_spec.take === e.In_shapes.Map_spec.take && In_shapes.Map_spec.margin b = In_shapes.Map_spec.margin e)
let rec (row_alike @ total) (b : In_shapes.Map_spec.body) (e : {e : In_shapes.Map_spec.body | same_margin b e}) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) (r : t) (c : t) (l : t option list) (f : In_shapes.Map_spec.found) :
    {u : unit | In_shapes.Map_spec.row_found b o m r c l f === In_shapes.Map_spec.row_found e o m r c l f} =
  In_shapes.Map_spec.row_found_def b o m r c l f; In_shapes.Map_spec.row_found_def e o m r c l f; In_shapes.Map_spec.takes_def b o m r c; In_shapes.Map_spec.takes_def e o m r c; match l with [] -> () | _ :: s -> row_alike b e o m r (c + 1Z) s f
let rec (rows_alike @ total) (b : In_shapes.Map_spec.body) (e : {e : In_shapes.Map_spec.body | same_margin b e}) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) (r : t) (l : t option list list) :
    {u : unit | In_shapes.Map_spec.rows_found b o m r l === In_shapes.Map_spec.rows_found e o m r l} =
  In_shapes.Map_spec.rows_found_def b o m r l; In_shapes.Map_spec.rows_found_def e o m r l; match l with [] -> () | k :: s -> rows_alike b e o m (r + 1Z) s; row_alike b e o m r 0Z k (In_shapes.Map_spec.rows_found e o m (r + 1Z) s)
let (map_is @ total) (b : In_shapes.Map_spec.body) (e : {e : In_shapes.Map_spec.body | same_margin b e}) (o : In_shapes.Shape_spec.outline) (m : In_shapes.Map_spec.map) (best : t option) (taken : t option) (known : t option) :
    {u : unit | is_map e o m best taken known === (let f = In_shapes.Map_spec.map_found b o m in best === f.In_shapes.Map_spec.best && taken === Some f.In_shapes.Map_spec.taken && known === Some f.In_shapes.Map_spec.known)} =
  let l = m.In_shapes.Map_spec.rows in is_map_def e o m best taken known; In_shapes.Map_spec.map_found_def b o m; rows_alike b e o m 0Z l; In_shapes.Maps_laws.rows_agree e o m 0Z l;
  let v = In_shapes.Plain_maps.taken_values e o m 0Z l in is_value_def taken (In_shapes.Plain.amount v); is_value_def known (In_shapes.Plain.amount (In_shapes.Plain_maps.known_ones v))

(* {1 The answer} *)

let (good_word @ total) (p : pond) : {u : unit | body_words_bad p || p.touched = 0Z || p.touched = 1Z} = body_words_bad_def p; outside_def 0Z p.touched 1Z
let (body_is @ total) (p : {p : pond | land_fits p.land_ && not (body_words_bad p) && not (no_centre p)}) (a : t option list) : {u : unit | body_told p a === (a === body_answer p)} =
  let l = land_of p.land_ in let o = shape_land p.land_ in body_told_def p a; body_answer_def p; no_centre_def p; scaled_is p.land_; good_word p;
  match scales_of p.land_ with
  | None -> ()
  | Some k ->
    let f = field p.land_ in field_def p.land_; field_right p.land_; let size = whole_cm2 k.kx k.ky f in whole_cm2_def k.kx k.ky f; let b = asked_body p k size in asked_body_def p k size;
    let n = k.kx * k.ky * f.In_shapes.Cell_spec.n in let d = 100_000_000_000_000_000_000_000_000_000_000Z * f.In_shapes.Cell_spec.d in size_told n d p.small_; In_shapes.Map_spec.margin_def b;
    let g = if n < p.small_ * d then p.grow else 0Z in let e = with_margin p k.kx k.ky g in with_margin_def p k.kx k.ky g; In_shapes.Map_spec.margin_def e;
    let r = In_shapes.Map_spec.map_found b o p.order in let s = In_shapes.Map_spec.map_found b o p.catchment in In_shapes.Cell_spec.in_cm2_def k.kx k.ky f; let area = In_shapes.Cell_spec.in_cm2 k.kx k.ky f in
    let last = [ Some area; Some (In_shapes.Map_spec.margin b); Some k.east; Some k.north; Some k.kx; Some k.ky ] in found_out_def s last; found_out_def r (found_out s last);
    match a with
    | best :: taken :: known :: best' :: taken' :: known' :: a5 :: a6 :: east :: north :: kx :: ky :: [] ->
      middle_is l 1Z east; middle_is l 2Z north; scales_are (middle l 2Z) kx ky; map_is b e o p.order best taken known; map_is b e o p.catchment best' taken' known';
      (match a5 with None -> () | Some v -> Areas_laws.nearest_is n d v)
    | _ -> ()

(* {1 Refusals} *)

let rec (long_is @ total) (r : t option list) : {u : unit | long r = many r} = long_def r; many_def r; match r with [] -> () | _ :: s -> long_is s
let rec (pixels_are @ total) (l : t option list list) : {u : unit | all_pixels l = pixels l} = all_pixels_def l; pixels_def l; match l with [] -> () | r :: s -> long_is r; pixels_are s
let rec (ragged_is @ total) (l : t option list list) (n : t) : {u : unit | is_ragged l === not (is_even l) && all_long n l === (is_even l && (match l with [] -> true | r :: _ -> many r = n))} =
  is_ragged_def l; is_even_def l; all_long_def n l; match l with [] -> () | r :: s -> ragged_is s (many r); is_ragged_def s; long_is r; (match s with [] -> all_long_def (many r) s | q :: _ -> long_is q)
let rec (row_far_is @ total) (r : t option list) : {u : unit | row_fits r === not (value_far r)} =
  row_fits_def r; value_far_def r; match r with [] -> () | v :: s -> row_far_is s; (match v with None -> () | Some v -> Land_laws.range_is (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)
let rec (rows_far_is @ total) (l : t option list list) : {u : unit | rows_fit l === not (some_value_far l)} = rows_fit_def l; some_value_far_def l; match l with [] -> () | r :: s -> rows_far_is s; row_far_is r
let (map_far_is @ total) (m : In_shapes.Map_spec.map) : {u : unit | map_fits m === not (map_far m)} =
  map_fits_def m; map_far_def m; rows_far_is m.In_shapes.Map_spec.rows; Land_laws.far_is { Area_spec.x = m.In_shapes.Map_spec.x0; y = m.In_shapes.Map_spec.y0 };
  Land_laws.range_is 1Z m.In_shapes.Map_spec.dx 1_000_000_000_000_000Z; Land_laws.range_is 1Z m.In_shapes.Map_spec.dy 1_000_000_000_000_000Z
let (body_refusal_is @ total) (p : pond) :
    {u : unit | body_refusal p === (if body_words_bad p then 11Z else if body_too_much p then 12Z else if body_out_of_range p then 13Z else if no_centre p then 14Z else 0Z)
       && (not (body_refusal p = 0Z) || (land_fits p.land_ && not (body_words_bad p) && not (no_centre p)))} =
  body_refusal_def p; body_words_bad_def p; body_too_much_def p; body_out_of_range_def p; no_centre_def p; Land_laws.range_is 0Z p.grow 1_000_000Z; Land_laws.range_is 0Z p.small_ 100_000_000_000_000_000Z; Land_laws.range_is 0Z p.touched 1Z;
  Land_laws.land_things p.land_; Land_laws.land_is p.land_; let m = p.order.In_shapes.Map_spec.rows in let n = p.catchment.In_shapes.Map_spec.rows in pixels_are m; pixels_are n; ragged_is m 0Z; ragged_is n 0Z; map_far_is p.order; map_far_is p.catchment;
  if land_fits p.land_ then scaled_is p.land_ else ()
