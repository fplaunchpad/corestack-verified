(* The two statements of section 3 say the same, no second answer is right, and the bounds of pi never leave two. *)
open Bigint
open Land_spec
open In_places
open Handed
open Plain
open Villages_plain
open Round_spec
open Round_plain

(* {1 The length of all edges} *)

let (edge_is @ total) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : {u : unit | edge_length kx ky a b = length_between kx ky a b} =
  edge_length_def kx ky a b; length_between_def kx ky a b; point_of_def a; point_of_def b
let rec (way_is @ total) (kx : t) (ky : t) (first : Area_spec.corner) (a : Area_spec.corner) (l : ring) : {u : unit | way_round kx ky first a l = lengths_between kx ky (a :: l) (following first (a :: l))} =
  let r = a :: l in let f = following first r in way_round_def kx ky first a l; following_def first r; lengths_between_def kx ky r f;
  match l with [] -> edge_is kx ky a first; lengths_between_def kx ky [] [] | b :: s -> edge_is kx ky a b; way_is kx ky first b s
let (ring_is @ total) (kx : t) (ky : t) (r : ring) : {u : unit | ring_length kx ky r = length_around kx ky r} =
  ring_length_def kx ky r; length_around_def kx ky r; match r with [] -> () | a :: l -> way_is kx ky a a l
let rec (rings_are @ total) (kx : t) (ky : t) (p : part) : {u : unit | part_length kx ky p = length_of_rings kx ky p} =
  part_length_def kx ky p; length_of_rings_def kx ky p; match p with [] -> () | r :: s -> ring_is kx ky r; rings_are kx ky s
let rec (parts_are @ total) (kx : t) (ky : t) (o : outline) : {u : unit | land_length kx ky o = length_of_parts kx ky o} =
  land_length_def kx ky o; length_of_parts_def kx ky o; match o with [] -> () | p :: s -> rings_are kx ky p; parts_are kx ky s

(* {1 The scales are at most 120,000,000}  The cosine that native/zones works out is from 0 to 1. *)

let (between @ total) (x : {x : t | 0Z <= x && x <= 1_200_000_000_000_000_000_000_000_000_000_000_000Z}) (y : {y : t | 0Z <= y && y <= 1_000_000_000_000_000_000_000_000_000_000_000_000Z}) (k : {k : t | 2Z <= k}) :
    {u : unit | let r = Real_spec.bracket k x y in 0Z <= r && r <= 1_000_000_000_000_000_000_000_000_000_000_000_000Z} =
  Real_spec.bracket_def k x y; Real_spec.one_def (); let o = 1_000_000_000_000_000_000_000_000_000_000_000_000Z in
  let _ : {u : unit | 0Z <= x * y && x * y <= 1_200_000_000_000_000_000_000_000_000_000_000_000Z * o} = () in
  let _ : {u : unit | 2Z * o <= k * o} = () in let q = x * y / (k * o) in let _ : {u : unit | 0Z <= q && q * (k * o) <= x * y} = () in
  if 1Z <= q then (let _ : {u : unit | q * (2Z * o) <= q * (k * o)} = () in ()) else ()
let (cosine_in @ total) (v : {v : t | -1_050_000_000_000_000_000_000_000_000_000_000_000Z <= v && v <= 1_050_000_000_000_000_000_000_000_000_000_000_000Z}) :
    {u : unit | let c = Real_spec.cosine v in 0Z <= c && c <= 1_000_000_000_000_000_000_000_000_000_000_000_000Z} =
  Real_spec.cosine_def v; Real_spec.one_def (); let one = 1_000_000_000_000_000_000_000_000_000_000_000_000Z in
  let _ : {u : unit | 0Z <= v * v && v * v <= 1_050_000_000_000_000_000_000_000_000_000_000_000Z * 1_050_000_000_000_000_000_000_000_000_000_000_000Z} = () in
  let x = v * v / one in let _ : {u : unit | 0Z <= x && x <= 1_200_000_000_000_000_000_000_000_000_000_000_000Z} = () in
  between x one 650Z; let y = Real_spec.bracket 650Z x one in between x y 552Z; let y = Real_spec.bracket 552Z x y in between x y 462Z; let y = Real_spec.bracket 462Z x y in between x y 380Z;
  let y = Real_spec.bracket 380Z x y in between x y 306Z; let y = Real_spec.bracket 306Z x y in between x y 240Z; let y = Real_spec.bracket 240Z x y in between x y 182Z; let y = Real_spec.bracket 182Z x y in between x y 132Z;
  let y = Real_spec.bracket 132Z x y in between x y 90Z; let y = Real_spec.bracket 90Z x y in between x y 56Z; let y = Real_spec.bracket 56Z x y in between x y 30Z; let y = Real_spec.bracket 30Z x y in between x y 12Z;
  let y = Real_spec.bracket 12Z x y in between x y 2Z
let (angle_in @ total) (y : {y : t | -60_000_000_000Z <= y && y <= 60_000_000_000Z}) :
    {u : unit | let v = Real_spec.angle y in -1_050_000_000_000_000_000_000_000_000_000_000_000Z <= v && v <= 1_050_000_000_000_000_000_000_000_000_000_000_000Z} =
  Real_spec.angle_def y; Real_spec.pi20_def (); Real_spec.one_def (); Real_spec.ten20_def ()
let (shrink_in @ total) (y : t) : {u : unit | 990_000_000_000_000_000_000_000_000_000_000_000Z <= Real_spec.shrink y} =
  Real_spec.shrink_def y; Real_spec.one_def (); Real_spec.e_above_def (); Real_spec.e_below_def (); Real_spec.flat_def ();
  let c = Real_spec.cosine (Real_spec.angle y) in let q = c * c / Real_spec.one () in let _ : {u : unit | 0Z <= c * c} = () in let _ : {u : unit | 0Z <= q} = () in
  let v = Real_spec.e_above () * (Real_spec.one () - q) in let _ : {u : unit | v <= Real_spec.one () * Real_spec.e_above ()} = () in ()
(* A fraction that is at most [m] has a nearest number that is at most [m]. *)
let (near_most @ total) (n : t) (d : {d : t | 0Z < d}) (m : {m : t | 0Z <= n && n <= m * d}) : {u : unit | let r = Real_spec.nearest n d in 0Z <= r && r <= m} =
  Real_spec.nearest_def n d; let r = (2Z * n + d) / (2Z * d) in let _ : {u : unit | r * (2Z * d) <= 2Z * n + d} = () in
  if m + 1Z <= r then (let _ : {u : unit | (m + 1Z) * (2Z * d) <= r * (2Z * d)} = () in ()) else ()
let (root_large @ total) (y : t) (r : {r : t | Real_spec.is_root y r}) : {u : unit | 990_000_000_000_000_000_000_000_000_000_000_000Z <= r} =
  Real_spec.is_root_def y r; shrink_in y; Real_spec.one_def (); let m = 990_000_000_000_000_000_000_000_000_000_000_000Z in
  if r < m then (let _ : {u : unit | (r + 1Z) * (r + 1Z) <= m * m} = () in ()) else ()
let (scales_most @ total) (y : {y : t | -60_000_000_000Z <= y && y <= 60_000_000_000Z}) :
    {u : unit | let k = In_zones.Zone.scales y in let e = k.In_zones.Zone_spec.east in let n = k.In_zones.Zone_spec.north in 0Z <= e && e <= 120_000_000Z && 0Z <= n && n <= 120_000_000Z} =
  let k = In_zones.Zone.scales y in let r = k.In_zones.Zone_spec.root in In_zones.Zone_spec.scales_right_def y k; root_large y r; shrink_in y; angle_in y; cosine_in (Real_spec.angle y);
  let m = 990_000_000_000_000_000_000_000_000_000_000_000Z in let c = Real_spec.cosine (Real_spec.angle y) in let s = Real_spec.shrink y in
  Real_spec.pi20_def (); Real_spec.one_def (); Real_spec.ten20_def (); Real_spec.axis_def (); Real_spec.e_above_def (); Real_spec.e_below_def (); Real_spec.flat_def ();
  Real_spec.scale_east_def y r; Real_spec.scale_north_def y r; Real_spec.east_above_def y; Real_spec.east_below_def r; Real_spec.north_above_def (); Real_spec.north_below_def y r;
  near_most (1_000_000_000Z * Real_spec.east_above y) (1_000_000_000Z * Real_spec.east_below r) 120_000_000Z;
  let _ : {u : unit | m * m <= s * r} = () in let b = 180Z * Real_spec.ten20 () * Real_spec.e_below () in let _ : {u : unit | b * (m * m) <= b * (s * r)} = () in
  let _ : {u : unit | Real_spec.north_below y r = b * (s * r)} = () in ignore (c : t);
  near_most (1_000_000_000Z * Real_spec.north_above ()) (1_000_000_000Z * Real_spec.north_below y r) 120_000_000Z

(* {1 No edge is long}  All corners are in the box that native/zones puts around them, and it is at most 2 degrees wide and high. *)

let[@def] in_box (b : In_zones.Outline_spec.box) (c : Area_spec.corner) : bool =
  match b with In_zones.Outline_spec.Nothing -> false
  | In_zones.Outline_spec.Box (l, h) -> l.In_zones.Outline_spec.x <= c.Area_spec.x && c.Area_spec.x <= h.In_zones.Outline_spec.x && l.In_zones.Outline_spec.y <= c.Area_spec.y && c.Area_spec.y <= h.In_zones.Outline_spec.y
let[@def] rec ring_boxed (b : In_zones.Outline_spec.box) (r : ring) : bool = match r with [] -> true | c :: s -> in_box b c && ring_boxed b s
let[@def] rec part_boxed (b : In_zones.Outline_spec.box) (p : part) : bool = match p with [] -> true | r :: s -> ring_boxed b r && part_boxed b s
let[@def] rec land_boxed (b : In_zones.Outline_spec.box) (o : outline) : bool = match o with [] -> true | p :: s -> part_boxed b p && land_boxed b s
let[@def] grows (b : In_zones.Outline_spec.box) (d : In_zones.Outline_spec.box) : bool =
  match b with In_zones.Outline_spec.Nothing -> true
  | In_zones.Outline_spec.Box (l, h) ->
    (match d with In_zones.Outline_spec.Nothing -> false
     | In_zones.Outline_spec.Box (m, i) ->
       m.In_zones.Outline_spec.x <= l.In_zones.Outline_spec.x && m.In_zones.Outline_spec.y <= l.In_zones.Outline_spec.y && h.In_zones.Outline_spec.x <= i.In_zones.Outline_spec.x && h.In_zones.Outline_spec.y <= i.In_zones.Outline_spec.y)
let (corner_stays @ total) (b : In_zones.Outline_spec.box) (d : {d : In_zones.Outline_spec.box | grows b d}) (c : {c : Area_spec.corner | in_box b c}) : {u : unit | in_box d c} = grows_def b d; in_box_def b c; in_box_def d c
let rec (ring_stays @ total) (b : In_zones.Outline_spec.box) (d : {d : In_zones.Outline_spec.box | grows b d}) (r : {r : ring | ring_boxed b r}) : {u : unit | ring_boxed d r} =
  ring_boxed_def b r; ring_boxed_def d r; match r with [] -> () | c :: s -> corner_stays b d c; ring_stays b d s
let rec (part_stays @ total) (b : In_zones.Outline_spec.box) (d : {d : In_zones.Outline_spec.box | grows b d}) (p : {p : part | part_boxed b p}) : {u : unit | part_boxed d p} =
  part_boxed_def b p; part_boxed_def d p; match p with [] -> () | r :: s -> ring_stays b d r; part_stays b d s
let (grows_on @ total) (a : In_zones.Outline_spec.box) (b : {b : In_zones.Outline_spec.box | grows a b}) (c : {c : In_zones.Outline_spec.box | grows b c}) : {u : unit | grows a c} = grows_def a b; grows_def b c; grows_def a c
let rec (ring_in_its_box @ total) (b : In_zones.Outline_spec.box) (r : ring) : {u : unit | let d = In_zones.Outline_spec.ring_box b (Body_spec.zone_ring r) in grows b d && ring_boxed d r} =
  Body_spec.zone_ring_def r; let d = In_zones.Outline_spec.ring_box b (Body_spec.zone_ring r) in In_zones.Outline_spec.ring_box_def b (Body_spec.zone_ring r); ring_boxed_def d r;
  match r with
  | [] -> grows_def b b
  | c :: s ->
    let k = { In_zones.Outline_spec.x = c.Area_spec.x; y = c.Area_spec.y } in let w = In_zones.Outline_spec.wider b k in In_zones.Outline_spec.wider_def b k; grows_def b w; in_box_def w c;
    ring_in_its_box w s; grows_on b w d; corner_stays w d c
let rec (part_in_its_box @ total) (b : In_zones.Outline_spec.box) (p : part) : {u : unit | let d = In_zones.Outline_spec.part_box b (Body_spec.zone_part p) in grows b d && part_boxed d p} =
  Body_spec.zone_part_def p; let d = In_zones.Outline_spec.part_box b (Body_spec.zone_part p) in In_zones.Outline_spec.part_box_def b (Body_spec.zone_part p); part_boxed_def d p;
  match p with [] -> grows_def b b | r :: s -> let w = In_zones.Outline_spec.ring_box b (Body_spec.zone_ring r) in ring_in_its_box b r; part_in_its_box w s; grows_on b w d; ring_stays w d r
let rec (land_in_its_box @ total) (b : In_zones.Outline_spec.box) (o : outline) : {u : unit | let d = In_zones.Outline_spec.all_box b (Body_spec.zone_land o) in grows b d && land_boxed d o} =
  Body_spec.zone_land_def o; let d = In_zones.Outline_spec.all_box b (Body_spec.zone_land o) in In_zones.Outline_spec.all_box_def b (Body_spec.zone_land o); land_boxed_def d o;
  match o with [] -> grows_def b b | p :: s -> let w = In_zones.Outline_spec.part_box b (Body_spec.zone_part p) in part_in_its_box b p; land_in_its_box w s; grows_on b w d; part_stays w d p

(* An edge in such a box is at most 400,000,000,000 thousandths of a mm long. *)
let[@def transparent] scale (k : t) : bool = 0Z <= k && k <= 120_000_000Z
let[@def transparent] narrow_box (b : In_zones.Outline_spec.box) : bool = In_zones.Outline_spec.narrow 1_000_000_000_000_000Z b
let (square_most @ total) (e : t) (m : {m : t | -m <= e && e <= m}) : {u : unit | 0Z <= e * e && e * e <= m * m} = ()
let (product_most @ total) (d : {d : t | -2_000_000_000_000_000Z <= d && d <= 2_000_000_000_000_000Z}) (k : {k : t | scale k}) :
    {u : unit | -240_000_000_000_000_000_000_000Z <= d * k && d * k <= 240_000_000_000_000_000_000_000Z} = ()
let (edge_most @ total) (kx : {k : t | scale k}) (ky : {k : t | scale k}) (b : {b : In_zones.Outline_spec.box | narrow_box b}) (p : {c : Area_spec.corner | in_box b c}) (q : {c : Area_spec.corner | in_box b c}) :
    {u : unit | let l = edge_length kx ky p q in 0Z <= l && l <= 400_000_000_000Z} =
  in_box_def b p; in_box_def b q; In_zones.Outline_spec.narrow_def 1_000_000_000_000_000Z b; edge_length_def kx ky p q; point_of_def p; point_of_def q; In_streams.Stream_spec.length_of_def kx ky (point_of p) (point_of q);
  let e = (q.Area_spec.x - p.Area_spec.x) * kx in let n = (q.Area_spec.y - p.Area_spec.y) * ky in product_most (q.Area_spec.x - p.Area_spec.x) kx; product_most (q.Area_spec.y - p.Area_spec.y) ky;
  let m = 240_000_000_000_000_000_000_000Z in square_most e m; square_most n m; let s = 4Z * (e * e + n * n) in In_streams.Stream_laws.root_is s; let r = In_streams.Stream_spec.root s in
  let h = 720_000_000_000_000_000_000_000Z in if h < r then square_most h r else ()
let rec (way_most @ total) (kx : {k : t | scale k}) (ky : {k : t | scale k}) (b : {b : In_zones.Outline_spec.box | narrow_box b}) (first : {c : Area_spec.corner | in_box b c}) (a : {c : Area_spec.corner | in_box b c}) (l : {r : ring | ring_boxed b r}) :
    {u : unit | let w = way_round kx ky first a l in 0Z <= w && w <= 400_000_000_000Z * (1Z + many l)} =
  way_round_def kx ky first a l; ring_boxed_def b l; many_def l; match l with [] -> edge_most kx ky b a first | c :: s -> edge_most kx ky b a c; way_most kx ky b first c s
let rec (part_most @ total) (kx : {k : t | scale k}) (ky : {k : t | scale k}) (b : {b : In_zones.Outline_spec.box | narrow_box b}) (p : {p : part | part_boxed b p}) :
    {u : unit | let w = part_length kx ky p in 0Z <= w && w <= 400_000_000_000Z * part_size p} =
  part_length_def kx ky p; part_boxed_def b p; part_size_def p;
  match p with [] -> () | r :: s -> part_most kx ky b s; ring_length_def kx ky r; ring_boxed_def b r; many_def r; Land_laws.many_up r; (match r with [] -> () | a :: l -> way_most kx ky b a a l)
let rec (land_most @ total) (kx : {k : t | scale k}) (ky : {k : t | scale k}) (b : {b : In_zones.Outline_spec.box | narrow_box b}) (o : {o : outline | land_boxed b o}) :
    {u : unit | let w = land_length kx ky o in 0Z <= w && w <= 400_000_000_000Z * land_size o} =
  land_length_def kx ky o; land_boxed_def b o; land_size_def o; match o with [] -> () | p :: s -> part_most kx ky b p; land_most kx ky b s

(* {1 The bounds of pi are near enough}  A fraction u / v that is between them has a [v] of more than 9 * 10^42: the first of the two fractions below is under both bounds, the
   second above both, and they are neighbours, so that every fraction between them has a [v] of at least the sum of the two. Here u is 100 P^2, at most 2 * 10^41, whatever the
   area is, and v is less than a third of u. *)

let (neighbours @ total) (u : t) (v : t) :
    {x : unit | v = 228_202_182_891_085_034_903_619_974_895_950_891_885_862Z * (9_585_900_841_534_077_742_735_124_664_070_189_834_305_857Z * u - 30_114_995_661_803_675_386_617_653_966_022_641_181_247_017Z * v)
                  + 9_585_900_841_534_077_742_735_124_664_070_189_834_305_857Z * (716_918_301_303_787_149_323_038_550_270_812_273_699_415Z * v - 228_202_182_891_085_034_903_619_974_895_950_891_885_862Z * u)} = ()
let[@def transparent] small_u (u : t) : bool = 0Z <= u && u <= 200_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let (near @ total) (u : {u : t | small_u u}) (v : {v : t | 0Z <= v && v * 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z
    <= u * 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z}) :
    {x : unit | v * 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_281Z
      <= u * 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z} = neighbours u v

(* {1 The largest number} *)

(* [fits] and the two conditions as those of u = 100 P^2 and v = (2 k - 1)^2 A 10^6. *)
let[@def transparent] v_of (a : t) (k : t) : t = (2Z * k - 1Z) * (2Z * k - 1Z) * a * 1_000_000Z
let (parts_same @ total) (p : t) (a : t) (k : t) :
    {x : unit | let v = v_of a k in let u = 100Z * (p * p) in
      fits p a k === (v * (pi_low () + 1Z) <= u * pi_unit ()) && surely_fits p a k === (v * (pi_low () + 1Z) <= u * pi_unit ()) && surely_not p a k === (u * pi_unit () < v * pi_low ())} =
  fits_def p a k; surely_fits_def p a k; surely_not_def p a k; pi_below_def (); ten85_def (); pi_low_def (); pi_unit_def (); squared_def (2Z * k - 1Z); squared_def p
let (squares @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) : {u : unit | x * x <= y * y && 0Z <= x * x} = ()
let (times @ total) (x : t) (y : {y : t | x <= y}) (a : {a : t | 0Z <= a}) : {u : unit | x * a <= y * a} = ()
let[@def transparent] length_ (p : t) : bool = 0Z <= p && p <= 40_000_000_000_000_000_000Z
let (u_small @ total) (p : {p : t | length_ p}) : {u : unit | small_u (100Z * (p * p))} = squares p 40_000_000_000_000_000_000Z
let (fits_is @ total) (p : {p : t | length_ p}) (a : {a : t | 1Z <= a}) (k : {k : t | 1Z <= k}) :
    {u : unit | fits p a k === surely_fits p a k && not (fits p a k) === surely_not p a k && (k < 144_115_188_075_855_872Z || not (fits p a k))} =
  parts_same p a k; u_small p; let x = 2Z * k - 1Z in let v = v_of a k in let u = 100Z * (p * p) in squares 1Z x; times 1Z a (x * x); let _ : {w : unit | 1_000_000Z * (x * x) <= v} = () in pi_low_def (); pi_unit_def ();
  let _ : {w : unit | v * pi_low () <= v * (pi_low () + 1Z)} = () in (if v * pi_low () <= u * pi_unit () then near u v else ()); if 144_115_188_075_855_872Z <= k then squares 288_230_376_151_711_743Z x else ()
(* What fits, for a smaller number too. *)
let (fits_down @ total) (p : t) (a : {a : t | 0Z <= a}) (k : {k : t | 1Z <= k}) (n : {n : t | k <= n && fits p a n}) : {u : unit | fits p a k} =
  parts_same p a k; parts_same p a n; pi_low_def (); let x = 2Z * k - 1Z in let y = 2Z * n - 1Z in squares x y; times (x * x) (y * y) a; let _ : {u : unit | v_of a k <= v_of a n} = () in times (v_of a k) (v_of a n) (pi_low () + 1Z)
let[@def] rec twice (n : t) : t = if n <= 0Z then 1Z else 2Z * twice (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (twice_up @ total) (n : t) : {u : unit | 1Z <= twice n} = twice_def n; if n <= 0Z then () else twice_up (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (climb_told @ total) (p : t) (a : t) (k : {k : t | 0Z <= k && (k = 0Z || fits p a k)}) (n : {n : t | 0Z <= n && not (fits p a (k + twice n))}) :
    {u : unit | let r = climb p a k (if n = 0Z then 0Z else twice (n - 1Z)) in 0Z <= r && (r = 0Z || fits p a r) && not (fits p a (r + 1Z))} =
  twice_def n; twice_up n;
  if n = 0Z then climb_def p a k 0Z
  else begin
    let s = twice (n - 1Z) in twice_def (n - 1Z); twice_up (n - 1Z); climb_def p a k s; (if n = 1Z then () else twice_up (n - 2Z));
    let half : {h : t | h = s / 2Z && h = (if n - 1Z = 0Z then 0Z else twice (n - 2Z))} = s / 2Z in ignore (half : t);
    climb_told p a (if fits p a (k + s) then k + s else k) (n - 1Z)
  end
[@@decreases n]
let rec (twice_sum @ total) (m : {m : t | 0Z <= m}) (n : {n : t | 0Z <= n}) : {u : unit | twice (m + n) = twice m * twice n} =
  twice_def m; twice_def (m + n); if m = 0Z then () else twice_sum (m - 1Z) n
[@@decreases m]
let (twice_57 @ total) (u : unit) : {u : unit | twice 57Z = 144_115_188_075_855_872Z && twice 56Z = 72_057_594_037_927_936Z} =
  twice_def 0Z; twice_def 1Z; twice_def 2Z; twice_def 3Z; twice_def 4Z; twice_def 5Z; twice_def 6Z; twice_def 7Z; twice_sum 7Z 7Z; twice_sum 14Z 14Z; twice_sum 28Z 28Z; twice_def 57Z
let (compact_told @ total) (p : {p : t | length_ p}) (a : {a : t | 1Z <= a}) : {u : unit | is_compactness p a (compactness p a)} =
  let k = compactness p a in compactness_def p a; twice_57 (); fits_is p a 144_115_188_075_855_872Z; climb_told p a 0Z 57Z; is_compactness_def p a k; fits_is p a (k + 1Z); if k = 0Z then () else fits_is p a k
let (compact_one @ total) (p : {p : t | length_ p}) (a : {a : t | 1Z <= a}) (j : {j : t | is_compactness p a j}) (k : {k : t | is_compactness p a k}) : {u : unit | j = k} =
  is_compactness_def p a j; is_compactness_def p a k; fits_is p a (j + 1Z); fits_is p a (k + 1Z); (if j = 0Z then () else fits_is p a j); (if k = 0Z then () else fits_is p a k);
  if j < k then fits_down p a (j + 1Z) k else if k < j then fits_down p a (k + 1Z) j else ()
(* The words for which lean/ proves what they say of pi. *)
let (round_is @ total) (p : t) (a : t) (k : t) : {u : unit | is_compactness p a k === Pi_spec.is_round p a k && pi_below () = Pi_spec.pi_low () && pi_below () + 1Z = Pi_spec.pi_high () && ten85 () = Pi_spec.pi_unit ()} =
  is_compactness_def p a k; Pi_spec.is_round_def p a k; pi_below_def (); ten85_def (); Pi_spec.pi_low_def (); Pi_spec.pi_high_def (); Pi_spec.pi_unit_def (); surely_fits_def p a k; surely_not_def p a (k + 1Z); squared_def (2Z * k - 1Z); squared_def (2Z * (k + 1Z) - 1Z); squared_def p
let (cell_said @ total) (p : {p : t | length_ p}) (a : t option) (k : t option) (r : t) : {u : unit | is_compact p a k r === (let c = compact_cell p a in k === c.Cell_spec.v && r = c.Cell_spec.why)} =
  is_compact_def p a k r; compact_cell_def p a; no_value_def k; Cell_spec.missing_def 4Z; Cell_spec.missing_def 5Z;
  match a with None -> () | Some a -> if a < 1Z then () else begin Cell_spec.known_def (compactness p a); compact_told p a; match k with None -> () | Some k -> if is_compactness p a k then compact_one p a k (compactness p a) else () end

(* {1 The answer} *)

let (length_small @ total) (o : {o : outline | land_size o <= 100_000_000Z}) : {u : unit | match Body_spec.scales_of o with None -> true | Some k -> length_ (land_length k.Body_spec.kx k.Body_spec.ky o)} =
  let l = Body_spec.zone_land o in let s = In_zones.Outline_spec.of_outline l in Body_spec.scales_of_def o; let c = In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z s in In_zones.Outline_spec.centre_in_def c;
  match Body_spec.scales_of o with
  | None -> ()
  | Some k -> scales_most c.In_zones.Outline_spec.cy; let b = In_zones.Outline_spec.all_box In_zones.Outline_spec.Nothing l in land_in_its_box In_zones.Outline_spec.Nothing o; land_most k.Body_spec.kx k.Body_spec.ky b o
let (area_said @ total) (q : {q : basin | not (basin_words_bad q)}) (v : t option) : {u : unit | is_area_of q v === (v === area_used q)} =
  is_area_of_def q v; area_used_def q; basin_words_bad_def q; outside_def 0Z q.area 1Z; drawn_cm2_def q.rim; let f = Areas_plain.ground q.rim in Areas_laws.ground_is q.rim; Areas_spec.nearest_def f;
  match v with None -> () | Some v -> Areas_laws.nearest_is f.Area_spec.n f.Area_spec.d v
let (basin_is @ total) (q : {q : basin | land_fits q.rim && land_size q.rim <= 100_000_000Z && not (basin_words_bad q) && not (without_scales q)}) (a : t option list) : {u : unit | basin_told q a === (a === basin_answer q)} =
  let l = land_of q.rim in basin_told_def q a; basin_answer_def q; without_scales_def q; Body_laws.scaled_is q.rim; length_small q.rim;
  match Body_spec.scales_of q.rim with
  | None -> ()
  | Some s ->
    let p = land_length s.Body_spec.kx s.Body_spec.ky q.rim in let c = compact_cell p (area_used q) in parts_are s.Body_spec.kx s.Body_spec.ky q.rim; Cell_spec.nearest_def p 1_000Z;
    Cell_spec.put_def c [ Some (Cell_spec.nearest p 1_000Z); area_used q; Some s.Body_spec.east; Some s.Body_spec.north; Some s.Body_spec.kx; Some s.Body_spec.ky ];
    match a with
    | k :: Some reason :: Some mm :: area :: east :: north :: Some kx :: Some ky :: [] ->
      Body_laws.middle_is l 1Z east; Body_laws.middle_is l 2Z north; Body_laws.scales_are (Body_plain.middle l 2Z) (Some kx) (Some ky); Areas_laws.nearest_is p 1_000Z mm; area_said q area; cell_said p area k reason
    | _ -> ()

(* {1 Refusals} *)

let (basin_refusal_is @ total) (q : basin) :
    {u : unit | basin_refusal q = (if basin_words_bad q then 11Z else if basin_too_much q then 12Z else if basin_out_of_range q then 13Z else if without_scales q then 14Z else 0Z)
       && (basin_refusal q <> 0Z || land_fits q.rim && land_size q.rim <= 100_000_000Z && not (basin_words_bad q) && not (without_scales q))} =
  basin_refusal_def q; basin_words_bad_def q; basin_too_much_def q; basin_out_of_range_def q; without_scales_def q; stored_fits_def q.stored; Land_laws.range_is 0Z q.area 1Z; Land_laws.land_things q.rim; Land_laws.land_is q.rim;
  (match q.stored with None -> () | Some v -> Land_laws.range_is 0Z v 100_000_000_000_000Z); if land_fits q.rim then Body_laws.scaled_is q.rim else ()
