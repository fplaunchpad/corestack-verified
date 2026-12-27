(* The labels and figures of one pixel.

   Definitions that are fast as they stand are run as they are. What is written again here is
   the comparison of a distance, without numbers of any size, and the sharing of labels that
   enter twice. *)
open Values
open Spec

(* {1 A distance against a limit} *)

(* [n * a < c * c * 10,000] by one division. Outside the limits that the program accepts the
   definition itself is run. *)
let[@inline] (nearer_of @ total) (n : int) (a : int) (c : int) : {b : bool | b = Exact.nearer n a c} =
  if 0 <= n && 1 <= a && a <= 100_000_000 && 0 <= c && c <= 10_000 then begin
    ghost_ (Exact.nearer_def n a c; Products.exact c; Products.grows c 10_000; Products.exact 10_000);
    let l = c * c * 10_000 in
    let q = Int.Refined.div l a in
    n < q || (n = q && 0 < Int.Refined.rem l a)
  end else Exact.nearer n a c

let[@inline] (equally_of @ total) (n : int) (a : int) (c : int) : {b : bool | b = Exact.equally n a c} =
  if 0 <= n && 1 <= a && a <= 100_000_000 && 0 <= c && c <= 10_000 then begin
    ghost_ (Exact.equally_def n a c; Products.exact c; Products.grows c 10_000; Products.exact 10_000);
    let l = c * c * 10_000 in
    n = Int.Refined.div l a && Int.Refined.rem l a = 0
  end else Exact.equally n a c

let[@inline] (below_of @ total) (q : quantity) (limit : int) : {b : bool | b = below q limit} =
  ghost_ (below_def q limit);
  match q with Value v -> v < limit | Distance (n, a) -> nearer_of n a (metres limit) | Nowhere -> false

let[@inline] (equal_of @ total) (q : quantity) (limit : int) : {b : bool | b = equal_to q limit} =
  ghost_ (equal_to_def q limit);
  match q with Value v -> v = limit | Distance (n, a) -> equally_of n a (metres limit) | Nowhere -> false

(* {1 Labels} *)

let rec (first_label_of @ total) (t : table) (q : quantity) (k : {k : int | 0 <= k && k <= Iarray.length t.tests}) :
    {l : int | l = first_label t q k} =
  ghost_ (first_label_def t q k);
  if k < Iarray.length t.tests then begin
    let s = Iarray.Refined.get t.tests k in
    ghost_ (holds_def s q);
    if below_of q s.limit || (s.included && equal_of q s.limit) then s.label else first_label_of t q (k + 1)
  end else t.otherwise
[@@decreases let k : int = k in Iarray.length t.tests - k]

let rec (in_ranges_of @ total) (r : range iarray) (q : quantity) (k : {k : int | 0 <= k && k <= Iarray.length r}) :
    {b : bool | b = in_ranges r q k} =
  ghost_ (in_ranges_def r q k);
  if k < Iarray.length r then begin
    let one = Iarray.Refined.get r k in
    ghost_ (in_range_def q one);
    let b = match one with
      | From_to (a, b) -> not (below_of q a) && below_of q b
      | Below b -> below_of q b
      | Above a -> not (below_of q a) in
    b || in_ranges_of r q (k + 1)
  end else false
[@@decreases let k : int = k in Iarray.length r - k]

let (label_of @ total) (p : profile) (c : choices) (k : int) (q : quantity) : {l : int | l = label p c k q} =
  ghost_ (label_def p c k q);
  match p with
  | Default d ->
    if 0 <= k && k < Iarray.length d.tables then begin
      let t = Iarray.Refined.get d.tables k in
      if is_missing q then settled c.missing (worst_test t 0)
      else
        let l = first_label_of t q 0 in
        if l = unlisted then settled c.unknown (worst_test t 0) else l
    end else absent
  | Own o ->
    if 0 <= k && k < Iarray.length o.ranges then begin
      let r = Iarray.Refined.get o.ranges k in
      if is_missing q then settled c.missing 0
      else if in_ranges_of r q 0 then 1 else 0
    end else absent

(* {1 A pixel} *)

let[@inline] (measured_of @ total) (i : input) (k : int) (x : int) (y : int) : {l : int | l = measured_label i k x y} =
  ghost_ (measured_label_def i k x y);
  label_of i.profile i.choices k (Value (layer_cell i.measured k x y))

(* [near_road], [near_stream] and [near_houses] are the squared distances of the pixel. *)
let (pixel @ total) (i : input) (x : int) (y : int)
    (near_road : {n : int | n = smallest (Marked i.roads) x y (height i) (width i)})
    (near_stream : {n : int | n = smallest (Marked i.streams) x y (height i) (width i)})
    (near_houses : {n : int | n = smallest (Built_up (i.choices.tie, i.years)) (3 * x + 1) (3 * y + 1)
      (3 * height i) (3 * width i)}) : {f : figures | (at_pixel i y) x f} =
  if cell i.inside x y = 1 then begin
    let w = i.weights in
    let ph = measured_of i topsoil_ph x y in
    let ph' = measured_of i subsoil_ph x y in
    let climate = hundredfold (sum4 w.climate (measured_of i rain x y) (measured_of i temperature x y)
      (measured_of i aridity x y) (measured_of i evapotranspiration x y)) in
    ghost_ (climate_of_def i x y);
    let topsoil = sum4 w.topsoil ph (measured_of i topsoil_carbon x y) (measured_of i topsoil_cec x y)
      (soil_label i topsoil_texture x y) in
    ghost_ (topsoil_of_def i x y);
    let subsoil = sum4 w.subsoil ph' (measured_of i subsoil_carbon x y) (measured_of i subsoil_cec x y)
      (soil_label i subsoil_texture x y) in
    ghost_ (subsoil_of_def i x y);
    let rooting = sum4 w.rooting ph (measured_of i topsoil_density x y) ph' (measured_of i subsoil_density x y) in
    ghost_ (rooting_of_def i x y);
    let soil = sum5 w.soil topsoil subsoil rooting (hundredfold (soil_label i drainage x y))
      (hundredfold (soil_label i water x y)) in
    ghost_ (soil_of_def i x y);
    let topography = hundredfold (sum3 w.topography (measured_of i elevation x y) (measured_of i slope x y)
      (measured_of i aspect x y)) in
    ghost_ (topography_of_def i x y);
    let class_ = class_at i x y in
    let land_label' = label_of_code i.profile i.choices land_cover (if class_ = 0 then no_code else class_) in
    ghost_ (land_label_def i x y);
    let ecology = hundredfold (sum2 w.ecology (measured_of i ndvi x y) land_label') in
    ghost_ (ecology_of_def i x y);
    let road_label' = label_of i.profile i.choices road (distance near_road (item i.areas y)) in
    ghost_ (road_label_def i x y);
    let stream_label' = label_of i.profile i.choices stream (distance near_stream (item i.areas y)) in
    ghost_ (stream_label_def i x y);
    let houses_label = label_of i.profile i.choices settlement (distance near_houses (item i.small_areas (3 * y + 1))) in
    ghost_ (settlement_label_def i x y);
    let distances = hundredfold (sum3 w.distances road_label' stream_label' houses_label) in
    ghost_ (distances_of_def i x y);
    let final = sum5 w.final climate soil topography ecology distances in
    ghost_ (final_of_def i x y);
    let state = if not (shown i.profile class_) then 2 else if final = absent then 3 else 4 in
    ghost_ (state_of_def i x y);
    let f = { state; suits = (if state = 4 then class_of i.choices.scale final else absent); land_class = class_;
      climate_score = climate; soil_score = soil; topography_score = topography; ecology_score = ecology;
      distances_score = distances; final_score = final } in
    ghost_ (figures_def i x y; at_pixel_def i y x f; same_def f (figures i x y));
    f
  end else begin
    ghost_ (figures_def i x y; at_pixel_def i y x outside; same_def outside (figures i x y));
    outside
  end
