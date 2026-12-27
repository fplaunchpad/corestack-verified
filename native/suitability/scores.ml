(* The scores in other words: what each variable adds, in exact numbers.

   The rule adds labels up within groups, groups within themes, and themes to the score. Here
   each variable has one share, the product of the weights on its way, and the score is the
   sum over the variables. The numbers are without a bound, so this also shows that no
   product and no sum of the definition overflows. *)
open Values
open Spec
open Laws

let constants : {u : unit | no_value = -2_000_000_000 && no_code = -1 && absent = -1 && unlisted = -1 && rain = 0 && temperature = 1 &&
    aridity = 2 && evapotranspiration = 3 && topsoil_ph = 4 && topsoil_carbon = 5 && topsoil_cec = 6 &&
    topsoil_density = 7 && subsoil_ph = 8 && subsoil_carbon = 9 && subsoil_cec = 10 && subsoil_density = 11 &&
    elevation = 12 && slope = 13 && aspect = 14 && ndvi = 15 && road = 16 && stream = 17 && settlement = 18 &&
    topsoil_texture = 0 && subsoil_texture = 1 && drainage = 2 && water = 3 && land_cover = 4 && nowhere =
    4_000_000_000_000} =
  let _no_value = no_value in let _no_code = no_code in let _absent = absent in let _unlisted = unlisted in let
  _rain = rain in let _temperature = temperature in let _aridity = aridity in let _evapotranspiration =
  evapotranspiration in let _topsoil_ph = topsoil_ph in let _topsoil_carbon = topsoil_carbon in let _topsoil_cec
  = topsoil_cec in let _topsoil_density = topsoil_density in let _subsoil_ph = subsoil_ph in let _subsoil_carbon
  = subsoil_carbon in let _subsoil_cec = subsoil_cec in let _subsoil_density = subsoil_density in let _elevation
  = elevation in let _slope = slope in let _aspect = aspect in let _ndvi = ndvi in let _road = road in let
  _stream = stream in let _settlement = settlement in let _topsoil_texture = topsoil_texture in let
  _subsoil_texture = subsoil_texture in let _drainage = drainage in let _water = water in let _land_cover =
  land_cover in let _nowhere = nowhere in ()

(* A product within the range of a weight and a score is the exact one. *)
let rec (exact_term @ total) (w : {w : int | 0 <= w && w <= 100}) (s : {s : int | 0 <= s && s <= 1_000_000}) :
    {u : unit | Bigint.equal (Bigint.of_int (w * s)) (Bigint.mul (Bigint.of_int w) (Bigint.of_int s))} =
  Products.one_more w s; Products.weighted w s;
  if w = 0 then () else begin Products.weighted (w - 1) s; exact_term (w - 1) s end
[@@decreases let w : int = w in w]

type part = {s : int | s = -1 || (0 <= s && s <= 1_000_000)}

module E = struct
  open Bigint
  let[@def] two (w : int iarray) (a : t) (b : t) = of_int (item w 0) * a + of_int (item w 1) * b
  let[@def] three (w : int iarray) (a : t) (b : t) (c : t) = of_int (item w 0) * a + of_int (item w 1) * b + of_int (item w 2) * c
  let[@def] four (w : int iarray) (a : t) (b : t) (c : t) (d : t) =
    of_int (item w 0) * a + of_int (item w 1) * b + of_int (item w 2) * c + of_int (item w 3) * d
  let[@def] five (w : int iarray) (a : t) (b : t) (c : t) (d : t) (e : t) =
    of_int (item w 0) * a + of_int (item w 1) * b + of_int (item w 2) * c + of_int (item w 3) * d + of_int (item w 4) * e
end

let (exact2 @ total) (t : total) (w : {w : int iarray | group_ok t w 2}) (a : part) (b : part) :
    {u : unit | (sum2 w a b = -1) = (a = -1 || b = -1)
      && (sum2 w a b = -1 || Bigint.equal (Bigint.of_int (sum2 w a b)) (E.two w (Bigint.of_int a) (Bigint.of_int b)))} =
  group_ok_def t w 2; sum2_def w a b; E.two_def w (Bigint.of_int a) (Bigint.of_int b);
  weight_at w 0 0; weight_at w 1 0;
  if a = -1 || b = -1 then () else begin
    exact_term (item w 0) a; exact_term (item w 1) b; Products.weighted (item w 0) a; Products.weighted (item w 1) b end

let (exact3 @ total) (t : total) (w : {w : int iarray | group_ok t w 3}) (a : part) (b : part) (c : part) :
    {u : unit | (sum3 w a b c = -1) = (a = -1 || b = -1 || c = -1)
      && (sum3 w a b c = -1 || Bigint.equal (Bigint.of_int (sum3 w a b c)) (E.three w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c)))} =
  group_ok_def t w 3; sum3_def w a b c; E.three_def w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c);
  weight_at w 0 0; weight_at w 1 0; weight_at w 2 0;
  if a = -1 || b = -1 || c = -1 then () else begin
    exact_term (item w 0) a; exact_term (item w 1) b; exact_term (item w 2) c;
    Products.weighted (item w 0) a; Products.weighted (item w 1) b; Products.weighted (item w 2) c end

let (exact4 @ total) (t : total) (w : {w : int iarray | group_ok t w 4}) (a : part) (b : part) (c : part) (d : part) :
    {u : unit | (sum4 w a b c d = -1) = (a = -1 || b = -1 || c = -1 || d = -1)
      && (sum4 w a b c d = -1 || Bigint.equal (Bigint.of_int (sum4 w a b c d))
        (E.four w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c) (Bigint.of_int d)))} =
  group_ok_def t w 4; sum4_def w a b c d; E.four_def w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c) (Bigint.of_int d);
  weight_at w 0 0; weight_at w 1 0; weight_at w 2 0; weight_at w 3 0;
  if a = -1 || b = -1 || c = -1 || d = -1 then () else begin
    exact_term (item w 0) a; exact_term (item w 1) b; exact_term (item w 2) c; exact_term (item w 3) d;
    Products.weighted (item w 0) a; Products.weighted (item w 1) b; Products.weighted (item w 2) c; Products.weighted (item w 3) d end

let (exact5 @ total) (t : total) (w : {w : int iarray | group_ok t w 5}) (a : part) (b : part) (c : part) (d : part) (e : part) :
    {u : unit | (sum5 w a b c d e = -1) = (a = -1 || b = -1 || c = -1 || d = -1 || e = -1)
      && (sum5 w a b c d e = -1 || Bigint.equal (Bigint.of_int (sum5 w a b c d e))
        (E.five w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c) (Bigint.of_int d) (Bigint.of_int e)))} =
  group_ok_def t w 5; sum5_def w a b c d e;
  E.five_def w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c) (Bigint.of_int d) (Bigint.of_int e);
  weight_at w 0 0; weight_at w 1 0; weight_at w 2 0; weight_at w 3 0; weight_at w 4 0;
  if a = -1 || b = -1 || c = -1 || d = -1 || e = -1 then () else begin
    exact_term (item w 0) a; exact_term (item w 1) b; exact_term (item w 2) c; exact_term (item w 3) d; exact_term (item w 4) e;
    Products.weighted (item w 0) a; Products.weighted (item w 1) b; Products.weighted (item w 2) c;
    Products.weighted (item w 3) d; Products.weighted (item w 4) e end

let (hundred_exact @ total) (s : part) :
    {u : unit | (hundredfold s = -1) = (s = -1) && (s = -1 || hundredfold s = 100 * s)} = hundredfold_def s

(* {1 What each variable adds} *)

module Share = struct
  open Bigint
  let[@def transparent] v (w : int iarray) (k : int) = of_int (item w k)

  (* A theme of up to four labels: a hundred times each weight. *)
  let[@def] theme4 (w : int iarray) (a : int) (b : int) (c : int) (d : int) (s : int) =
    of_int s = of_int 100 * v w 0 * of_int a + of_int 100 * v w 1 * of_int b + of_int 100 * v w 2 * of_int c + of_int 100 * v w 3 * of_int d
  let[@def] theme3 (w : int iarray) (a : int) (b : int) (c : int) (s : int) =
    of_int s = of_int 100 * v w 0 * of_int a + of_int 100 * v w 1 * of_int b + of_int 100 * v w 2 * of_int c
  let[@def] theme2 (w : int iarray) (a : int) (b : int) (s : int) =
    of_int s = of_int 100 * v w 0 * of_int a + of_int 100 * v w 1 * of_int b

  (* One way of a label into the soil score: the two weights on it times the label. *)
  let[@def] way (outer : int) (inner : int) (label : int) = of_int outer * of_int inner * of_int label

  (* The soil has twelve variables. The pH of each layer goes in by two ways. *)
  let[@def] soil (w : weights) (ph : int) (carbon : int) (cec : int) (texture : int) (density : int)
      (ph2 : int) (carbon2 : int) (cec2 : int) (texture2 : int) (density2 : int) (drainage : int) (water : int) (s : int) =
    of_int s =
      way (item w.soil 0) (item w.topsoil 0) ph + way (item w.soil 2) (item w.rooting 0) ph
      + way (item w.soil 0) (item w.topsoil 1) carbon + way (item w.soil 0) (item w.topsoil 2) cec
      + way (item w.soil 0) (item w.topsoil 3) texture + way (item w.soil 2) (item w.rooting 1) density
      + way (item w.soil 1) (item w.subsoil 0) ph2 + way (item w.soil 2) (item w.rooting 2) ph2
      + way (item w.soil 1) (item w.subsoil 1) carbon2 + way (item w.soil 1) (item w.subsoil 2) cec2
      + way (item w.soil 1) (item w.subsoil 3) texture2 + way (item w.soil 2) (item w.rooting 3) density2
      + way (item w.soil 3) 100 drainage + way (item w.soil 4) 100 water

  let[@def] final (w : int iarray) (climate : int) (soil : int) (topography : int) (ecology : int) (distances : int) (s : int) =
    of_int s = v w 0 * of_int climate + v w 1 * of_int soil + v w 2 * of_int topography + v w 3 * of_int ecology + v w 4 * of_int distances
end

let (climate_shares @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let a = measured_label i 0 x y in let b = measured_label i 1 x y in let c = measured_label i 2 x y in
      let d = measured_label i 3 x y in
      if a = -1 || b = -1 || c = -1 || d = -1 then climate_of i x y = -1
      else climate_of i x y <> -1 && Share.theme4 i.weights.climate a b c d (climate_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights; climate_of_def i x y;
  measured_range i 0 x y; measured_range i 1 x y; measured_range i 2 x y; measured_range i 3 x y;
  let a = measured_label i 0 x y in let b = measured_label i 1 x y in let c = measured_label i 2 x y in
  let d = measured_label i 3 x y in
  let w = i.weights.climate in
  exact4 i.choices.total w a b c d; four_weights i.choices.total w (low i.profile) (high i.profile) a b c d;
  hundred_exact (sum4 w a b c d);
  E.four_def w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c) (Bigint.of_int d);
  Share.theme4_def w a b c d (climate_of i x y)

let (topography_shares @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let a = measured_label i 12 x y in let b = measured_label i 13 x y in let c = measured_label i 14 x y in
      if a = -1 || b = -1 || c = -1 then topography_of i x y = -1
      else topography_of i x y <> -1 && Share.theme3 i.weights.topography a b c (topography_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights; topography_of_def i x y;
  measured_range i 12 x y; measured_range i 13 x y; measured_range i 14 x y;
  let a = measured_label i 12 x y in let b = measured_label i 13 x y in let c = measured_label i 14 x y in
  let w = i.weights.topography in
  exact3 i.choices.total w a b c; three_weights i.choices.total w (low i.profile) (high i.profile) a b c;
  hundred_exact (sum3 w a b c);
  E.three_def w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c);
  Share.theme3_def w a b c (topography_of i x y)

let (land_range @ total) (i : accepted) (x : int) (y : int) : {u : unit | within (low i.profile) (high i.profile) (land_label i x y)} =
  acceptable_def i; land_label_def i x y;
  code_label_range i.profile i.choices land_cover (if class_at i x y = 0 then no_code else class_at i x y)

let (ecology_shares @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let a = measured_label i 15 x y in let b = land_label i x y in
      if a = -1 || b = -1 then ecology_of i x y = -1 else ecology_of i x y <> -1 && Share.theme2 i.weights.ecology a b (ecology_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights; ecology_of_def i x y;
  measured_range i 15 x y; land_range i x y;
  let a = measured_label i 15 x y in let b = land_label i x y in
  let w = i.weights.ecology in
  exact2 i.choices.total w a b; two_weights i.choices.total w (low i.profile) (high i.profile) a b;
  hundred_exact (sum2 w a b);
  E.two_def w (Bigint.of_int a) (Bigint.of_int b); Share.theme2_def w a b (ecology_of i x y)

let (feature_ranges @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | within (low i.profile) (high i.profile) (road_label i x y)
      && within (low i.profile) (high i.profile) (stream_label i x y)
      && within (low i.profile) (high i.profile) (settlement_label i x y)} =
  acceptable_def i; road_label_def i x y; stream_label_def i x y; settlement_label_def i x y;
  label_range i.profile i.choices road (distance (smallest (Marked i.roads) x y (height i) (width i)) (item i.areas y));
  label_range i.profile i.choices stream (distance (smallest (Marked i.streams) x y (height i) (width i)) (item i.areas y));
  label_range i.profile i.choices settlement
    (distance (smallest (Built_up (i.choices.tie, i.years)) (3 * x + 1) (3 * y + 1) (3 * height i) (3 * width i))
      (item i.small_areas (3 * y + 1)))

let (distances_shares @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let a = road_label i x y in let b = stream_label i x y in let c = settlement_label i x y in
      if a = -1 || b = -1 || c = -1 then distances_of i x y = -1
      else distances_of i x y <> -1 && Share.theme3 i.weights.distances a b c (distances_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights; distances_of_def i x y; feature_ranges i x y;
  let a = road_label i x y in let b = stream_label i x y in let c = settlement_label i x y in
  let w = i.weights.distances in
  exact3 i.choices.total w a b c; three_weights i.choices.total w (low i.profile) (high i.profile) a b c;
  hundred_exact (sum3 w a b c);
  E.three_def w (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c);
  Share.theme3_def w a b c (distances_of i x y)

(* A group within a group: its weight goes to each part. *)
module Spread = struct
  open Bigint
  let[@def] product (a : t) (b : t) = a * b
  let (four @ total) (z : int) (w : int iarray) (a : int) (b : int) (c : int) (d : int) (g : t)
      (same : {u : unit | g = E.four w (of_int a) (of_int b) (of_int c) (of_int d)}) :
      {u : unit | product (of_int z) g = Share.way z (item w 0) a + Share.way z (item w 1) b
        + Share.way z (item w 2) c + Share.way z (item w 3) d} =
    E.four_def w (of_int a) (of_int b) (of_int c) (of_int d); product_def (of_int z) g;
    Share.way_def z (item w 0) a; Share.way_def z (item w 1) b; Share.way_def z (item w 2) c; Share.way_def z (item w 3) d
  let (one @ total) (z : int) (a : int) (g : t) (same : {u : unit | g = of_int 100 * of_int a}) :
      {u : unit | product (of_int z) g = Share.way z 100 a} =
    product_def (of_int z) g; Share.way_def z 100 a
  let (five @ total) (w : int iarray) (a : t) (b : t) (c : t) (d : t) (e : t) :
      {u : unit | E.five w a b c d e = product (of_int (item w 0)) a + product (of_int (item w 1)) b
        + product (of_int (item w 2)) c + product (of_int (item w 3)) d + product (of_int (item w 4)) e} =
    E.five_def w a b c d e; product_def (of_int (item w 0)) a; product_def (of_int (item w 1)) b;
    product_def (of_int (item w 2)) c; product_def (of_int (item w 3)) d; product_def (of_int (item w 4)) e
end

let (soil_shares @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let ph = measured_label i 4 x y in let carbon = measured_label i 5 x y in let cec = measured_label i 6 x y in
      let density = measured_label i 7 x y in let ph2 = measured_label i 8 x y in let carbon2 = measured_label i 9 x y in
      let cec2 = measured_label i 10 x y in let density2 = measured_label i 11 x y in
      let texture = soil_label i 0 x y in let texture2 = soil_label i 1 x y in
      let drainage = soil_label i 2 x y in let water = soil_label i 3 x y in
      if ph = -1 || carbon = -1 || cec = -1 || density = -1 || ph2 = -1 || carbon2 = -1 || cec2 = -1 || density2 = -1
        || texture = -1 || texture2 = -1 || drainage = -1 || water = -1 then soil_of i x y = -1
      else soil_of i x y <> -1 && Share.soil i.weights ph carbon cec texture density ph2 carbon2 cec2 texture2 density2 drainage water (soil_of i x y)} =
  let t = i.choices.total in let w = i.weights in let l = low i.profile in let h = high i.profile in
  acceptable_def i; weights_ok_def t w; soil_of_def i x y; topsoil_of_def i x y; subsoil_of_def i x y; rooting_of_def i x y;
  measured_range i 4 x y; measured_range i 5 x y; measured_range i 6 x y; measured_range i 7 x y;
  measured_range i 8 x y; measured_range i 9 x y; measured_range i 10 x y; measured_range i 11 x y;
  soil_range i 0 x y; soil_range i 1 x y; soil_range i 2 x y; soil_range i 3 x y;
  let ph = measured_label i 4 x y in let carbon = measured_label i 5 x y in let cec = measured_label i 6 x y in
  let density = measured_label i 7 x y in let ph2 = measured_label i 8 x y in let carbon2 = measured_label i 9 x y in
  let cec2 = measured_label i 10 x y in let density2 = measured_label i 11 x y in
  let texture = soil_label i 0 x y in let texture2 = soil_label i 1 x y in
  let drainage = soil_label i 2 x y in let water = soil_label i 3 x y in
  exact4 t w.topsoil ph carbon cec texture; four_weights t w.topsoil l h ph carbon cec texture;
  exact4 t w.subsoil ph2 carbon2 cec2 texture2; four_weights t w.subsoil l h ph2 carbon2 cec2 texture2;
  exact4 t w.rooting ph density ph2 density2; four_weights t w.rooting l h ph density ph2 density2;
  hundred_exact drainage; hundred_exact water;
  exact5 t w.soil (topsoil_of i x y) (subsoil_of i x y) (rooting_of i x y) (hundredfold drainage) (hundredfold water);
  let absent_one = ph = -1 || carbon = -1 || cec = -1 || density = -1 || ph2 = -1 || carbon2 = -1 || cec2 = -1
    || density2 = -1 || texture = -1 || texture2 = -1 || drainage = -1 || water = -1 in
  if absent_one then () else begin
    let g = w.soil in
    let t1 = Bigint.of_int (topsoil_of i x y) in let t2 = Bigint.of_int (subsoil_of i x y) in
    let t3 = Bigint.of_int (rooting_of i x y) in
    let t4 = Bigint.of_int (hundredfold drainage) in let t5 = Bigint.of_int (hundredfold water) in
    Spread.four (item g 0) w.topsoil ph carbon cec texture t1 ();
    Spread.four (item g 1) w.subsoil ph2 carbon2 cec2 texture2 t2 ();
    Spread.four (item g 2) w.rooting ph density ph2 density2 t3 ();
    Spread.one (item g 3) drainage t4 (); Spread.one (item g 4) water t5 ();
    Spread.five g t1 t2 t3 t4 t5;
    Share.soil_def w ph carbon cec texture density ph2 carbon2 cec2 texture2 density2 drainage water (soil_of i x y)
  end

let (final_shares @ total) (i : accepted) (x : int) (y : int) :
    {u : unit | let a = climate_of i x y in let b = soil_of i x y in let c = topography_of i x y in
      let d = ecology_of i x y in let e = distances_of i x y in
      if a = -1 || b = -1 || c = -1 || d = -1 || e = -1 then final_of i x y = -1
      else final_of i x y <> -1 && Share.final i.weights.final a b c d e (final_of i x y)} =
  acceptable_def i; weights_ok_def i.choices.total i.weights; final_of_def i x y;
  climate_range i x y; Laws.soil_range_of i x y; topography_range i x y; ecology_range i x y; distances_range i x y;
  let a = climate_of i x y in let b = soil_of i x y in let c = topography_of i x y in
  let d = ecology_of i x y in let e = distances_of i x y in
  exact5 i.choices.total i.weights.final a b c d e;
  E.five_def i.weights.final (Bigint.of_int a) (Bigint.of_int b) (Bigint.of_int c) (Bigint.of_int d) (Bigint.of_int e);
  Share.final_def i.weights.final a b c d e (final_of i x y)

(* {1 When there is no score} *)

let[@def] unscored (i : input) (x : int) (y : int) =
  measured_label i 0 x y = -1 || measured_label i 1 x y = -1 || measured_label i 2 x y = -1 || measured_label i 3 x y = -1
  || measured_label i 4 x y = -1 || measured_label i 5 x y = -1 || measured_label i 6 x y = -1 || measured_label i 7 x y = -1
  || measured_label i 8 x y = -1 || measured_label i 9 x y = -1 || measured_label i 10 x y = -1 || measured_label i 11 x y = -1
  || measured_label i 12 x y = -1 || measured_label i 13 x y = -1 || measured_label i 14 x y = -1 || measured_label i 15 x y = -1
  || soil_label i 0 x y = -1 || soil_label i 1 x y = -1 || soil_label i 2 x y = -1 || soil_label i 3 x y = -1
  || land_label i x y = -1 || road_label i x y = -1 || stream_label i x y = -1 || settlement_label i x y = -1

(* One of the 24 labels is absent. *)
let (no_score @ total) (i : accepted) (x : int) (y : int) : {u : unit | (final_of i x y = -1) = unscored i x y} =
  unscored_def i x y;
  climate_shares i x y; soil_shares i x y; topography_shares i x y; ecology_shares i x y; distances_shares i x y;
  final_shares i x y
