(* The whole way: from the values of the published maps, soil, slope, rain and weather to
   crops, drought, runoff and water balance of one watershed. *)
open Join_spec
open Land_spec

type answer = {
  dry : Pixel_kernel.answer;
  on : Land_kernel.answer;   (* rain on water runs off *)
  off : Land_kernel.answer;  (* rain on water stays *)
}

(* The pixels of the published maps with their soil and gradient. *)
let[@def] pixels_of (dry : Pixel_kernel.answer) (soil : layer) (gradient : layer) (water_runs_off : bool) : pixels =
  { maps = dry.maps; ground = dry.ground; soil; gradient; water_runs_off }

(* An accepted answer about water is that of the pixels [x] in maps that were read, with
   layers of [height] rows and [width] columns. The periods of the balance are apart, in
   the contracts below. *)
let[@def] is_water (w : Land_kernel.answer) (read : bool) (x : pixels) (height : int) (width : int)
    (rain : int iarray) (et : int iarray) =
  w.accepted = false
  || (read && has_shape x.soil height width 0 && has_shape x.gradient height width 0
      && Land_laws.made_from w.land_ x && Land_laws.keeps_land w.land_ x 0
      && good_water w.land_ rain et && w.balance.accepted
      && Iarray.length w.balance.rain = 14 * Iarray.length et
      && Iarray.length w.balance.runoff = 14 * Iarray.length et
      && holds_rain w.balance.rain rain 0 (14 * Iarray.length et)
      && holds_days w.balance.runoff x rain 0 (14 * Iarray.length et)
      && are_gaps w.balance.no_data x 0)

let rec (check_shape @ total) (a : layer) (height : int) (width : int)
    (r : {r : int | 0 <= r && r <= Iarray.length a}) : {b : bool | b = has_shape a height width r} =
  ghost_ (has_shape_def a height width r);
  if r = Iarray.length a then Iarray.length a = height
  else begin
    let row : int iarray = Iarray.Refined.get a r in
    Iarray.length row = width && check_shape a height width (r + 1)
  end
[@@decreases let r : int = r in Iarray.length a - r]

let water (dry : Pixel_kernel.answer) (soil : layer) (gradient : layer) (water_runs_off : bool)
    (height : int) (width : int) (rain : int iarray) (et : int iarray) :
    {w : Land_kernel.answer | is_water w dry.read (pixels_of dry soil gradient water_runs_off) height width rain et
      && (w.accepted = false
        || w.balance.periods === fortnights w.balance.rain w.balance.runoff et (Iarray.length et))} =
  let x = pixels_of dry soil gradient water_runs_off in
  ghost_ (pixels_of_def dry soil gradient water_runs_off);
  if dry.read && check_shape soil height width 0 && check_shape gradient height width 0 then begin
    let w = Land_kernel.water x rain et in
    ghost_ (is_water_def w dry.read x height width rain et); w
  end else begin
    let none : int iarray = Iarray.of_list [] in
    let land_ : terrain = { kind = none; soil = none; gradient = none; area = none; years = 0; water_runs_off } in
    let w : Land_kernel.answer = { accepted = false; land_; balance = Water_join.refused } in
    ghost_ (is_water_def w dry.read x height width rain et); w
  end

(* The maps are [raws], one array for each year, with [width] values for each row and a
   negative number outside. [given] has the area of a pixel of each row, and [soil] and
   [gradient] a row for each row of pixels. Crops and drought can be refused where the water
   is not, and the other way round. Neither is accepted when the pixels are not those of
   the maps. *)
let run (raws : int iarray list) (width : int) (given : int iarray) (soil : layer) (gradient : layer)
    (rain : int iarray) (et : int iarray) (weather : Season_spec.weather) :
    {a : answer | (a.dry.read || a.dry.accepted = false)
      && (a.dry.read = false
        || (Pixel_spec.maps_read a.dry.maps raws width 0 && Pixel_spec.ground_reads a.dry.ground given 0))
      && (a.dry.accepted = false
        || (a.dry.crops.accepted
            && Season_spec.good_weather weather (Iarray.length a.dry.maps)
            && Pixel_spec.are_years a.dry.crops.of_years a.dry.maps a.dry.ground 0 (Iarray.length a.dry.maps)
            && Crops_spec.all_right 0 (Crops_spec.largest 0 a.dry.crops.of_years) a.dry.crops.of_years a.dry.crops.figures
            && Pixel_kernel.are_droughts a.dry.drought weather a.dry.maps a.dry.ground 0 (Iarray.length a.dry.maps)
            && Pixel_spec.are_compared a.dry.compared a.dry.maps a.dry.ground 0 (Iarray.length a.dry.maps)))
      && is_water a.on a.dry.read (pixels_of a.dry soil gradient true) (Iarray.length given) width rain et
      && is_water a.off a.dry.read (pixels_of a.dry soil gradient false) (Iarray.length given) width rain et
      && (a.on.accepted = false
        || a.on.balance.periods === fortnights a.on.balance.rain a.on.balance.runoff et (Iarray.length et))
      && (a.off.accepted = false
        || a.off.balance.periods === fortnights a.off.balance.rain a.off.balance.runoff et (Iarray.length et))} =
  let dry = Pixel_kernel.run raws width given weather in
  let height = Iarray.length given in
  { dry; on = water dry soil gradient true height width rain et;
    off = water dry soil gradient false height width rain et }
