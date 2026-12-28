(* What is made of the areas: sections 5 to 14 of the rule. Definition, and the program runs it as it stands.

   Everything is decided on exact fractions, and a number is rounded once, when it is given out. *)
open Bigint
open Area_spec

(* {1 Input} *)

type shape = corner list list list

(* The number of a polygon is its key; for yields it is the yield, and -1 for none; for stages it is the class, and 0 for
   none. Rocks: the dominant one is that with the largest region, or that of the largest single polygon. *)
type by = Rock | Polygon

type gap = Known | Zero

(* Values as whole numbers of 1 / [per], and below 0 where there is none. *)
type raster = { of_grid : grid; per : t; values : t list list }
type one_map = No_raster | Raster of raster

type request =
  | Shares                                        (* 5: every key that is met *)
  | Largest of fraction                           (* 6: with [enough] *)
  | Listed of fraction                            (* 6: with [least] *)
  | Yield of fraction                             (* 7: with [known] *)
  | Rocks of t * by                               (* 8: with the key of alluvium *)
  | Stage of fraction                             (* 9: with [enough] *)
  | Villages                                      (* 13 *)
  | Mean of fraction * one_map                    (* 11: with [enough] *)
  | Intensity of fraction * gap * raster list     (* 12: with [enough], and one map for each year *)

type input = { surface : surface; u : t; request : request; layer : polygon list; shapes : shape list }

(* {1 Rounding} *)

(* The nearest whole number, and a half goes up. *)
let[@def] nearest (f : fraction) : t = (2Z * f.n + f.d) / (2Z * f.d)

(* [k] times [a] / [b], where [b] is above 0. *)
let[@def] ratio (k : t) (a : fraction) (b : fraction) : fraction = { n = k * (a.n * b.d); d = a.d * b.n }

let[@def] minus (a : fraction) (b : fraction) : fraction = { n = a.n * b.d - b.n * a.d; d = a.d * b.d }

let[@def] share (a : fraction) (whole : fraction) : t = nearest (ratio 1_000_000Z a whole)

(* The share of [a] in [whole] is at least [limit]. *)
let[@def] reaches (limit : fraction) (a : fraction) (whole : fraction) : bool = at_most limit (ratio 1Z a whole)

(* {1 The largest, and the order} *)

(* Of two keys the one with more area comes first, and with the same area the lower one. *)
let[@def] same (a : fraction) (b : fraction) : bool = a.n * b.d = b.n * a.d
let[@def] ahead (a : met) (b : met) : bool =
  a.amount.n * b.amount.d > b.amount.n * a.amount.d || (same a.amount b.amount && a.of_key < b.of_key)

let[@def] rec put (m : met) (l : met list) : met list =
  match l with [] -> [m] | x :: later -> if ahead m x then m :: l else x :: put m later
let[@def] rec ranked (l : met list) : met list = match l with [] -> [] | m :: later -> put m (ranked later)

(* The keys in this order, down to the share [least]. *)
let[@def] rec down_to (least : fraction) (whole : fraction) (l : met list) : met list =
  match l with [] -> [] | m :: later -> if reaches least m.amount whole then m :: down_to least whole later else []

type first = { it : met; tie : bool }
let[@def] first (l : met list) : first option =
  match ranked l with
  | [] -> None
  | m :: later -> Some { it = m; tie = (match later with [] -> false | x :: _ -> same x.amount m.amount) }

(* {1 Polygons one by one} *)

(* The number of the polygon at position [k]. *)
let[@def] rec number_at (k : t) (layer : polygon list) : t =
  match layer with [] -> -1Z | p :: later -> if k <= 1Z then p.key else number_at (k - 1Z) later

(* The sum of I(k) times the number of the polygon [k]. *)
let[@def] rec weighted (layer : polygon list) (l : met list) : fraction =
  match l with
  | [] -> zero ()
  | m :: later -> plus { n = m.amount.n * number_at m.of_key layer; d = m.amount.d } (weighted layer later)

(* The area of a key, 0 when it is not met. *)
let[@def] rec amount_of (k : t) (l : met list) : fraction =
  match l with [] -> zero () | m :: later -> if m.of_key = k then m.amount else amount_of k later

(* {1 Pixels} *)

let[@def] rec row_at (r : t) (rows : t list list) : t list =
  match rows with [] -> [] | row :: later -> if r <= 0Z then row else row_at (r - 1Z) later
let[@def] rec item_at (c : t) (row : t list) : t =
  match row with [] -> -1Z | v :: later -> if c <= 0Z then v else item_at (c - 1Z) later
let[@def] value_at (r : raster) (p : pixel) : t = item_at p.column (row_at p.row r.values)

(* The area of the pixels with a value, and the sum of area times value. *)
let[@def] rec counted (r : raster) (l : pixel list) : fraction =
  match l with [] -> zero () | p :: later -> if 0Z <= value_at r p then plus p.inside_it (counted r later) else counted r later
let[@def] rec summed (r : raster) (l : pixel list) : fraction =
  match l with
  | [] -> zero ()
  | p :: later ->
    let v = value_at r p in
    if 0Z <= v then plus { n = p.inside_it.n * v; d = p.inside_it.d } (summed r later) else summed r later

(* The codes of land cover: 1 to 13 are known, and 8 to 11 have crops. *)
let[@def] is_known (code : t) : bool = 1Z <= code && code <= 13Z
let[@def] is_crop (code : t) : bool = 8Z <= code && code <= 11Z
let[@def] seasons (code : t) : t = if code = 8Z || code = 9Z then 1Z else if code = 10Z then 2Z else if code = 11Z then 3Z else 0Z

let[@def] rec ever_crop (maps : raster list) (p : pixel) : bool =
  match maps with [] -> false | m :: later -> is_crop (value_at m p) || ever_crop later p

let[@def] rec known_area (m : raster) (l : pixel list) : fraction =
  match l with [] -> zero () | p :: later -> if is_known (value_at m p) then plus p.inside_it (known_area m later) else known_area m later
let[@def] rec crop_area (gap : gap) (m : raster) (maps : raster list) (l : pixel list) : fraction =
  match l with
  | [] -> zero ()
  | p :: later ->
    if (match gap with Known -> is_known (value_at m p) | Zero -> true) && ever_crop maps p
    then plus p.inside_it (crop_area gap m maps later) else crop_area gap m maps later
let[@def] rec season_area (m : raster) (l : pixel list) : fraction =
  match l with
  | [] -> zero ()
  | p :: later -> plus { n = p.inside_it.n * seasons (value_at m p); d = p.inside_it.d } (season_area m later)

(* {1 What is given out} *)

(* Areas are whole square centimetres, and none is given in degrees. Shares and yields are millionths, means and
   intensities ten-thousandths. *)
type line = { key_is : t; area_is : t option; share_is : t }
type village = { village : t; metres : t; its_share : t }
type crops = { crop_share : t; intensity : t }          (* E / A, and the intensity *)
type year = { known_is : t; crop : crops option }

type shares = { area : t option; lines : line list; open_is : t; double_is : t }
type largest = { most_is : line; most_tie : bool; is_enough : bool }
type yields = { over_whole : t; known_share : t; over_known : t option; double_too : t }
type main_rock = { rock : line; rock_tie : bool }
(* The class is 0 for No Data, 1 for Alluvium and 2 for Hard-Rock. *)
type rocks = { rocks : line list; none : t; rocks_double : t; dominant : main_rock option; rock_class : t }
(* The class of a stage is that of its polygon, and 0 for No Data. *)
type stage = { stage_line : line; stage_tie : bool; stage_class : t }
type area_list = { square_metres : t; villages : village list; villages_double : t }
type mean_value = { known_part : t; mean : t option }

type figures =
  | Shares_are of shares
  | Largest_is of largest option
  | List_is of line list
  | Yield_is of yields
  | Rocks_are of rocks
  | Stage_is of stage option
  | Villages_are of area_list
  | Mean_is of mean_value
  | Years_are of year list

(* [Unsound] is never given: lean/Layer.lean proves that [sound] and [sound_pixels] hold, and a mean without a map is refused. *)
type answer = Out_of_range | No_area | Unsound | Figures of figures

let[@def] given (s : surface) (a : fraction) : t option = match s with Steps -> Some (nearest a) | Degrees -> None
let[@def] line_of (s : surface) (whole : fraction) (m : met) : line = { key_is = m.of_key; area_is = given s m.amount; share_is = share m.amount whole }
let[@def] rec lines_of (s : surface) (whole : fraction) (l : met list) : line list =
  match l with [] -> [] | m :: later -> line_of s whole m :: lines_of s whole later

(* {1 Section 5 to 10 and 13} *)

let[@def] shares_of (s : surface) (m : measure) : figures =
  Shares_are { area = given s m.whole; lines = lines_of s m.whole m.each; open_is = share (minus m.whole m.cover) m.whole;
    double_is = share (minus (total m.each) m.cover) m.whole }

let[@def] largest_of (s : surface) (enough : fraction) (m : measure) : figures =
  Largest_is (match first m.each with None -> None | Some f -> Some { most_is = line_of s m.whole f.it; most_tie = f.tie; is_enough = reaches enough f.it.amount m.whole })

let[@def] list_of (s : surface) (least : fraction) (m : measure) : figures = List_is (lines_of s m.whole (down_to least m.whole (ranked m.each)))

(* A yield is a ten-thousandth, and is given out in millionths. [m] is the measure of the polygons one by one. *)
let[@def] yield_of (known : fraction) (layer : polygon list) (m : measure) : figures =
  let sum = weighted layer m.each in
  Yield_is { over_whole = nearest (ratio 100Z sum m.whole); known_share = share m.cover m.whole;
    over_known = (if reaches known m.cover m.whole && 0Z < m.cover.n then Some (nearest (ratio 100Z sum (total m.each))) else None);
    double_too = share (minus (total m.each) m.cover) m.whole }

type main = { k_is : t; k_tie : bool }

(* [m] is the measure of the rocks, and [single] that of the polygons one by one. *)
let[@def] rocks_of (s : surface) (alluvium : t) (by : by) (layer : polygon list) (m : measure) (single : measure) : figures =
  let dominant =
    match by with
    | Rock -> (match first m.each with None -> None | Some f -> Some { k_is = f.it.of_key; k_tie = f.tie })
    | Polygon -> (match first single.each with None -> None | Some f -> Some { k_is = number_at f.it.of_key layer; k_tie = f.tie }) in
  Rocks_are { rocks = lines_of s m.whole m.each; none = share (minus m.whole m.cover) m.whole; rocks_double = share (minus (total m.each) m.cover) m.whole;
    dominant = (match dominant with None -> None | Some k -> Some { rock = line_of s m.whole { of_key = k.k_is; amount = amount_of k.k_is m.each }; rock_tie = k.k_tie });
    rock_class = (match dominant with None -> 0Z | Some k -> if k.k_is = alluvium then 1Z else 2Z) }

let[@def] stage_of (s : surface) (enough : fraction) (layer : polygon list) (m : measure) : figures =
  Stage_is (match first m.each with
    | None -> None
    | Some f -> if reaches enough f.it.amount m.whole then Some { stage_line = line_of s m.whole f.it; stage_tie = f.tie; stage_class = number_at f.it.of_key layer } else None)

(* Square metres, without the villages that have none. *)
let[@def] metres (a : fraction) : t = nearest { n = a.n; d = 10_000Z * a.d }
let[@def] rec villages_of (whole : fraction) (l : met list) : village list =
  match l with
  | [] -> []
  | m :: later ->
    let v = metres m.amount in
    if v = 0Z then villages_of whole later else { village = m.of_key; metres = v; its_share = share m.amount whole } :: villages_of whole later

(* {1 Section 11 and 12} *)

let[@def] mean_of (enough : fraction) (r : raster) (whole : fraction) (l : pixel list) : figures =
  let known = counted r l in
  Mean_is { known_part = share known whole;
    mean = (if 0Z < known.n && reaches enough known whole then Some (nearest (ratio 10_000Z (summed r l) { n = known.n * r.per; d = known.d })) else None) }

let[@def] year_of (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (m : raster) : year =
  let known = known_area m l in
  { known_is = share known whole;
    crop = (if 0Z < known.n && reaches enough known whole then
        let crop = crop_area gap m maps l in
        Some { crop_share = share crop whole; intensity = (if crop.n = 0Z then 0Z else nearest (ratio 10_000Z (season_area m l) crop)) }
      else None) }
let[@def] rec years_of (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (years : raster list) : year list =
  match years with [] -> [] | m :: later -> year_of enough gap maps whole l m :: years_of enough gap maps whole l later

(* {1 Section 14: what is refused} *)

let[@def] rec layer_in (u : t) (l : polygon list) : bool = match l with [] -> true | p :: later -> shape_in u 9_000Z p.parts && layer_in u later

let[@def] rec numbers_in (low : t) (high : t) (l : polygon list) : bool =
  match l with [] -> true | p :: later -> low <= p.key && p.key <= high && numbers_in low high later

let[@def] rec width_is (columns : t) (row : t list) : bool = match row with [] -> columns = 0Z | _ :: later -> width_is (columns - 1Z) later
let[@def] rec size_is (rows : t) (columns : t) (l : t list list) : bool =
  match l with [] -> rows = 0Z | r :: later -> width_is columns r && size_is (rows - 1Z) columns later

let[@def] has_pixels (r : raster) : bool =
  0Z < r.of_grid.wide && 0Z < r.of_grid.high && 1Z <= r.of_grid.rows && 1Z <= r.of_grid.columns && 0Z < r.per
  && size_is r.of_grid.rows r.of_grid.columns r.values
let[@def] in_range (u : t) (g : grid) : bool =
  0Z - 18_000Z * u <= g.left && g.left + g.columns * g.wide <= 18_000Z * u && g.top <= 6_000Z * u && 0Z - 6_000Z * u <= g.top - g.rows * g.high
let[@def] same_grid (a : grid) (b : grid) : bool =
  a.left = b.left && a.top = b.top && a.wide = b.wide && a.high = b.high && a.rows = b.rows && a.columns = b.columns

let[@def] rec all_pixels (l : raster list) : bool = match l with [] -> true | r :: later -> has_pixels r && all_pixels later
let[@def] rec one_grid (g : grid) (l : raster list) : bool = match l with [] -> true | r :: later -> same_grid g r.of_grid && one_grid g later

(* From 0 to 1. *)
let[@def] is_limit (f : fraction) : bool = 0Z < f.d && 0Z <= f.n && f.n <= f.d

type reason =
  | No_unit            (* a hundredth of a degree has no whole number of units above 0 *)
  | Layer_corner       (* a corner of the layer is out of range *)
  | Bad_number         (* a key, a yield or the key of alluvium is out of range *)
  | No_map
  | No_pixel           (* a grid without a pixel, a pixel without a size, or not one value for each pixel *)
  | Not_codes          (* land cover in parts of a unit: a code is a whole number *)
  | Grid_range         (* a grid reaches beyond the ranges *)
  | Other_grid         (* maps on different grids *)
  | Bad_limit          (* [least], [enough] or [known] is not from 0 to 1 *)
  | No_square_metres   (* villages in degrees, which have no areas *)

let[@def] rasters (r : request) : raster list = match r with Mean (_, m) -> (match m with No_raster -> [] | Raster m -> [m]) | Intensity (_, _, l) -> l | _ -> []
let[@def] rec in_whole_units (l : raster list) : bool = match l with [] -> true | r :: later -> r.per = 1Z && in_whole_units later
let[@def] codes_right (r : request) : bool = match r with Intensity (_, _, l) -> in_whole_units l | _ -> true
let[@def] needs_map (r : request) : bool = match r with Mean _ | Intensity _ -> true | _ -> false
let[@def] limit (r : request) : fraction =
  match r with
  | Largest f | Listed f | Yield f | Stage f | Mean (f, _) | Intensity (f, _, _) -> f
  | Shares | Rocks _ | Villages -> zero ()

let[@def] numbers_right (r : request) (layer : polygon list) : bool =
  match r with
  | Yield _ -> numbers_in (-1Z) 10_000Z layer
  | Rocks (a, _) -> 1Z <= a && a <= 1_000_000_000Z && numbers_in 0Z 1_000_000_000Z layer
  | _ -> numbers_in 0Z 1_000_000_000Z layer

let[@def] refusal (i : input) : reason option =
  if i.u <= 0Z then Some No_unit
  else if not (layer_in i.u i.layer) then Some Layer_corner
  else if not (numbers_right i.request i.layer) then Some Bad_number
  else if not (is_limit (limit i.request)) then Some Bad_limit
  else
    match i.request with
    | Villages -> (match i.surface with Degrees -> Some No_square_metres | Steps -> None)
    | _ ->
      (match rasters i.request with
       | [] -> if needs_map i.request then Some No_map else None
       | r :: later ->
         if not (all_pixels (r :: later)) then Some No_pixel
         else if not (codes_right i.request) then Some Not_codes
         else if not (in_range i.u r.of_grid) then Some Grid_range
         else if not (one_grid r.of_grid later) then Some Other_grid else None)

(* {1 One shape} *)

let[@def] for_layer (i : input) (w : shape) : answer =
  let s = i.surface in
  match i.request with
  | Shares -> let m = measure s i.u w i.layer in if sound m then Figures (shares_of s m) else Unsound
  | Largest enough -> let m = measure s i.u w i.layer in if sound m then Figures (largest_of s enough m) else Unsound
  | Listed least -> let m = measure s i.u w i.layer in if sound m then Figures (list_of s least m) else Unsound
  | Yield known -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if sound m then Figures (yield_of known i.layer m) else Unsound
  | Rocks (alluvium, by) ->
    let m = measure s i.u w i.layer in
    let single = (match by with Rock -> m | Polygon -> measure s i.u w (by_position 1Z 1Z i.layer)) in
    if sound m && sound single then Figures (rocks_of s alluvium by i.layer m single) else Unsound
  | Stage enough -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if sound m then Figures (stage_of s enough i.layer m) else Unsound
  | Villages ->
    let m = measure s i.u w i.layer in
    if sound m then Figures (Villages_are { square_metres = metres m.whole; villages = villages_of m.whole m.each; villages_double = share (minus (total m.each) m.cover) m.whole }) else Unsound
  | Mean (enough, m) ->
    (match m with
     | No_raster -> Unsound     (* [refusal] has refused it *)
     | Raster r ->
       let whole = area s i.u w in let l = pixels s i.u w r.of_grid in
       if sound_pixels whole l then Figures (mean_of enough r whole l) else Unsound)
  | Intensity (enough, gap, maps) ->
    let whole = area s i.u w in
    let l = (match maps with [] -> [] | m :: _ -> pixels s i.u w m.of_grid) in
    if sound_pixels whole l then Figures (Years_are (years_of enough gap maps whole l maps)) else Unsound

let[@def] for_shape (i : input) (w : shape) : answer =
  if not (shape_in i.u 6_000Z w) then Out_of_range else if (area i.surface i.u w).n <= 0Z then No_area else for_layer i w

let[@def] rec for_shapes (i : input) (l : shape list) : answer list = match l with [] -> [] | w :: later -> for_shape i w :: for_shapes i later

type result = Refused of reason | Answers of answer list
let[@def] result (i : input) : result = match refusal i with Some r -> Refused r | None -> Answers (for_shapes i i.shapes)
