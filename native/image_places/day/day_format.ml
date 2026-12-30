(* A line says a question exactly when it is written for it: [day_in (day_words c)] is [c], and a line in which [c] is read is [day_words c]. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Sheet_spec
open Day_asked
open Reading_laws

(* {1 Outlines} *)

let rec (corners_there @ total) (n : mark list) (l : word list) : {u : unit | take_corners (many n) (put_corners n l) === Some { corners_ = n; behind_corners = l }} =
  many_none n; put_corners_def n l; take_corners_def (many n) (put_corners n l); match n with [] -> () | c :: r -> many_step c r; corners_there r l
let rec (corners_back @ total) (n : t) (l : word list) : {u : unit | match take_corners n l with Some g -> l === put_corners g.corners_ g.behind_corners && n = many g.corners_ | None -> true} =
  take_corners_def n l;
  match take_corners n l with
  | None -> ()
  | Some g ->
    put_corners_def g.corners_ g.behind_corners; many_none g.corners_;
    if n = 0Z then () else (match l with Word (Some _) :: Word (Some _) :: r -> corners_back (n - 1Z) r; (match g.corners_ with c :: m -> many_step c m | [] -> ()) | _ -> ())
let rec (rings_there @ total) (n : ring list) (l : word list) : {u : unit | take_rings (many n) (put_rings n l) === Some { rings_ = n; behind_rings = l }} =
  many_none n; put_rings_def n l; take_rings_def (many n) (put_rings n l); match n with [] -> () | c :: r -> many_step c r; corners_there c.corners (put_rings r l); rings_there r l
let rec (rings_back @ total) (n : t) (l : word list) : {u : unit | match take_rings n l with Some g -> l === put_rings g.rings_ g.behind_rings && n = many g.rings_ | None -> true} =
  take_rings_def n l;
  match take_rings n l with
  | None -> ()
  | Some g ->
    put_rings_def g.rings_ g.behind_rings; many_none g.rings_;
    if n = 0Z then ()
    else (match l with
      | Word (Some k) :: r ->
        corners_back k r; (match take_corners k r with Some v -> if n < 0Z then () else rings_back (n - 1Z) v.behind_corners | None -> ()); (match g.rings_ with c :: m -> many_step c m | [] -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
let rec (parts_there @ total) (n : piece list) (l : word list) : {u : unit | take_parts (many n) (put_parts n l) === Some { parts_ = n; behind_parts = l }} =
  many_none n; put_parts_def n l; take_parts_def (many n) (put_parts n l); match n with [] -> () | c :: r -> many_step c r; rings_there c.rings (put_parts r l); parts_there r l
let rec (parts_back @ total) (n : t) (l : word list) : {u : unit | match take_parts n l with Some g -> l === put_parts g.parts_ g.behind_parts && n = many g.parts_ | None -> true} =
  take_parts_def n l;
  match take_parts n l with
  | None -> ()
  | Some g ->
    put_parts_def g.parts_ g.behind_parts; many_none g.parts_;
    if n = 0Z then ()
    else (match l with
      | Word (Some k) :: r ->
        rings_back k r; (match take_rings k r with Some v -> if n < 0Z then () else parts_back (n - 1Z) v.behind_rings | None -> ()); (match g.parts_ with c :: m -> many_step c m | [] -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
let (shape_there @ total) (s : shape) (l : word list) : {u : unit | shape_in (put_shape s l) === Some { shape_ = s; behind_shape = l }} = put_shape_def s l; shape_in_def (put_shape s l); parts_there s.parts l
let (shape_back @ total) (l : word list) : {u : unit | match shape_in l with Some g -> l === put_shape g.shape_ g.behind_shape | None -> true} =
  shape_in_def l; match shape_in l with None -> () | Some g -> put_shape_def g.shape_ g.behind_shape; (match l with Word (Some n) :: r -> parts_back n r | _ -> ())
let rec (zones_there_is @ total) (n : zone list) (l : word list) : {u : unit | take_zones (many n) (put_zones n l) === Some { zones_ = n; behind_zones = l }} =
  many_none n; put_zones_def n l; take_zones_def (many n) (put_zones n l); match n with [] -> () | z :: r -> many_step z r; shape_there z.outline (put_zones r l); zones_there_is r l
let rec (zones_back @ total) (n : t) (l : word list) : {u : unit | match take_zones n l with Some g -> l === put_zones g.zones_ g.behind_zones && n = many g.zones_ | None -> true} =
  take_zones_def n l;
  match take_zones n l with
  | None -> ()
  | Some g ->
    put_zones_def g.zones_ g.behind_zones; many_none g.zones_;
    if n = 0Z then ()
    else (match l with
      | Word (Some _) :: r ->
        shape_back r; (match shape_in r with Some v -> if n < 0Z then () else zones_back (n - 1Z) v.behind_shape | None -> ()); (match g.zones_ with c :: m -> many_step c m | [] -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]

(* {1 Weather} *)

let rec (sheets_there @ total) (size : t) (n : {n : t option list list | lists_full size n}) (l : word list) : {u : unit | take_lists size (many n) (put_sheets n l) === Some { lists_ = n; behind_lists = l }} =
  lists_full_def size n; many_none n; put_sheets_def n l; take_lists_def size (many n) (put_sheets n l);
  match n with [] -> () | v :: r -> many_step v r; Pet_format.values_there v (put_sheets r l); sheets_there size r l
let rec (sheets_back @ total) (size : t) (n : t) (l : word list) :
    {u : unit | match take_lists size n l with Some g -> l === put_sheets g.lists_ g.behind_lists && n = many g.lists_ && lists_full size g.lists_ | None -> true} =
  take_lists_def size n l;
  match take_lists size n l with
  | None -> ()
  | Some g ->
    put_sheets_def g.lists_ g.behind_lists; many_none g.lists_; lists_full_def size g.lists_;
    if n <= 0Z then () else begin
      Pet_format.values_back size l; (match take_values size l with Some v -> sheets_back size (n - 1Z) v.behind_values | None -> ()); (match g.lists_ with c :: m -> many_step c m | [] -> ()) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (weather_there @ total) (size : t) (n : {n : sheets list | weather_full size n}) (l : word list) : {u : unit | take_weather size (many n) (put_weather n l) === Some { weather_ = n; behind_weather = l }} =
  weather_full_def size n; many_none n; put_weather_def n l; take_weather_def size (many n) (put_weather n l);
  match n with [] -> () | i :: r -> many_step i r; sheets_there size i.stored (put_weather r l); weather_there size r l
let rec (weather_back @ total) (size : t) (n : t) (l : word list) :
    {u : unit | match take_weather size n l with Some g -> l === put_weather g.weather_ g.behind_weather && n = many g.weather_ && weather_full size g.weather_ | None -> true} =
  take_weather_def size n l;
  match take_weather size n l with
  | None -> ()
  | Some g ->
    put_weather_def g.weather_ g.behind_weather; many_none g.weather_; weather_full_def size g.weather_;
    if n <= 0Z then ()
    else (match l with
      | Word (Some _) :: r ->
        sheets_back size 17Z r; (match take_lists size 17Z r with Some v -> weather_back size (n - 1Z) v.behind_lists | None -> ()); (match g.weather_ with c :: m -> many_step c m | [] -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]

(* {1 The whole line} *)

let[@def] put_outlines (c : day) : word list = put_shape c.area (Word (Some (many c.zones)) :: put_zones c.zones (Word (Some (many c.stock)) :: put_forests c.stock []))
let[@def] with_outlines (b : day) (c : day) : day = { b with area = c.area; zones = c.zones; stock = c.stock }
let (outlines_there @ total) (b : day) (c : {c : day | stock_given c.stock}) : {u : unit | outlines_in b (put_outlines c) === Some (with_outlines b c)} =
  put_outlines_def c; with_outlines_def b c; outlines_in_def b (put_outlines c); let f = Word (Some (many c.stock)) :: put_forests c.stock [] in let z = Word (Some (many c.zones)) :: put_zones c.zones f in
  shape_there c.area z; zones_there_def z; zones_there_is c.zones f; forests_all c.stock []
let (outlines_back @ total) (b : day) (l : word list) : {u : unit | match outlines_in b l with Some c -> l === put_outlines c && c === with_outlines b c && stock_given c.stock | None -> true} =
  outlines_in_def b l;
  match outlines_in b l with
  | None -> ()
  | Some c ->
    put_outlines_def c; with_outlines_def b c; shape_back l;
    (match shape_in l with
      | Some s ->
        zones_there_def s.behind_shape; (match s.behind_shape with Word (Some n) :: r -> zones_back n r | _ -> ());
        (match zones_there s.behind_shape with Some z -> forests_all_back z.behind_zones | None -> ())
      | None -> ())
let (most_there @ total) (c : {c : day | is_full c}) : {u : unit | most_in (begun c.time c.bands c.spot) (put_most c) === Some c} =
  let b = begun c.time c.bands c.spot in put_most_def c; most_in_def b (put_most c); is_full_def c; begun_def c.time c.bands c.spot; flag_is c.degree; flag_is c.code; flag_is c.leave; put_outlines_def c;
  weather_there (cells_of c.block) c.weather (put_outlines c); let d = { b with block = c.block; degree = c.degree; code = c.code; leave = c.leave; scale = c.scale; weather = c.weather } in outlines_there d c; with_outlines_def d c
let (most_back @ total) (time : t) (bands : stored_bands) (spot : spot) (l : word list) :
    {u : unit | match most_in (begun time bands spot) l with Some c -> l === put_most c && is_full c && c.time = time && c.bands === bands && c.spot === spot | None -> true} =
  let b = begun time bands spot in most_in_def b l; begun_def time bands spot;
  match most_in b l with
  | None -> ()
  | Some c ->
    put_most_def c; is_full_def c; put_outlines_def c;
    (match l with
      | Word (Some first_column) :: Word (Some first_row) :: Word (Some width) :: Word (Some height) :: d :: e :: s :: Word (Some a) :: Word (Some b_) :: Word (Some n) :: r ->
        flag_back d; flag_back e; flag_back s; let block = { first_column; first_row; width; height } in weather_back (cells_of block) n r;
        (match flag_in d, flag_in e, flag_in s, take_weather (cells_of block) n r with
          | Some degree, Some code, Some leave, Some g -> let x = { b with block; degree; code; leave; scale = { a; b = b_ }; weather = g.weather_ } in outlines_back x g.behind_weather; with_outlines_def x c
          | _ -> ())
      | _ -> ())
let (day_is_read @ total) (c : {c : day | is_full c}) : {u : unit | day_in (day_words c) === Some c} =
  day_words_def c; put_bands_def c.bands (put_spot c.spot (put_most c)); day_in_def (day_words c); Pet_format.spot_there c.spot (put_most c); most_there c
let (line_is_written @ total) (l : word list) : {u : unit | match day_in l with Some c -> l === day_words c && is_full c | None -> true} =
  day_in_def l;
  match day_in l with
  | None -> ()
  | Some c ->
    day_words_def c; put_bands_def c.bands (put_spot c.spot (put_most c));
    (match l with
      | Word (Some time) :: Word b1 :: Word b2 :: Word b3 :: Word b4 :: Word b5 :: Word b6 :: Word b7 :: Word heat :: r ->
        Pet_format.spot_back r; (match spot_in r with Some s -> most_back time { b1; b2; b3; b4; b5; b6; b7; heat } s.spot_ s.behind_spot | None -> ())
      | _ -> ())
