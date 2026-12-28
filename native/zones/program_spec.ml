(* What the program gives for an input file and its maps, and how it is written. Definition. *)
open Format_
open Print
open Words

(* {1 Answers} *)

(* A body with its zone, and none for a body that is refused. *)
type zoned = { body : Maps_spec.body; zone : (Zone_spec.scales * Zone_spec.zone) option }
let[@def] zoned_right (round : Zone_spec.round) (b : Maps_spec.body) (z : zoned) : bool @ ghost =
  ghost_ (z.body === b
    && (match b, z.zone with
        | Maps_spec.Body (_, f), Some (s, z) -> Zone_spec.scales_right f.y s && Zone_spec.zone_right round f.area z
        | Maps_spec.Body _, None -> false
        | _, None -> true
        | _ -> false))
let[@def] rec all_zoned (round : Zone_spec.round) (l : Maps_spec.body list) (z : zoned list) : bool @ ghost =
  ghost_ (match l, z with [], [] -> true | b :: l, z :: rest -> zoned_right round b z && all_zoned round l rest | _ -> false)

let[@def] rec all_answered (l : outline list) (r : Outline_spec.answer list) : bool @ ghost =
  ghost_ (match l, r with [], [] -> true | o :: l, a :: r -> Outline_spec.right o.over_ o.parts o.wanted a && all_answered l r | _ -> false)

type circled = Centre_out_of_range | Area_out_of_range | Circled of Zone_spec.scales * Zone_spec.zone * bool list
let[@def] rec inside_are (s : Zone_spec.scales) (c : circle) (r : Bigint.t) (l : Outline_spec.corner list) (b : bool list) =
  match l, b with [], [] -> true | p :: l, b :: rest -> b = Zone_spec.in_zone s c.cx c.cy r c.over_points p.x p.y && inside_are s c r l rest | _ -> false
let[@def] circle_right (c : circle) (r : circled) =
  match r with
  | Centre_out_of_range -> not (Outline_spec.centre_in { cx = c.cx; cy = c.cy })
  | Area_out_of_range -> Outline_spec.centre_in { cx = c.cx; cy = c.cy } && not (Outline_spec.area_in c.area)
  | Circled (s, z, inside) ->
    Outline_spec.centre_in { cx = c.cx; cy = c.cy } && Outline_spec.area_in c.area && Zone_spec.scales_right c.cy s && Zone_spec.zone_right c.round_ c.area z
    && inside_are s c z.radius c.asked inside

type answer = Unreadable | Maps of Bodies_spec.answer * zoned list | Shapes of Outline_spec.answer list | Years of Window_spec.answer | Circle_is of circled

(* The maps with the head. The areas come as an array with the numbers of the list. *)
let[@def] rec listed (l : int list) (a : int iarray) (i : int) = match l with [] -> i = Iarray.length a | v :: rest -> 0 <= i && i < Iarray.length a && Walk_spec.at a i = v && listed rest a (i + 1)
let[@def] maps_of (h : head) (areas : int iarray) (inside : string) (codes : string list) : Maps_spec.maps =
  { unit_of = h.unit_of; x0 = h.x0; y0 = h.y0; dx = h.dx; dy = h.dy; rows = h.rows; cols = h.cols; inside; codes; areas;
    years = h.years; gap = h.gap; join = h.join; least = h.least }

let[@def] right (job : job option) (areas : int iarray) (inside : string) (codes : string list) (a : answer) : bool @ ghost =
  ghost_ (match job, a with
    | None, Unreadable -> true
    | Some (Bodies h), Maps (r, z) ->
      listed h.areas areas 0 && Bodies_spec.right (maps_of h areas inside codes) r
      && (match r with Bodies_spec.Found b -> all_zoned h.round b.bodies z | Bodies_spec.Refused _ -> z === [])
    | Some (Outlines l), Shapes r -> all_answered l r
    | Some (Window w), Years r -> r === Window_spec.window w.first w.last w.partly
    | Some (Circle c), Circle_is r -> circle_right c r
    | _ -> false)

(* {1 Lines}  Words and numbers. True is 1 and false is 0. *)

let[@def] flag (b : bool) = if b then 1Z else 0Z
let[@def] scale_numbers (s : Zone_spec.scales) (later : Bigint.t list) : Bigint.t list = s.east :: s.north :: flag s.sure_scales :: later
let[@def] zone_numbers (z : Zone_spec.zone) (later : Bigint.t list) : Bigint.t list = z.radius :: flag z.sure_radius :: z.zone_area :: flag z.beyond :: flag z.sure_area :: later

let[@def] body_line (k : Bigint.t) (z : zoned) : line =
  match z.body, z.zone with
  | Maps_spec.Body (p, f), Some (s, z) -> { name = [ w_body () ]; numbers = k :: Bigint.of_int p :: f.area :: f.x :: f.y :: scale_numbers s (zone_numbers z []) }
  | Maps_spec.Body (p, f), None -> { name = [ w_body () ]; numbers = [ k; Bigint.of_int p; f.area; f.x; f.y ] }
  | Maps_spec.Too_wide p, _ -> { name = [ w_too_wide () ]; numbers = [ k; Bigint.of_int p ] }
  | Maps_spec.Too_large p, _ -> { name = [ w_too_large () ]; numbers = [ k; Bigint.of_int p ] }
let[@def] rec body_lines (k : Bigint.t) (l : zoned list) : line list = match l with [] -> [] | z :: rest -> body_line k z :: body_lines (Bigint.add k 1Z) rest

let[@def] reason_line (r : Maps_spec.reason) : line =
  { numbers = []; name = (match r with
    | Maps_spec.No_map -> [ w_refused (); w_no_map () ] | Maps_spec.Do_not_fit -> [ w_refused (); w_do_not_fit () ] | Maps_spec.Bad_step -> [ w_refused (); w_step () ]
    | Maps_spec.Grid_out_of_range -> [ w_refused (); w_grid_out_of_range () ] | Maps_spec.Bad_pixel_area -> [ w_refused (); w_pixel_area () ] | Maps_spec.Bad_least -> [ w_refused (); w_least () ]) }

let[@def] outline_line (k : Bigint.t) (r : Outline_spec.answer) : line =
  match r with
  | Outline_spec.Refused w ->
    { numbers = [ k ]; name = (match w with
      | Outline_spec.Few_corners -> [ w_refused (); w_few_corners () ] | Outline_spec.Corner_out_of_range -> [ w_refused (); w_corner_out_of_range () ]
      | Outline_spec.Too_wide -> [ w_refused (); w_too_wide () ] | Outline_spec.No_area -> [ w_refused (); w_no_area () ]) }
  | Outline_spec.Area_out_of_range _ -> { name = [ w_refused (); w_area_out_of_range () ]; numbers = [ k ] }
  | Outline_spec.Centre s -> { name = [ w_centre () ]; numbers = [ k; s.centre.cx; s.centre.cy ] }
  | Outline_spec.Zone (s, a, z) -> { name = [ w_zone () ]; numbers = k :: s.centre.cx :: s.centre.cy :: s.shape_area :: a :: scale_numbers s.scales (zone_numbers z []) }
let[@def] rec outline_lines (k : Bigint.t) (l : Outline_spec.answer list) : line list = match l with [] -> [] | r :: rest -> outline_line k r :: outline_lines (Bigint.add k 1Z) rest

let[@def] rec flags (l : bool list) : Bigint.t list = match l with [] -> [] | b :: rest -> flag b :: flags rest

let[@def] lines_of (a : answer) : line list =
  match a with
  | Unreadable -> [ { name = [ w_unreadable () ]; numbers = [] } ]
  | Maps (Bodies_spec.Refused r, _) -> [ reason_line r ]
  | Maps (Bodies_spec.Found _, z) -> { name = [ w_accepted () ]; numbers = [] } :: body_lines 0Z z
  | Shapes l -> { name = [ w_accepted () ]; numbers = [] } :: outline_lines 0Z l
  | Years (Window_spec.Years (from, upto)) -> [ { name = [ w_years () ]; numbers = [ from; upto ] } ]
  | Years (Window_spec.Refused w) ->
    [ { numbers = []; name = (match w with
        | Window_spec.Missing_end -> [ w_refused (); w_missing_end () ] | Window_spec.Not_a_date -> [ w_refused (); w_not_a_date () ] | Window_spec.First_after_last -> [ w_refused (); w_first_after_last () ]
        | Window_spec.No_full_year -> [ w_refused (); w_no_full_year () ] | Window_spec.Not_full_years -> [ w_refused (); w_not_full_years () ]) } ]
  | Circle_is Centre_out_of_range -> [ { name = [ w_refused (); w_centre_out_of_range () ]; numbers = [] } ]
  | Circle_is Area_out_of_range -> [ { name = [ w_refused (); w_area_out_of_range () ]; numbers = [] } ]
  | Circle_is (Circled (s, z, l)) -> [ { name = [ w_circle () ]; numbers = scale_numbers s (zone_numbers z []) }; { name = [ w_inside () ]; numbers = flags l } ]
