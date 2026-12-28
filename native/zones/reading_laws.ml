(* What is read from an input file is what was meant. An input is said here in the words of README.md, with the lines that stand for
   it, and the reading of these lines has to give its values. Nothing here is taken from format_.ml but the reading itself. *)
open Bigint
open Decimal
open Decimal_laws
open Words
open Format_

(* {1 The value of a position}  Of a text of the form in decimal_laws.ml: a whole number times a power of 10. *)

let[@def] size_of (p : parts) = signs p.sign (number p.front * ten (long p.back) + number p.back)
let[@def] power_is (p : parts) = power_of p.power_ - long p.back
let[@def] fair (p : parts) = well p && -400Z <= power_is p && power_is p <= 400Z
(* [x] / [u] is exactly the value of [p]. *)
let[@def] is_value (u : t) (x : t) (p : parts) = let k = power_is p in if k < 0Z then x * ten (~-k) = size_of p * u else x = size_of p * ten k * u
let[@def] read_as (p : parts) : decimal = { size = size_of p; power = power_is p }

let rec (ten_adds @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | ten (a + b) = ten a * ten b && 0Z < ten a} =
  ghost_ (ten_def a; ten_def (a + b); if a = 0Z then () else ten_adds (a - 1Z) b)
[@@decreases if a < 0Z then 0Z else a]
let (position_is @ total) (p : {p : parts | fair p}) : {u : unit | position (text_of p) === Some (read_as p)} =
  ghost_ (fair_def p; value_is p; position_def (text_of p); read_as_def p; size_of_def p; power_is_def p)
let (over_is @ total) (p : parts) (k : {k : t | 0Z <= k && places (read_as p) <= k}) : {u : unit | is_value (ten k) (over k (read_as p)) p && 0Z < ten k} =
  ghost_ (let d = read_as p in read_as_def p; places_def d; over_def k d; is_value_def (ten k) (over k d) p; let e = power_is p in let s = size_of p in ten_adds k 0Z;
    if e < 0Z then begin ten_adds (e + k) (~-e); let _ : {u : unit | s * ten (e + k) * ten (~-e) = s * (ten (e + k) * ten (~-e))} = () in () end
    else begin ten_adds e k; let _ : {u : unit | s * (ten e * ten k) = s * ten e * ten k} = () in () end)
let (places_above @ total) (d : decimal) : {u : unit | 0Z <= places d} = ghost_ (places_def d)
let (count_read @ total) (n : t) : {u : unit | whole (written n []) === Some n && count_of (written n []) === (if 0Z <= n then Some n else None)} = ghost_ (read_back n; count_of_def (written n []))

(* {1 Lines} *)

(* Neither a line feed nor a return. *)
let[@def] rec clean (l : text) = match l with [] -> true | c :: rest -> not (Stdlib.( = ) c 10) && not (Stdlib.( = ) c 13) && clean rest
let[@def] rec all_clean (l : lines) = match l with [] -> true | x :: rest -> clean x && all_clean rest
(* Each line ends with a line feed, or with a return and a line feed. *)
let[@def] rec file_text (returns : bool) (l : lines) : text = match l with [] -> [] | x :: rest -> join x (if returns then 13 :: 10 :: file_text returns rest else 10 :: file_text returns rest)

let rec (turned @ total) (l : text) (onto : text) : {u : unit | backwards (backwards l onto) [] === backwards onto l} =
  ghost_ (backwards_def l onto; backwards_def onto l; match l with [] -> () | c :: rest -> turned rest (c :: onto); backwards_def (c :: onto) rest)
let[@def] returned (l : text) = match l with 13 :: _ -> true | _ -> false
let rec (over_line @ total) (x : {x : text | clean x}) (back : {b : text | not (returned b)}) (rest : text) :
    {u : unit | split (join x rest) back === split rest (backwards x back) && not (returned (backwards x back))} =
  ghost_ (clean_def x; join_def x rest; backwards_def x back; split_def (join x rest) back; match x with [] -> () | c :: more -> returned_def (c :: back); over_line more (c :: back) rest)
let rec (lines_back @ total) (returns : bool) (l : {l : lines | all_clean l}) : {u : unit | split (file_text returns l) [] === l} =
  ghost_ (file_text_def returns l; all_clean_def l; split_def [] [];
    match l with
    | [] -> ()
    | x :: rest ->
      let later = file_text returns rest in let feed = 10 :: later in let b = backwards x [] in
      returned_def []; returned_def b; lines_back returns rest; turned x []; backwards_def [] x; line_of_def b; line_of_def (13 :: b); split_def feed b; split_def feed (13 :: b); split_def (13 :: feed) b;
      over_line x [] (if returns then 13 :: feed else feed))

let rec (uncut_clean @ total) (w : {w : text | Print_laws.no_cut w}) : {u : unit | clean w} = ghost_ (Print_laws.no_cut_def w; clean_def w; match w with [] -> () | _ :: rest -> uncut_clean rest)
let (written_clean @ total) (v : t) : {u : unit | clean (written v [])} = ghost_ (Print_laws.written_put v []; uncut_clean (written v []))
let rec (join_clean @ total) (l : {l : text | all_digits l}) (rest : text) : {u : unit | Stdlib.( = ) (clean (join l rest)) (clean rest)} =
  ghost_ (all_digits_def l; join_def l rest; clean_def (join l rest); match l with [] -> () | _ :: more -> join_clean more rest)
let (sign_clean @ total) (s : sign) (l : text) : {u : unit | Stdlib.( = ) (clean (put_sign s l)) (clean l)} = ghost_ (put_sign_def s l; clean_def (45 :: l); clean_def (43 :: l))
let (text_clean @ total) (p : {p : parts | fair p}) : {u : unit | clean (text_of p)} =
  ghost_ (fair_def p; well_def p; text_of_def p; power_well_def p.power_; power_text_def p.power_; clean_def [];
    (match p.power_ with No_power -> () | Power (e, s, k) -> join_nothing k; join_clean k []; sign_clean s k; clean_def (e :: put_sign s k));
    let tail = power_text p.power_ in join_clean p.back tail; let rest = if p.point then 46 :: join p.back tail else tail in clean_def (46 :: join p.back tail); join_clean p.front rest; sign_clean p.sign (join p.front rest))

(* {1 The words} *)

let rec (same_is @ total) (a : text) (b : text) : {u : unit | Stdlib.( = ) (same a b) (a === b)} = ghost_ (same_def a b; match a, b with _ :: a, _ :: b -> same_is a b | _ -> ())

let[@def] round_word (r : Zone_spec.round) : text = match r with Zone_spec.No_round -> w_none () | Zone_spec.Second -> w_second () | Zone_spec.Whole -> w_whole ()
let[@def] prefer_word (r : Outline_spec.prefer) : text = match r with Outline_spec.Stored -> w_stored () | Outline_spec.Shape -> w_shape ()
let[@def] partly_word (r : Window_spec.partly) : text = match r with Window_spec.Accept -> w_accept () | Window_spec.Whole -> w_whole () | Window_spec.Refuse -> w_refuse ()
let[@def] years_word (r : Maps_spec.years) : text = match r with Maps_spec.All -> w_all () | Maps_spec.But_last -> w_but_last ()
let[@def] gap_word (r : Maps_spec.gap) : text = match r with Maps_spec.Ignore -> w_ignore () | Maps_spec.Strict -> w_strict ()
let[@def] join_word (r : Walk_spec.join) : text = match r with Walk_spec.Corner -> written 8Z [] | Walk_spec.Side -> written 4Z []

let (round_read @ total) (r : Zone_spec.round) : {u : unit | round_of (round_word r) === Some r && clean (round_word r)} =
  ghost_ (let w = round_word r in round_word_def r; round_of_def w; same_is w (w_none ()); same_is w (w_second ()); same_is w (w_whole ()); w_none_def (); w_second_def (); w_whole_def (); Print_laws.input_words (); uncut_clean w)
let (prefer_read @ total) (r : Outline_spec.prefer) : {u : unit | prefer_of (prefer_word r) === Some r && clean (prefer_word r)} =
  ghost_ (let w = prefer_word r in prefer_word_def r; prefer_of_def w; same_is w (w_stored ()); same_is w (w_shape ()); w_stored_def (); w_shape_def (); Print_laws.input_words (); uncut_clean w)
let (partly_read @ total) (r : Window_spec.partly) : {u : unit | partly_of (partly_word r) === Some r && clean (partly_word r)} =
  ghost_ (let w = partly_word r in partly_word_def r; partly_of_def w; same_is w (w_accept ()); same_is w (w_whole ()); same_is w (w_refuse ()); w_accept_def (); w_whole_def (); w_refuse_def (); Print_laws.input_words (); uncut_clean w)
let (years_read @ total) (r : Maps_spec.years) : {u : unit | years_of (years_word r) === Some r && clean (years_word r)} =
  ghost_ (let w = years_word r in years_word_def r; years_of_def w; same_is w (w_all ()); same_is w (w_but_last ()); w_all_def (); w_but_last_def (); Print_laws.input_words (); uncut_clean w)
let (gap_read @ total) (r : Maps_spec.gap) : {u : unit | gap_of (gap_word r) === Some r && clean (gap_word r)} =
  ghost_ (let w = gap_word r in gap_word_def r; gap_of_def w; same_is w (w_ignore ()); same_is w (w_strict ()); w_ignore_def (); w_strict_def (); Print_laws.input_words (); uncut_clean w)
let (join_read @ total) (r : Walk_spec.join) : {u : unit | join_of (join_word r) === Some r && clean (join_word r)} =
  ghost_ (join_word_def r; join_of_def (join_word r); read_back 8Z; read_back 4Z; written_clean 8Z; written_clean 4Z)

(* {1 Corners, rings and parts} *)

type spot = { east : parts; north : parts }
let[@def] rec spots (l : spot list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + spots rest
let[@def] rec rings_in (l : spot list list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + rings_in rest
let[@def] rec parts_in (l : spot list list list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + parts_in rest
let[@def] rec fair_spots (l : spot list) = match l with [] -> true | p :: rest -> fair p.east && fair p.north && fair_spots rest
let[@def] rec fair_rings (l : spot list list) = match l with [] -> true | r :: rest -> fair_spots r && fair_rings rest
let[@def] rec fair_parts (l : spot list list list) = match l with [] -> true | p :: rest -> fair_rings p && fair_parts rest

(* Their lines, and then [rest]. *)
let[@def] rec spot_lines (l : spot list) (rest : lines) : lines = match l with [] -> rest | p :: more -> text_of p.east :: text_of p.north :: spot_lines more rest
let[@def] rec ring_lines (l : spot list list) (rest : lines) : lines = match l with [] -> rest | r :: more -> written (spots r) [] :: spot_lines r (ring_lines more rest)
let[@def] rec part_lines (l : spot list list list) (rest : lines) : lines = match l with [] -> rest | p :: more -> written (rings_in p) [] :: ring_lines p (part_lines more rest)

(* The corners over [u] have the values that were written, one by one. *)
let[@def] rec ring_is (u : t) (l : spot list) (r : Outline_spec.ring) =
  match l, r with [], [] -> true | p :: l, q :: r -> is_value u q.x p.east && is_value u q.y p.north && ring_is u l r | _ -> false
let[@def] rec part_is (u : t) (l : spot list list) (r : Outline_spec.part) = match l, r with [], [] -> true | p :: l, q :: r -> ring_is u p q && part_is u l r | _ -> false
let[@def] rec shape_is (u : t) (l : spot list list list) (r : Outline_spec.part list) = match l, r with [], [] -> true | p :: l, q :: r -> part_is u p q && shape_is u l r | _ -> false

let[@def] rec points (l : spot list) : point list = match l with [] -> [] | p :: rest -> { px = read_as p.east; py = read_as p.north } :: points rest
let[@def] rec point_rings (l : spot list list) : point list list = match l with [] -> [] | r :: rest -> points r :: point_rings rest
let[@def] rec point_parts (l : spot list list list) : raw = match l with [] -> [] | p :: rest -> point_rings p :: point_parts rest

let rec (spots_read @ total) (l : {l : spot list | fair_spots l}) (rest : lines) :
    {u : unit | points_of (spots l) (spot_lines l rest) === Some { got = points l; left = rest } && 0Z <= spots l && Stdlib.( = ) (all_clean (spot_lines l rest)) (all_clean rest)} =
  ghost_ (spots_def l; fair_spots_def l; spot_lines_def l rest; points_def l; points_of_def (spots l) (spot_lines l rest);
    match l with
    | [] -> ()
    | p :: more -> spots_read more rest; position_is p.east; position_is p.north; text_clean p.east; text_clean p.north; let later = spot_lines more rest in
      all_clean_def (text_of p.east :: text_of p.north :: later); all_clean_def (text_of p.north :: later))
let rec (rings_read @ total) (l : {l : spot list list | fair_rings l}) (rest : lines) :
    {u : unit | rings_of (rings_in l) (ring_lines l rest) === Some { rings = point_rings l; after_rings = rest } && 0Z <= rings_in l && Stdlib.( = ) (all_clean (ring_lines l rest)) (all_clean rest)} =
  ghost_ (rings_in_def l; fair_rings_def l; ring_lines_def l rest; point_rings_def l; rings_of_def (rings_in l) (ring_lines l rest);
    match l with
    | [] -> ()
    | r :: more -> rings_read more rest; let later = ring_lines more rest in spots_read r later; count_read (spots r); written_clean (spots r); all_clean_def (written (spots r) [] :: spot_lines r later))
let rec (parts_read @ total) (l : {l : spot list list list | fair_parts l}) (rest : lines) :
    {u : unit | parts_of (parts_in l) (part_lines l rest) === Some { raw = point_parts l; next = rest } && 0Z <= parts_in l && Stdlib.( = ) (all_clean (part_lines l rest)) (all_clean rest)} =
  ghost_ (parts_in_def l; fair_parts_def l; part_lines_def l rest; point_parts_def l; parts_of_def (parts_in l) (part_lines l rest);
    match l with
    | [] -> ()
    | r :: more -> parts_read more rest; let later = part_lines more rest in rings_read r later; count_read (rings_in r); written_clean (rings_in r); all_clean_def (written (rings_in r) [] :: ring_lines r later))

let (most_is @ total) (a : t) (b : t) : {u : unit | a <= most a b && b <= most a b} = ghost_ (most_def a b)
let rec (ring_valued @ total) (l : spot list) (k : {k : t | 0Z <= k && most_places (points l) <= k}) : {u : unit | ring_is (ten k) l (corners_of k (points l))} =
  ghost_ (points_def l; most_places_def (points l); corners_of_def k (points l); ring_is_def (ten k) l (corners_of k (points l));
    match l with
    | [] -> ()
    | p :: rest -> let a = read_as p.east in let b = read_as p.north in most_is (places a) (places b); most_is (most (places a) (places b)) (most_places (points rest));
      corner_of_def k { px = a; py = b }; over_is p.east k; over_is p.north k; ring_valued rest k)
let rec (part_valued @ total) (l : spot list list) (k : {k : t | 0Z <= k && places_rings (point_rings l) <= k}) : {u : unit | part_is (ten k) l (rings_over k (point_rings l))} =
  ghost_ (point_rings_def l; places_rings_def (point_rings l); rings_over_def k (point_rings l); part_is_def (ten k) l (rings_over k (point_rings l));
    match l with [] -> () | r :: rest -> most_is (most_places (points r)) (places_rings (point_rings rest)); ring_valued r k; part_valued rest k)
let rec (shape_valued @ total) (l : spot list list list) (k : {k : t | 0Z <= k && places_parts (point_parts l) <= k}) : {u : unit | shape_is (ten k) l (parts_over k (point_parts l))} =
  ghost_ (point_parts_def l; places_parts_def (point_parts l); parts_over_def k (point_parts l); shape_is_def (ten k) l (parts_over k (point_parts l));
    match l with [] -> () | r :: rest -> most_is (places_rings (point_rings r)) (places_parts (point_parts rest)); part_valued r k; shape_valued rest k)
let rec (places_not_below @ total) (l : raw) : {u : unit | 0Z <= places_parts l} = ghost_ (places_parts_def l; match l with [] -> () | p :: rest -> places_not_below rest; most_is (places_rings p) (places_parts rest))
let rec (most_not_below @ total) (l : point list) : {u : unit | 0Z <= most_places l} = ghost_ (most_places_def l; match l with [] -> () | p :: rest -> most_not_below rest; most_is (most (places p.px) (places p.py)) (most_places rest))

(* {1 Outlines} *)

(* For a watershed the lines 2 to 4 are any text. A stored area is a text, or there is none. *)
type kind = Centre_only of text * text * text | With_zone of Outline_spec.prefer * text option * Zone_spec.round
type told_outline = { kind : kind; shape : spot list list list }
let[@def] kind_right (k : kind) = match k with Centre_only (a, b, c) -> clean a && clean b && clean c | With_zone (_, Some a, _) -> clean a | With_zone (_, None, _) -> true
let[@def] rec outlines_right (l : told_outline list) = match l with [] -> true | o :: rest -> kind_right o.kind && fair_parts o.shape && outlines_right rest
let[@def] stored_line (s : text option) : text = match s with None -> [ 45 ] | Some a -> 61 :: a
(* The four lines before the shape. *)
let[@def] kind_lines (k : kind) (shape : lines) : lines =
  match k with
  | Centre_only (a, b, c) -> w_watershed () :: a :: b :: c :: shape
  | With_zone (prefer, stored, round) -> w_body () :: prefer_word prefer :: round_word round :: stored_line stored :: shape
let[@def] rec outline_lines (l : told_outline list) : lines = match l with [] -> [] | o :: rest -> kind_lines o.kind (written (parts_in o.shape) [] :: part_lines o.shape (outline_lines rest))
let[@def] rec outlines_in (l : told_outline list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + outlines_in rest

let[@def] stored_is (s : text option) (r : Outline_spec.stored) : bool @ ghost =
  ghost_ (match s with
  | None -> r === Outline_spec.No_number
  | Some a -> (match stored_area a with None -> r === Outline_spec.No_number | Some v -> r === Outline_spec.Area v))
let[@def] wanted_is (k : kind) (w : Outline_spec.wanted) : bool @ ghost =
  ghost_ (match k, w with
  | Centre_only _, Outline_spec.Watershed -> true
  | With_zone (prefer, stored, round), Outline_spec.Body (p, s, r) -> p === prefer && stored_is stored s && r === round
  | _ -> false)
let[@def] rec outlines_are (l : told_outline list) (r : outline list) : bool @ ghost =
  ghost_ (match l, r with [], [] -> true | o :: l, q :: r -> 0Z < q.over_ && wanted_is o.kind q.wanted && shape_is q.over_ o.shape q.parts && outlines_are l r | _ -> false)

let (stored_read @ total) (s : text option) : {u : unit | match stored_of (stored_line s) with Some r -> stored_is s r | None -> false} =
  ghost_ (stored_line_def s; stored_of_def (stored_line s); match stored_of (stored_line s) with Some r -> stored_is_def s r | None -> ())
let (kind_clean @ total) (k : {k : kind | kind_right k}) (shape : lines) : {u : unit | Stdlib.( = ) (all_clean (kind_lines k shape)) (all_clean shape)} =
  ghost_ (kind_lines_def k shape; kind_right_def k; Print_laws.input_words (); clean_def [];
    let four (a : text) (b : text) (c : text) (d : text) : {u : unit | Stdlib.( = ) (all_clean (a :: b :: c :: d :: shape)) (clean a && clean b && clean c && clean d && all_clean shape)} =
      all_clean_def (a :: b :: c :: d :: shape); all_clean_def (b :: c :: d :: shape); all_clean_def (c :: d :: shape); all_clean_def (d :: shape) in
    match k with
    | Centre_only (a, b, c) -> uncut_clean (w_watershed ()); four (w_watershed ()) a b c
    | With_zone (prefer, stored, round) -> uncut_clean (w_body ()); prefer_read prefer; round_read round; let s = stored_line stored in stored_line_def stored; clean_def s; four (w_body ()) (prefer_word prefer) (round_word round) s)
let (body_differs @ total) () : {u : unit | not (same (w_body ()) (w_watershed ())) && same (w_body ()) (w_body ()) && same (w_watershed ()) (w_watershed ())} =
  ghost_ (same_is (w_body ()) (w_watershed ()); same_is (w_body ()) (w_body ()); same_is (w_watershed ()) (w_watershed ()); w_watershed_def (); w_body_def ())
let rec (outlines_read @ total) (l : {l : told_outline list | outlines_right l}) :
    {u : unit | (match outlines_of (outlines_in l) (outline_lines l) with Some r -> outlines_are l r | None -> false) && 0Z <= outlines_in l && all_clean (outline_lines l)} =
  ghost_ (outlines_right_def l; outline_lines_def l; outlines_in_def l; outlines_of_def (outlines_in l) (outline_lines l); all_clean_def [];
    match l with
    | [] -> outlines_are_def [] []
    | o :: more ->
      outlines_read more; let later = outline_lines more in parts_read o.shape later; count_read (parts_in o.shape); written_clean (parts_in o.shape);
      let shape = written (parts_in o.shape) [] :: part_lines o.shape later in all_clean_def shape; kind_clean o.kind shape; kind_lines_def o.kind shape; body_differs ();
      let raw = point_parts o.shape in let k = places_parts raw in places_not_below raw; shape_valued o.shape k; ten_adds k 0Z;
      match outlines_of (outlines_in more) later with
      | None -> ()
      | Some r ->
        let done_ (wanted : {w : Outline_spec.wanted | wanted_is o.kind w}) : {u : unit | outlines_are l ({ wanted; over_ = ten k; parts = parts_over k raw } :: r)} =
          outlines_are_def l ({ wanted; over_ = ten k; parts = parts_over k raw } :: r) in
        match o.kind with
        | Centre_only _ -> wanted_is_def o.kind Outline_spec.Watershed; done_ Outline_spec.Watershed
        | With_zone (prefer, stored, round) -> prefer_read prefer; stored_read stored; round_read round;
          (match stored_of (stored_line stored) with
           | Some s -> let w = Outline_spec.Body (prefer, s, round) in wanted_is_def o.kind w; done_ w
           | None -> ()))

(* {1 Maps} *)

type told_maps = {
  t_rows : t; t_cols : t; t_x0 : parts; t_y0 : parts; t_dx : parts; t_dy : parts; t_years : Maps_spec.years; t_gap : Maps_spec.gap; t_join : Walk_spec.join;
  t_least : t; t_round : Zone_spec.round; t_areas : t list }
let[@def] rec many_areas (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_areas rest
let[@def] maps_right (m : told_maps) = fair m.t_x0 && fair m.t_y0 && fair m.t_dx && fair m.t_dy && many_areas m.t_areas <= 4_000_000_000_000_000_000Z
let[@def] rec area_lines (l : t list) : lines = match l with [] -> [] | a :: rest -> written a [] :: area_lines rest
let[@def] maps_lines (m : told_maps) : lines =
  written m.t_rows [] :: written m.t_cols [] :: text_of m.t_x0 :: text_of m.t_y0 :: text_of m.t_dx :: text_of m.t_dy :: years_word m.t_years :: gap_word m.t_gap :: join_word m.t_join
  :: written m.t_least [] :: round_word m.t_round :: area_lines m.t_areas
(* A number from 0 to 10^15 is read as itself, and any other as one that is not in this range. *)
let[@def] int_is (v : t) (n : int) = if 0Z <= v && v <= 1_000_000_000_000_000Z then of_int n = v else of_int n < 0Z || 1_000_000_000_000_000Z < of_int n
let[@def] rec areas_are (l : t list) (r : int list) = match l, r with [], [] -> true | v :: l, n :: r -> int_is v n && areas_are l r | _ -> false
let[@def] maps_are (m : told_maps) (h : head) : bool @ ghost =
  ghost_ (0Z < h.unit_of && int_is m.t_rows h.rows && int_is m.t_cols h.cols && is_value h.unit_of h.x0 m.t_x0 && is_value h.unit_of h.y0 m.t_y0 && is_value h.unit_of h.dx m.t_dx && is_value h.unit_of h.dy m.t_dy
    && h.years === m.t_years && h.gap === m.t_gap && h.join === m.t_join && h.least = m.t_least && h.round === m.t_round && areas_are m.t_areas h.areas)

let (small_is @ total) (v : t) : {u : unit | int_is v (small v)} = ghost_ (int_is_def v (small v); small_def v)
let rec (areas_read @ total) (l : t list) :
    {u : unit | (match areas_of (area_lines l) with Some r -> areas_are l r && size r = many_areas l | None -> false) && all_clean (area_lines l)} =
  ghost_ (area_lines_def l; areas_of_def (area_lines l); many_areas_def l; all_clean_def (area_lines l);
    match l with
    | [] -> areas_are_def [] []; size_def []
    | a :: rest -> areas_read rest; read_back a; written_clean a; small_is a; (match areas_of (area_lines rest) with Some r -> areas_are_def l (small a :: r); size_def (small a :: r) | None -> ()))
let (maps_read @ total) (m : {m : told_maps | maps_right m}) :
    {u : unit | (match head_of (maps_lines m) with Some h -> maps_are m h | None -> false) && all_clean (maps_lines m)} =
  ghost_ (maps_right_def m; maps_lines_def m; head_of_def (maps_lines m); read_back m.t_rows; read_back m.t_cols; read_back m.t_least; position_is m.t_x0; position_is m.t_y0; position_is m.t_dx; position_is m.t_dy;
    years_read m.t_years; gap_read m.t_gap; join_read m.t_join; round_read m.t_round; areas_read m.t_areas; small_is m.t_rows; small_is m.t_cols;
    let a = places (read_as m.t_x0) in let b = places (read_as m.t_y0) in let c = places (read_as m.t_dx) in let d = places (read_as m.t_dy) in
    most_is a b; most_is c d; most_is (most a b) (most c d); let k = most (most a b) (most c d) in places_above (read_as m.t_x0); over_is m.t_x0 k; over_is m.t_y0 k; over_is m.t_dx k; over_is m.t_dy k;
    (match head_of (maps_lines m) with Some h -> maps_are_def m h | None -> ());
    written_clean m.t_rows; written_clean m.t_cols; written_clean m.t_least; text_clean m.t_x0; text_clean m.t_y0; text_clean m.t_dx; text_clean m.t_dy;
    let l11 = area_lines m.t_areas in let l10 = round_word m.t_round :: l11 in let l9 = written m.t_least [] :: l10 in let l8 = join_word m.t_join :: l9 in let l7 = gap_word m.t_gap :: l8 in
    let l6 = years_word m.t_years :: l7 in let l5 = text_of m.t_dy :: l6 in let l4 = text_of m.t_dx :: l5 in let l3 = text_of m.t_y0 :: l4 in let l2 = text_of m.t_x0 :: l3 in let l1 = written m.t_cols [] :: l2 in
    all_clean_def (written m.t_rows [] :: l1); all_clean_def l1; all_clean_def l2; all_clean_def l3; all_clean_def l4; all_clean_def l5; all_clean_def l6; all_clean_def l7; all_clean_def l8; all_clean_def l9; all_clean_def l10)

(* {1 A window and a circle} *)

let[@def] year_line (y : Window_spec.start) : text = match y with Window_spec.No_year -> w_none () | Window_spec.Year y -> written y []
let[@def] end_lines (e : Window_spec.end_) (rest : lines) : lines =
  match e.date with
  | Window_spec.Date d -> written d.year [] :: written d.month [] :: written d.day [] :: year_line e.in_year :: rest
  | Window_spec.No_date -> w_none () :: w_none () :: w_none () :: year_line e.in_year :: rest
type told_circle = { t_cx : t; t_cy : t; t_area : t; t_how : Zone_spec.round; t_points : spot list }
let[@def] circle_lines (c : told_circle) : lines = written c.t_cx [] :: written c.t_cy [] :: written c.t_area [] :: round_word c.t_how :: written (spots c.t_points) [] :: spot_lines c.t_points []
let[@def] circle_is (c : told_circle) (r : circle) : bool @ ghost =
  ghost_ (r.cx = c.t_cx && r.cy = c.t_cy && r.area = c.t_area && r.round_ === c.t_how && 0Z < r.over_points && ring_is r.over_points c.t_points r.asked)

let (none_read @ total) () : {u : unit | given (w_none ()) === Absent && clean (w_none ())} = ghost_ (given_def (w_none ()); same_is (w_none ()) (w_none ()); Print_laws.input_words (); uncut_clean (w_none ()))
let (given_read @ total) (v : t) : {u : unit | given (written v []) === Given v && clean (written v [])} =
  ghost_ (let w = written v [] in given_def w; read_back v; written_clean v; same_is w (w_none ()); w_none_def (); whole_def w; signed_def w; digits_def 0Z 0Z w; is_digit_def 110)
let (year_read @ total) (y : Window_spec.start) : {u : unit | given (year_line y) === (match y with Window_spec.No_year -> Absent | Window_spec.Year y -> Given y) && clean (year_line y)} =
  ghost_ (year_line_def y; none_read (); match y with Window_spec.Year y -> given_read y | Window_spec.No_year -> ())
let (end_read @ total) (e : Window_spec.end_) (rest : lines) :
    {u : unit | (match end_lines e rest with y :: m :: d :: alone :: left -> end_of y m d alone === Some e && left === rest | _ -> false) && Stdlib.( = ) (all_clean (end_lines e rest)) (all_clean rest)} =
  ghost_ (end_lines_def e rest; year_read e.in_year; none_read (); let y = year_line e.in_year in let n = w_none () in
    all_clean_def (y :: rest);
    match e.date with
    | Window_spec.Date d -> given_read d.year; given_read d.month; given_read d.day; let a = written d.year [] in let b = written d.month [] in let c = written d.day [] in end_of_def a b c y;
      all_clean_def (a :: b :: c :: y :: rest); all_clean_def (b :: c :: y :: rest); all_clean_def (c :: y :: rest)
    | Window_spec.No_date -> end_of_def n n n y; all_clean_def (n :: n :: n :: y :: rest); all_clean_def (n :: n :: y :: rest); all_clean_def (n :: y :: rest))

(* {1 The whole file} *)

type told = Told_maps of told_maps | Told_outlines of told_outline list | Told_window of Window_spec.end_ * Window_spec.end_ * Window_spec.partly | Told_circle of told_circle
let[@def] told_right (m : told) = match m with Told_maps m -> maps_right m | Told_outlines l -> outlines_right l | Told_window _ -> true | Told_circle c -> fair_spots c.t_points
let[@def] told_lines (m : told) : lines =
  match m with
  | Told_maps m -> w_bodies () :: maps_lines m
  | Told_outlines l -> w_outlines () :: written (outlines_in l) [] :: outline_lines l
  | Told_window (first, last, partly) -> w_window () :: end_lines first (end_lines last [ partly_word partly ])
  | Told_circle c -> w_circle () :: circle_lines c
let[@def] job_is (m : told) (j : job) : bool @ ghost =
  ghost_ (match m, j with
    | Told_maps m, Bodies h -> maps_are m h
    | Told_outlines l, Outlines r -> outlines_are l r
    | Told_window (first, last, partly), Window w -> w.first === first && w.last === last && w.partly === partly
    | Told_circle c, Circle r -> circle_is c r
    | _ -> false)

let (window_read @ total) (first : Window_spec.end_) (last : Window_spec.end_) (partly : Window_spec.partly) :
    {u : unit | job_of (w_window () :: end_lines first (end_lines last [ partly_word partly ])) === Some (Window { first; last; partly }) && all_clean (end_lines first (end_lines last [ partly_word partly ]))} =
  ghost_ (let p = [ partly_word partly ] in let b = end_lines last p in let a = end_lines first b in let w = w_window () in job_of_def (w :: a); end_read first b; end_read last p; partly_read partly; all_clean_def p; all_clean_def [];
    same_is w (w_bodies ()); same_is w (w_outlines ()); same_is w w; w_bodies_def (); w_outlines_def (); w_window_def ())
let (circle_read @ total) (c : {c : told_circle | fair_spots c.t_points}) :
    {u : unit | (match job_of (w_circle () :: circle_lines c) with Some (Circle r) -> circle_is c r | _ -> false) && all_clean (circle_lines c)} =
  ghost_ (let w = w_circle () in let l = circle_lines c in circle_lines_def c; job_of_def (w :: l); same_is w (w_bodies ()); same_is w (w_outlines ()); same_is w (w_window ()); same_is w w; w_bodies_def (); w_outlines_def (); w_window_def (); w_circle_def ();
    read_back c.t_cx; read_back c.t_cy; read_back c.t_area; round_read c.t_how; spots_read c.t_points []; count_read (spots c.t_points); let got = points c.t_points in most_not_below got; let k = most_places got in ring_valued c.t_points k; ten_adds k 0Z;
    circle_is_def c { cx = c.t_cx; cy = c.t_cy; area = c.t_area; round_ = c.t_how; over_points = ten k; asked = corners_of k got };
    written_clean c.t_cx; written_clean c.t_cy; written_clean c.t_area; written_clean (spots c.t_points); all_clean_def [];
    let l4 = written (spots c.t_points) [] :: spot_lines c.t_points [] in let l3 = round_word c.t_how :: l4 in let l2 = written c.t_area [] :: l3 in let l1 = written c.t_cy [] :: l2 in
    all_clean_def l; all_clean_def l1; all_clean_def l2; all_clean_def l3; all_clean_def l4)

(* An input that is written as README.md says is read as what it means. *)
let (read_as_meant @ total) (m : {m : told | told_right m}) (returns : bool) :
    {u : unit | match job_of (split (file_text returns (told_lines m)) []) with Some j -> job_is m j | None -> false} =
  ghost_ (told_right_def m; let l = told_lines m in told_lines_def m; Print_laws.input_words ();
    (match m with
     | Told_maps m -> let w = w_bodies () in maps_read m; job_of_def l; same_is w w; uncut_clean w; all_clean_def l
     | Told_outlines r -> let w = w_outlines () in outlines_read r; job_of_def l; same_is w (w_bodies ()); same_is w w; w_bodies_def (); w_outlines_def (); uncut_clean w; count_read (outlines_in r); written_clean (outlines_in r);
       all_clean_def l; all_clean_def (written (outlines_in r) [] :: outline_lines r)
     | Told_window (first, last, partly) -> window_read first last partly; uncut_clean (w_window ()); all_clean_def l
     | Told_circle c -> circle_read c; uncut_clean (w_circle ()); all_clean_def l);
    lines_back returns l;
    match job_of l with Some j -> job_is_def m j | None -> ())

(* {1 What is not read}  Whatever the lines are: as many corners, rings, parts, outlines and points are read as were announced, and
   a number below 0 is no count. A stored area begins with "=", or there is none and the line is "-". *)

let (count_told @ total) (l : text) : {u : unit | match count_of l with Some n -> 0Z <= n && whole l === Some n | None -> (match whole l with Some n -> n < 0Z | None -> true)} = ghost_ (count_of_def l)
let (stored_told @ total) (l : text) : {u : unit | match stored_of l with None -> (match l with 61 :: _ -> false | _ -> not (l === [ 45 ])) | Some s -> l === [ 45 ] && s === Outline_spec.No_number || (match l with 61 :: a -> stored_is (Some a) s | _ -> false)} =
  ghost_ (stored_of_def l; match l, stored_of l with 61 :: a, Some s -> stored_is_def (Some a) s | _ -> ())
let[@def] rec many_points (l : point list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_points rest
let[@def] rec many_rings (l : point list list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_rings rest
let[@def] rec many_parts (l : raw) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_parts rest
let[@def] rec many_outlines (l : outline list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_outlines rest
let rec (points_counted @ total) (n : {n : t | 0Z <= n}) (l : lines) : {u : unit | match points_of n l with Some p -> many_points p.got = n | None -> true} =
  ghost_ (points_of_def n l; many_points_def []; if n = 0Z then () else match l with
    | x :: y :: rest -> points_counted (n - 1Z) rest; (match position x, position y, points_of (n - 1Z) rest with Some px, Some py, Some p -> many_points_def ({ px; py } :: p.got) | _ -> ())
    | _ -> ())
[@@decreases if n < 0Z then 0Z else n]
let rec (rings_counted @ total) (n : {n : t | 0Z <= n}) (l : lines) : {u : unit | match rings_of n l with Some p -> many_rings p.rings = n | None -> true} =
  ghost_ (rings_of_def n l; many_rings_def []; if n = 0Z then () else match l with
    | [] -> ()
    | count :: rest -> (match count_of count with None -> () | Some c -> (match points_of c rest with None -> () | Some p -> rings_counted (n - 1Z) p.left;
        (match rings_of (n - 1Z) p.left with Some r -> many_rings_def (p.got :: r.rings) | None -> ()))))
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_counted @ total) (n : {n : t | 0Z <= n}) (l : lines) : {u : unit | match parts_of n l with Some p -> many_parts p.raw = n | None -> true} =
  ghost_ (parts_of_def n l; many_parts_def []; if n = 0Z then () else match l with
    | [] -> ()
    | count :: rest -> (match count_of count with None -> () | Some c -> (match rings_of c rest with None -> () | Some p -> parts_counted (n - 1Z) p.after_rings;
        (match parts_of (n - 1Z) p.after_rings with Some r -> many_parts_def (p.rings :: r.raw) | None -> ()))))
[@@decreases if n < 0Z then 0Z else n]
