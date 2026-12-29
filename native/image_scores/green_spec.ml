(* Section 3 of rule_7.md: from the stored bands and quality numbers of the images to the condition of the vegetation. Definition, and also the code. Fractions
   are two whole numbers, the lower one above 0, and nothing is rounded but the answer. *)
open Bigint
open Word_spec
open Asked_spec

type fraction = { top : t; low : t }
let[@def] smaller (p : fraction) (q : fraction) : bool = p.top * q.low < q.top * p.low
let[@def] plus_ (p : fraction) (q : fraction) : fraction = { top = p.top * q.low + q.top * p.low; low = p.low * q.low }

(* {1 One image} *)

(* An image with the first day [f] covers the days f to f + 7. *)
let[@def] earlier (d : t) (e : t) : t = if d < e then d else e
let[@def] later (d : t) (e : t) : t = if d < e then e else d
let[@def] belongs (i : inside) (w : window) (f : t) : bool = match i with Start -> w.from <= f && f < w.behind | Days n -> n <= earlier w.behind (f + 8Z) - later w.from f
let[@def] is_usable (g : green_asked) (v : t) : bool = g.lo <= v && v <= g.hi
(* (u - v) / (u + v), or none. *)
let[@def] index (g : green_asked) (u : t option) (v : t option) : fraction option =
  match u, v with
  | Some u, Some v ->
    if not (is_usable g u && is_usable g v) then None
    else (let s = u + v in if s = 0Z then (if g.zeroed then Some { top = 0Z; low = 1Z } else None) else if s < 0Z then Some { top = v - u; low = 0Z - s } else Some { top = u - v; low = s })
  | _ -> None
(* The first index of an image, or the [second]. *)
let[@def] index_of (g : green_asked) (second : bool) (s : shot) : fraction option = if not second then index g s.near s.red else if g.green then index g s.third s.near else index g s.near s.third
(* The digit of a number that counts [p], which is a power of 2. *)
let[@def] digit_is_1 (v : t) (p : t) : bool = v / p mod 2Z = 1Z
let[@def] is_clear (quality : t option) : bool =
  match quality with None -> false | Some v -> not (digit_is_1 v 4Z) && not (digit_is_1 v 1_024Z) && (if digit_is_1 v 1Z then digit_is_1 v 2Z else not (digit_is_1 v 2Z))
type look = { at : t; clear : bool; value : fraction option }
let[@def] rec looks (g : green_asked) (second : bool) (starts : t list) (l : shot list) : look list =
  match starts, l with f :: later_, s :: r -> { at = f; clear = is_clear s.quality; value = index_of g second s } :: looks g second later_ r | _ -> []

(* {1 The value of a window}  Of some values their number, and their sum for [mean], else the largest. *)

type pool = { held : t; all : fraction }
let[@def] with_value (mean : bool) (p : pool) (v : fraction) : pool =
  if p.held = 0Z then { held = 1Z; all = v } else { held = p.held + 1Z; all = (if mean then plus_ p.all v else if smaller p.all v then v else p.all) }
let[@def] level (mean : bool) (p : pool) : fraction option = if p.held = 0Z then None else if mean then Some { top = p.all.top; low = p.all.low * p.held } else Some p.all
type pools = { of_clear : pool; of_all : pool }
let[@def] rec poured (g : green_asked) (w : window) (l : look list) (p : pools) : pools =
  match l with
  | [] -> p
  | k :: r ->
    poured g w r
      (if belongs g.inside w k.at then (match k.value with Some v -> { of_clear = (if k.clear then with_value g.mean p.of_clear v else p.of_clear); of_all = with_value g.mean p.of_all v } | None -> p) else p)
let[@def] empty (u : unit) : pool = { held = 0Z; all = { top = 0Z; low = 1Z } }
type found = { level_ : fraction option; cloudy : bool }
let[@def] found_in (g : green_asked) (w : window) (l : look list) : found =
  let p = poured g w l { of_clear = empty (); of_all = empty () } in
  match g.clouds with
  | All -> { level_ = level g.mean p.of_all; cloudy = false }
  | Last -> if p.of_clear.held <> 0Z then { level_ = level g.mean p.of_clear; cloudy = false } else { level_ = level g.mean p.of_all; cloudy = p.of_all.held <> 0Z }
  | Never -> { level_ = level g.mean p.of_clear; cloudy = false }

(* {1 The condition of a pixel} *)

(* How many values the range has, the smallest and the largest. *)
type range = { counted : t; smallest : fraction; largest : fraction }
let[@def] widened (r : range) (v : fraction) : range =
  if r.counted = 0Z then { counted = 1Z; smallest = v; largest = v }
  else { counted = r.counted + 1Z; smallest = (if smaller v r.smallest then v else r.smallest); largest = (if smaller r.largest v then v else r.largest) }
let[@def] rec range_over (g : green_asked) (l : look list) (windows : window list) (r : range) : range =
  match windows with
  | [] -> r
  | w :: rest -> let f = found_in g w l in range_over g l rest (match f.level_ with Some v -> if g.leaves && f.cloudy then r else widened r v | None -> r)
let[@def] rec season_of (windows : window list) : window = match windows with [] -> { from = 0Z; behind = 0Z } | w :: r -> (match r with [] -> w | _ :: _ -> season_of r)
(* (v - smallest) / (largest - smallest), and 0 for a value below the smallest and 1 for one above the largest. *)
let[@def] place (v : fraction) (r : range) : fraction =
  let s = r.smallest in let h = r.largest in
  if smaller v s then { top = 0Z; low = 1Z } else if smaller h v then { top = 1Z; low = 1Z }
  else { top = (v.top * s.low - s.top * v.low) * h.low; low = v.low * (h.top * s.low - s.top * h.low) }
let[@def] no_range (u : unit) : range = { counted = 0Z; smallest = { top = 0Z; low = 1Z }; largest = { top = 0Z; low = 1Z } }
type condition = { share : fraction option; by_clouds : bool }
let[@def] condition_of (g : green_asked) (l : look list) : condition =
  let f = found_in g (season_of g.windows) l in
  { share =
      (match f.level_ with
        | None -> None
        | Some v ->
          let r = range_over g l g.windows (no_range ()) in
          if r.counted < g.least_values then None else if not (smaller r.smallest r.largest) then (if g.flat_zero then Some { top = 0Z; low = 1Z } else None) else Some (place v r));
    by_clouds = f.cloudy }
let[@def] lower_one (g : green_asked) (p : fraction option) (q : fraction option) : fraction option =
  match p, q with Some p, Some q -> Some (if smaller q p then q else p) | Some _, None -> if g.both_needed then None else p | None, _ -> if g.both_needed then None else q
let[@def] pixel_condition (g : green_asked) (p : pixel) : condition =
  let c = condition_of g (looks g false g.starts p.shots) in let d = condition_of g (looks g true g.starts p.shots) in { share = lower_one g c.share d.share; by_clouds = c.by_clouds || d.by_clouds }

(* {1 The area}  The sum of weight and condition, the weight of the pixels with a condition, of those of them whose season was cloudy, and of all. *)

type area = { sum_ : fraction; known_ : t; clouded : t; whole : t }
let[@def] with_pixel (y : area) (weight : t) (c : condition) : area =
  match c.share with
  | None -> { sum_ = y.sum_; known_ = y.known_; clouded = y.clouded; whole = y.whole + weight }
  | Some v ->
    { sum_ = { top = y.sum_.top * v.low + weight * v.top * y.sum_.low; low = y.sum_.low * v.low }; known_ = y.known_ + weight; clouded = (if c.by_clouds then y.clouded + weight else y.clouded);
      whole = y.whole + weight }
let[@def] rec over_area (g : green_asked) (l : pixel list) (y : area) : area = match l with [] -> y | p :: r -> over_area g r (with_pixel y p.weight (pixel_condition g p))
let[@def] rounded (half_up : bool) (top : t) (low : t) : t = if half_up then Cell_spec.nearest top low else top / low
let[@def] green_figures (g : green_asked) : t option list =
  let y = over_area g g.pixels { sum_ = { top = 0Z; low = 1Z }; known_ = 0Z; clouded = 0Z; whole = 0Z } in
  if y.known_ = 0Z then (match g.gone with Always -> [ Some 0Z; Some 0Z; Some 0Z; Some 0Z ] | Leave | Zero -> [ None; Some 1Z; Some 0Z; Some 0Z ])
  else [ Some (rounded g.half_up (100Z * y.sum_.top * g.green_scale.a) (y.sum_.low * (match g.gone with Leave -> y.known_ | Zero | Always -> y.whole) * g.green_scale.b)); Some 0Z; Some y.known_; Some y.clouded ]
