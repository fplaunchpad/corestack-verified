(* Laws for a reader about one image and about what is asked of a question, next to those of reader_laws.ml: the value of an image between the cells, what an image adds to a window, which
   cells have to be in the block, and that a question that is not refused is one that the theorems in lean speak of. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Pet_spec
open Bounds_spec

(* {1 The value of an image} *)

(* The stored number of a cell when it is from [lo] to [hi]. *)
let[@def] held (c : pet) (l : t option list) (column : t) (row : t) : t option =
  match stored_at c.block l column row with None -> None | Some v -> if c.lo <= v && v <= c.hi then Some v else None
let[@def] part (v : t option) (q : t) : t = match v with None -> 0Z | Some _ -> q
let[@def] drawn (v : t option) (q : t) : t = match v with None -> 0Z | Some v -> q * v
(* The pixel is [right] of [column_whole] to the right of the left centres, and [down_part] of [row_whole] below the upper ones. Each cell has the area on the other side of the pixel. *)
let[@def] line_low (c : pet) (p : site) (l : t option list) (right : t) : t =
  let k = left_column p in let r = upper_row p in let left = column_whole p - right in let down = down_part p in let up = row_whole p - down in
  part (held c l k (r + 1Z)) (left * down) + part (held c l (k + 1Z) (r + 1Z)) (right * down) + part (held c l k r) (left * up) + part (held c l (k + 1Z) r) (right * up)
let[@def] line_top (c : pet) (p : site) (l : t option list) (right : t) : t =
  let k = left_column p in let r = upper_row p in let left = column_whole p - right in let down = down_part p in let up = row_whole p - down in
  drawn (held c l k (r + 1Z)) (left * down) + drawn (held c l (k + 1Z) (r + 1Z)) (right * down) + drawn (held c l k r) (left * up) + drawn (held c l (k + 1Z) r) (right * up)
let[@def] is_line (c : pet) (p : site) (l : t option list) (right : t) (f : Frac_spec.frac) : bool = f.Frac_spec.top = line_top c p l right && f.Frac_spec.low = line_low c p l right
let (held_is @ total) (c : pet) (l : t option list) (column : t) (row : t) : {u : unit | held c l column row === Value_spec.valid c.lo c.hi (stored_at c.block l column row)} =
  held_def c l column row; Value_spec.valid_def c.lo c.hi (stored_at c.block l column row)
(* An image with all its cells has the sum of part times number over the sum of the parts, at the lower bound of the column and at the upper one. An image with a gap has the same two values over the
   cells that are there, the smaller one first. *)
let (value_on_line @ total) (c : pet) (p : {p : site | 1Z <= p.under && not (is_open p)}) (l : t option list) :
    {u : unit | match Reader_laws.value_in c p l with
      | None -> true
      | Some v ->
        let a = right_low p in let b = right_high p in
        (is_line c p l a v.two.small && is_line c p l b v.two.large) || (not v.whole && is_line c p l b v.two.small && is_line c p l a v.two.large && v.two.small.Frac_spec.top * v.two.large.Frac_spec.low <= v.two.large.Frac_spec.top * v.two.small.Frac_spec.low)} =
  Pet_laws.placed_is p; Reader_laws.value_in_def c p l; let v = four_of c p l in four_of_def c p l; let k = left_column p in let r = upper_row p in held_is c l k (r + 1Z); held_is c l (k + 1Z) (r + 1Z); held_is c l k r; held_is c l (k + 1Z) r;
  let s = { Line_plain.lower_left = held c l k (r + 1Z); lower_right = held c l (k + 1Z) (r + 1Z); upper_left = held c l k r; upper_right = held c l (k + 1Z) r; days = 0Z; span = 1Z } in
  Pet_laws.is_share_def c v s; Pet_laws.value_is c p v s; Pet_laws.ways_are p;
  let one (right : t) (f : Frac_spec.frac) : {u : unit | Pet_laws.same f (Line_plain.value_at (Pet_laws.way_of p right) s) === is_line c p l right f} =
    let w = Pet_laws.way_of p right in Pet_laws.way_of_def p right; Line_plain.value_at_def w s; Line_plain.cells_def w s; Pet_laws.same_def f (Line_plain.value_at w s); is_line_def c p l right f; line_low_def c p l right; line_top_def c p l right;
    let left = column_whole p - right in let down = down_part p in let up = row_whole p - down in
    let k4 = { Line_plain.counts = right * up; number = s.Line_plain.upper_right } in let k3 = { Line_plain.counts = left * up; number = s.Line_plain.upper_left } in
    let k2 = { Line_plain.counts = right * down; number = s.Line_plain.lower_right } in let k1 = { Line_plain.counts = left * down; number = s.Line_plain.lower_left } in
    let l3 = [ k4 ] in let l2 = k3 :: l3 in let l1 = k2 :: l2 in let l0 = k1 :: l1 in
    Line_plain.counted_def l0; Line_plain.counted_def l1; Line_plain.counted_def l2; Line_plain.counted_def l3; Line_plain.counted_def []; Line_plain.drawn_def l0; Line_plain.drawn_def l1; Line_plain.drawn_def l2; Line_plain.drawn_def l3; Line_plain.drawn_def [];
    part_def s.Line_plain.lower_left (left * down); part_def s.Line_plain.lower_right (right * down); part_def s.Line_plain.upper_left (left * up); part_def s.Line_plain.upper_right (right * up);
    drawn_def s.Line_plain.lower_left (left * down); drawn_def s.Line_plain.lower_right (right * down); drawn_def s.Line_plain.upper_left (left * up); drawn_def s.Line_plain.upper_right (right * up) in
  match Reader_laws.value_in c p l with
  | None -> ()
  | Some y ->
    let a = right_low p in let b = right_high p in let m = Line_plain.value_at (Pet_laws.way_of p a) s in let n = Line_plain.value_at (Pet_laws.way_of p b) s in
    one a y.two.small; one b y.two.large; one b y.two.small; one a y.two.large; Line_plain.smaller_def m n; Line_plain.larger_def m n; Line_plain.at_most_def m n;
    Pet_laws.same_def y.two.small m; Pet_laws.same_def y.two.large n; Pet_laws.same_def y.two.small n; Pet_laws.same_def y.two.large m; Pet_laws.same_def y.two.small (Line_plain.smaller m n); Pet_laws.same_def y.two.large (Line_plain.larger m n)

(* {1 What an image adds} *)

(* An image alone adds its value times the days that count, over the days that it has, at both bounds. With shot_adds the sums of a window are those of its images. *)
let (alone_adds @ total) (c : pet) (p : site) (w : Window_spec.window) (whole : bool) (s : shot) :
    {u : unit | let days = Month_spec.days_counted (by_number c) w { Month_spec.first_ = s.day; value_ = None; span = s.span } in
      Reader_laws.sums_of c p w whole [ s ] ===
        (match Reader_laws.value_in c p s.stored with
          | Some v when days <> 0Z && v.whole === whole -> { small = { Frac_spec.top = v.two.small.Frac_spec.top * days; low = v.two.small.Frac_spec.low * s.span }; large = { Frac_spec.top = v.two.large.Frac_spec.top * days; low = v.two.large.Frac_spec.low * s.span } }
          | _ -> { small = { Frac_spec.top = 0Z; low = 1Z }; large = { Frac_spec.top = 0Z; low = 1Z } })} =
  let o = [ s ] in let y = cell_weights p (right_low p) in let z = cell_weights p (right_high p) in Reader_laws.sums_of_def c p w whole o; Reader_laws.value_in_def c p s.stored; seen_of_def c p o; all_seen_def c p y z o; all_seen_def c p y z [];
  let k = seen_of c p o in shares_def c w whole k; shares_def c w whole []; Frac_spec.whole_def 0Z; let zero = Frac_spec.whole 0Z in let by = by_number c in let m = { Month_spec.first_ = s.day; value_ = None; span = s.span } in
  match k with
  | x :: _ ->
    marked_def x; Month_spec.days_counted_def by w m; Month_spec.days_counted_def by w (marked x); Month_spec.shared_days_def w m; Month_spec.shared_days_def w (marked x); let days = Month_spec.days_counted by w m in
    (match x.value with
      | Some v ->
        Frac_spec.sum_of_def zero { Frac_spec.top = v.two.small.Frac_spec.top * days; low = v.two.small.Frac_spec.low * x.long }; Frac_spec.sum_of_def zero { Frac_spec.top = v.two.large.Frac_spec.top * days; low = v.two.large.Frac_spec.low * x.long }
      | None -> ())
  | [] -> ()

(* {1 What is asked of a question} *)

(* A question that is not refused, with a decided column, has each cell that counts in its block. So [stored_at] is None for such a cell only where the block has the mark. *)
let (cells_there @ total) (c : {c : pet | refusal c = 0Z && not (is_open (place_of c.spot))}) :
    {u : unit | let p = place_of c.spot in let b = c.block in let k = left_column p in let r = upper_row p in
      has_cell b k r && (right_high p = 0Z || has_cell b (k + 1Z) r) && (down_part p = 0Z || has_cell b k (r + 1Z)) && (right_high p = 0Z || down_part p = 0Z || has_cell b (k + 1Z) (r + 1Z))} =
  refusal_def c; has_all_def c.block (place_of c.spot)
(* Such a question is one that figure_right, figure_open and value_right in lean speak of: the place is [good] there, and the images, the divisor and the scale are [sound]. *)
let[@def] rec are_sound (l : Line_plain.share list) : bool = match l with [] -> true | s :: r -> 0Z <= s.Line_plain.days && 1Z <= s.Line_plain.span && are_sound r
let rec (counting_sound @ total) (c : pet) (p : site) (x : Month_plain.frame) (l : {l : shot list | not (Pet_plain.odd_days l)}) : {u : unit | are_sound (Pet_plain.counting c p x l)} =
  let k = Pet_plain.counting c p x l in Pet_plain.counting_def c p x l; are_sound_def k; Pet_plain.odd_days_def l;
  match l with [] -> () | s :: r -> counting_sound c p x r; are_sound_def (Pet_plain.counting c p x r); Plain.outside_def 1Z s.span 8Z; Pet_plain.share_of_def c p s (Month_plain.weight x s.day s.span)
let (lean_speaks @ total) (c : {c : pet | refusal c = 0Z && not (is_open (place_of c.spot))}) (x : Month_plain.frame) :
    {u : unit | let p = Pet_plain.pixel c.spot in p === place_of c.spot && 1Z <= p.under && 0Z - 180Z * p.under <= p.x && p.x <= 180Z * p.under && 0Z - 60Z * p.under <= p.y && p.y <= 60Z * p.under
      && are_sound (Pet_plain.counting c p x c.shots) && 1Z <= c.scale.a && 1Z <= c.scale.b && 1Z <= c.least} =
  refusal_def c; let p = place_of c.spot in Pet_laws.pixel_is c.spot; Pet_laws.spot_is c.spot; spot_in_range_def c.spot; Pet_laws.good_is c; Pet_laws.good_def c; counting_sound c p x c.shots; Pet_laws.there 1Z c.least 366Z; Plain.outside_def 1Z c.least 366Z;
  Pet_laws.there (0Z - 180Z * p.under) p.x (180Z * p.under); Pet_laws.there (0Z - 60Z * p.under) p.y (60Z * p.under); Plain.outside_def (0Z - 180Z * p.under) p.x (180Z * p.under); Plain.outside_def (0Z - 60Z * p.under) p.y (60Z * p.under)
(* A pixel of a grid is midway between its two sides, west and east, and between north and south: over twice [under], the place is the sum of the two sides. *)
let (centre_between @ total) (west : t) (north : t) (size : t) (under : t) (column : t) (row : t) :
    {u : unit | let p = place_of (Grid (west, north, size, under, column, row)) in
      p.under = 2Z * under && p.x = (west + column * size) + (west + (column + 1Z) * size) && p.y = (north - row * size) + (north - (row + 1Z) * size)} = place_of_def (Grid (west, north, size, under, column, row))
