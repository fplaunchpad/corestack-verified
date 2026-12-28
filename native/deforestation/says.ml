(* What the result of a stage says, in the counts [all_of], [lost_of], [pixels_of], [class_all] and
   [class_lost]. [Plain] says for each of these which pixels of the input it counts.

   The laws are for region (c, g) and hold for every class and division. They go both ways: what is
   in a list has to be there, and what has to be there is. *)
open Values
open Risk_spec
open Tables

type division = {g : int | 0 <= g && g <= 999}

(* Both stages of a result, with what the laws below ask for. Whatever the answer of one stage is,
   everything here holds for the other. *)
let (stages_of @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) :
    {u : unit | (let far = w.threshold.far in
      valid m && 37 <= far && far <= 200_000
      && ready (test_stage m far w.test.total) && is_stage (test_stage m far w.test.total) w.test
      && ready (application_stage m far w.application.total) && is_stage (application_stage m far w.application.total) w.application)} =
  ghost_ (is_result_def m (Risk w); Laws.threshold_range m w.threshold;
    Laws.stages_ready m w.threshold.far w.test.total; Laws.stages_ready m w.threshold.far w.application.total)

(* {1 The fitted table and the regions of the prediction}  Given with every status. *)

(* The line for (c, g), and the order of all lines: they rise, so no region has two. *)
let[@def] rec line_of (c : int) (g : int) (l : entry list) : entry option =
  match l with [] -> None | h :: t -> if h.cls = c && h.div = g then Some h else line_of c g t

let[@def] rec rising (r : int) (l : entry list) =
  match l with
  | [] -> true
  | h :: t -> 1 <= h.cls && h.cls <= 30 && 0 <= h.div && h.div <= 999 && r <= 1000 * (h.cls - 1) + h.div && rising (1000 * (h.cls - 1) + h.div + 1) t

let rec (rising_from @ total) (r : int) (q : {q : int | r <= q}) (l : {l : entry list | rising q l}) : {u : unit | rising r l} =
  ghost_ (rising_def r l; rising_def q l)

let rec (table_says @ total) (s : ready) (r : {r : int | 0 <= r && r <= 30_000}) (c : cls) (g : division) :
    {u : unit | rising r (table s r)
      && line_of c g (table s r) === (let q = number c g in
        if r <= q && 1 <= all_of s q then Some { cls = c; div = g; losses = lost_of s q; counted = all_of s q } else None)} =
  ghost_ (table_def s r; line_of_def c g (table s r); rising_def r (table s r); number_def c g;
    if r = 30_000 then () else begin
      region_back r; number_def (class_in r) (division_in r); table_says s (r + 1) c g; rising_from r (r + 1) (table s (r + 1)) end)
[@@decreases let r : int = r in 30_000 - r]

let[@def] rec spot_of (c : int) (g : int) (l : spot list) : spot option =
  match l with [] -> None | h :: t -> if h.in_class = c && h.in_division = g then Some h else spot_of c g t

let[@def] rec spots_rise (r : int) (l : spot list) =
  match l with
  | [] -> true
  | h :: t -> 1 <= h.in_class && h.in_class <= 30 && 0 <= h.in_division && h.in_division <= 999
    && r <= 1000 * (h.in_class - 1) + h.in_division && spots_rise (1000 * (h.in_class - 1) + h.in_division + 1) t

let (spots_rise_from @ total) (r : int) (q : {q : int | r <= q}) (l : {l : spot list | spots_rise q l}) : {u : unit | spots_rise r l} =
  ghost_ (spots_rise_def r l; spots_rise_def q l)

let rec (spots_say @ total) (s : ready) (r : {r : int | 0 <= r && r <= 30_000}) (c : cls) (g : division) :
    {u : unit | spots_rise r (spots s r)
      && spot_of c g (spots s r) === (let q = number c g in
        if r <= q && 1 <= pixels_of s q then Some { in_class = c; in_division = g; pixels = pixels_of s q } else None)} =
  ghost_ (spots_def s r; spot_of_def c g (spots s r); spots_rise_def r (spots s r); number_def c g;
    if r = 30_000 then () else begin
      region_back r; number_def (class_in r) (division_in r); spots_say s (r + 1) c g; spots_rise_from r (r + 1) (spots s (r + 1)) end)
[@@decreases let r : int = r in 30_000 - r]

let (lists_say @ total) (s : ready) (r : {r : stage_result | is_stage s r}) (c : cls) (g : division) :
    {u : unit | (let q = number c g in
      line_of c g r.fitted === (if 1 <= all_of s q then Some { cls = c; div = g; losses = lost_of s q; counted = all_of s q } else None)
      && spot_of c g r.asked === (if 1 <= pixels_of s q then Some { in_class = c; in_division = g; pixels = pixels_of s q } else None)
      && rising 0 r.fitted && spots_rise 0 r.asked && r.total = s.amount)} =
  ghost_ (is_stage_def s r; table_says s 0 c g; spots_say s 0 c g; number_def c g)

(* {1 Rates} *)

(* The rate [l / a] of region (c, g), from class [from]: its own; or else that of its class; or else
   that of another class, when [gap] allows one. *)
let[@def] rate_says (s : stage) (c : int) (g : int) (from : int) (l : int) (a : int) =
  let r = number c g in
  1 <= from && from <= 30 && 1 <= a
  && (if 1 <= all_of s r then from = c && l = lost_of s r && a = all_of s r
      else l = class_lost s from 1000 && a = class_all s from 1000
        && (if 1 <= class_all s c 1000 then from = c else from <> c && s.choice <> 0))

(* Class [from] stands in for class [c], against any other class [j] of the table: with [gap] = 1 it
   is not farther, and higher when both are equally far; with [gap] = 2 it is above [c] when [j] is, and
   then not above [j], and otherwise not below [j]. *)
let[@def] stands_in (gap : int) (c : int) (from : int) (j : int) =
  if gap = 1 then
    let near = if from < c then c - from else from - c in
    let far = if j < c then c - j else j - c in
    near < far || (near = far && j <= from)
  else if c < j then c < from && from <= j
  else c < from || j <= from

let (instead_says @ total) (s : ready) (c : {c : cls | not (in_table s c)}) (j : cls) :
    {u : unit | (let e = instead s c in
      (e = 0 || (1 <= e && e <= 30 && e <> c && in_table s e && s.choice <> 0))
      && (not (in_table s j) || s.choice = 0 || (e <> 0 && stands_in s.choice c e j)))} =
  ghost_ (instead_def s c; upwards_is s (c + 1) j; downwards_is s (c - 1) j; ready_def s; stands_in_def s.choice c (instead s c) j)

let (rate_line @ total) (s : ready) (c : cls) (g : division) (j : cls) :
    {u : unit | (let r = number c g in
      let own = 1 <= all_of s r || 1 <= class_all s c 1000 in
      match rate_of s r with
      | Some f -> rate_says s c g f.origin f.hit f.out_of && (own || class_all s j 1000 < 1 || stands_in s.choice c f.origin j)
      | None -> not own && (s.choice = 0 || class_all s j 1000 < 1))} =
  ghost_ (let r = number c g in
    let _ = region c g in
    rate_of_def s r; in_table_def s c; in_table_def s j;
    match rate_of s r with
    | Some f -> rate_says_def s c g f.origin f.hit f.out_of; fraction s r; is_fraction_def (rate_of s r);
      if in_table s c then () else begin instead_says s c j; in_table_def s (instead s c) end
    | None -> if in_table s c then () else instead_says s c j)

(* {2 Status 3}  Exactly when a region of the prediction has no counted pixel, its class has none in
   any division, and [gap] is 0 or no class has any. *)

let[@def] without_rate (s : stage) (r : int) = 1 <= pixels_of s r && (match rate_of s r with None -> true | Some _ -> false)

let rec (first_without @ total) (s : stage) (r : {r : int | 0 <= r && no_rate s r}) : {q : region | r <= q && without_rate s q} @ ghost =
  ghost_ (no_rate_def s r; without_rate_def s r; if without_rate s r then r else first_without s (r + 1))
[@@decreases let r : int = r in -1 - r]

let (refused_region @ total) (s : ready) (r : {r : stage_result | is_stage s r && (match r.answer with No_rate -> true | _ -> false)}) :
    {q : region | 1 <= pixels_of s q && all_of s q < 1 && class_all s (class_in q) 1000 < 1 && without_rate s q} @ ghost =
  ghost_ (is_stage_def s r; let q = first_without s 0 in
    without_rate_def s q; region_back q; rate_line s (class_in q) (division_in q) 1; q)

let (refused_why @ total) (s : ready) (q : {q : region | without_rate s q}) (j : cls) : {u : unit | s.choice = 0 || class_all s j 1000 < 1} =
  ghost_ (without_rate_def s q; region_back q; rate_line s (class_in q) (division_in q) j)

let (must_refuse @ total) (s : ready) (r : {r : stage_result | is_stage s r}) (c : cls)
    (g : {g : division | 1 <= pixels_of s (number c g) && all_of s (number c g) < 1 && class_all s c 1000 < 1})
    (none : ((j : cls) -> {u : unit | s.choice = 0 || class_all s j 1000 < 1}) @ total) :
    {u : unit | match r.answer with No_rate -> true | _ -> false} =
  ghost_ (is_stage_def s r; let q = number c g in
    let _ = region c g in
    rate_line s c g 1;
    match rate_of s q with
    | Some f -> rate_says_def s c g f.origin f.hit f.out_of; none f.origin
    | None -> if no_rate s 0 then () else Stage.has_rate s 0 q)

(* {1 The lines with status 0} *)

let[@def] rec outcome_of (c : int) (g : int) (l : outcome list) : outcome option =
  match l with [] -> None | h :: t -> if h.o_class = c && h.o_division = g then Some h else outcome_of c g t

(* A line without its rate and density. *)
let[@def] rec spots_in (l : outcome list) : spot list =
  match l with [] -> [] | h :: t -> { in_class = h.o_class; in_division = h.o_division; pixels = h.o_pixels } :: spots_in t

let rec (outcomes_say @ total) (s : ready) (x : Real.t) (r : {r : int | 0 <= r && r <= 30_000}) (l : {l : outcome list | are_outcomes s x r l}) (c : cls) (g : division) :
    {u : unit | spots_in l === spots s r
      && (let q = number c g in
        match outcome_of c g l with
        | Some o -> r <= q && 1 <= pixels_of s q && o.o_class = c && o.o_division = g && o.o_pixels = pixels_of s q && density_of s x q o.o_density
          && (match rate_of s q with Some f -> f.origin = o.o_origin && f.hit = o.o_lost && f.out_of = o.o_counted | None -> false)
        | None -> q < r || pixels_of s q < 1)} =
  ghost_ (are_outcomes_def s x r l; outcome_of_def c g l; spots_in_def l; spots_def s r; number_def c g;
    if r = 30_000 then () else begin
      region_back r; number_def (class_in r) (division_in r);
      if 1 <= pixels_of s r then (match l with [] -> () | h :: t -> outcomes_say s x (r + 1) t c g) else outcomes_say s x (r + 1) l c g
    end)
[@@decreases let r : int = r in 30_000 - r]

(* With status 0 there is one line for each region of the prediction, in the same order, with the
   rate of the rule. A density is from 0 to P, and 0 when the rate is 0. *)
let (line_says @ total) (s : ready) (p : {p : spread | is_spread s p}) (c : cls) (g : division) (j : cls) :
    {u : unit | spots_in p.outcomes === spots s 0
      && (let q = number c g in
        match outcome_of c g p.outcomes with
        | Some o -> 1 <= pixels_of s q && o.o_pixels = pixels_of s q && rate_says s c g o.o_origin o.o_lost o.o_counted
          && (1 <= all_of s q || 1 <= class_all s c 1000 || class_all s j 1000 < 1 || stands_in s.choice c o.o_origin j)
          && 0 <= o.o_lost && o.o_lost <= o.o_counted && 1 <= o.o_counted
          && 0 <= o.o_density && o.o_density <= 625_000_000 && (o.o_lost <> 0 || o.o_density = 0)
        | None -> pixels_of s q < 1)} =
  ghost_ (is_spread_def s p; let q = number c g in
    let _ = region c g in
    outcomes_say s p.level 0 p.outcomes c g; rate_line s c g j; fraction s q; is_fraction_def (rate_of s q);
    Laws.level_sign (shares s 0) s.amount p.level;
    match outcome_of c g p.outcomes with
    | Some o -> Laws.region_limit s p.level q o.o_density; density_of_def s p.level q o.o_density;
      exact_def p.level o.o_lost o.o_counted; down_def (exact p.level o.o_lost o.o_counted) o.o_density
    | None -> ())

(* {2 In proportion to the rates}  For any two lines, when the second is below P: the first
   density over the second is the first rate over the second, but for the rounding. It says so without
   [x] and without rounds, but it does not by itself fix the densities: [Laws.one_result] does. *)

let (below @ total) (x : {x : Real.t | Real.le (Real.of_bigint 0Z) x}) (l : {l : int | 1 <= l}) (a : {a : int | 1 <= a}) (d : {d : int | down (exact x l a) d})
    (k : {k : int | 0 <= k}) (b : {b : int | 1 <= b}) (e : {e : int | down (exact x k b) e && 0 <= e && e < 625_000_000}) :
    {u : unit | Bigint.mul (Bigint.mul (Bigint.of_int d) (Bigint.of_int k)) (Bigint.of_int a)
      < Bigint.mul (Bigint.mul (Bigint.add (Bigint.of_int e) 1Z) (Bigint.of_int l)) (Bigint.of_int b)} =
  ghost_ (exact_def x l a; exact_def x k b; down_def (exact x l a) d; down_def (exact x k b) e;
    let f = Real.of_fraction (Bigint.of_int l) (Bigint.of_int a) in
    let h = Real.of_fraction (Bigint.of_int k) (Bigint.of_int b) in
    let rd = Real.of_bigint (Bigint.of_int d) in
    let re = Real.of_bigint (Bigint.add (Bigint.of_int e) 1Z) in
    let ra = Real.of_bigint (Bigint.of_int a) in
    let rb = Real.of_bigint (Bigint.of_int b) in
    let rl = Real.of_bigint (Bigint.of_int l) in
    let rk = Real.of_bigint (Bigint.of_int k) in
    let zero = Real.of_bigint 0Z in
    let _ : {u : unit | Real.mul f ra === rl && Real.mul h rb === rk} = () in
    let _ : {u : unit | Real.lt zero f && Real.le zero h} = () in
    let _ : {u : unit | Real.le rd (Real.mul x f) && Real.lt (Real.mul x h) re} = () in
    let _ : {u : unit | Real.le (Real.mul rd h) (Real.mul (Real.mul x f) h)} = () in
    let _ : {u : unit | Real.lt (Real.mul (Real.mul x h) f) (Real.mul re f)} = () in
    let _ : {u : unit | Real.lt (Real.mul rd h) (Real.mul re f)} = () in
    let ab = Real.mul ra rb in
    let _ : {u : unit | Real.lt zero ab} = () in
    let _ : {u : unit | Real.lt (Real.mul (Real.mul rd h) ab) (Real.mul (Real.mul re f) ab)} = () in
    let _ : {u : unit | Real.mul (Real.mul rd h) ab === Real.mul (Real.mul rd rk) ra} = () in
    let _ : {u : unit | Real.mul (Real.mul re f) ab === Real.mul (Real.mul re rl) rb} = () in
    ())

let (in_proportion @ total) (s : ready) (p : {p : spread | is_spread s p}) (c : cls) (g : division) (e : cls) (h : division) :
    {u : unit | match outcome_of c g p.outcomes, outcome_of e h p.outcomes with
      | Some o, Some q ->
        o.o_lost < 1 || q.o_density = 625_000_000
        || Bigint.mul (Bigint.mul (Bigint.of_int o.o_density) (Bigint.of_int q.o_lost)) (Bigint.of_int o.o_counted)
           < Bigint.mul (Bigint.mul (Bigint.add (Bigint.of_int q.o_density) 1Z) (Bigint.of_int o.o_lost)) (Bigint.of_int q.o_counted)
      | _ -> true} =
  ghost_ (is_spread_def s p; line_says s p c g 1; line_says s p e h 1;
    outcomes_say s p.level 0 p.outcomes c g; outcomes_say s p.level 0 p.outcomes e h;
    Laws.level_sign (shares s 0) s.amount p.level;
    match outcome_of c g p.outcomes, outcome_of e h p.outcomes with
    | Some o, Some q ->
      density_of_def s p.level (number c g) o.o_density; density_of_def s p.level (number e h) q.o_density;
      if 1 <= o.o_lost && q.o_density < 625_000_000 then
        below p.level o.o_lost o.o_counted o.o_density q.o_lost q.o_counted q.o_density
      else ()
    | _ -> ())

(* {1 Status 4} *)

(* The pixels whose region has a rate above 0. *)
let[@def] can_take : stage @ immutable total -> (int -> bool) @ total stateless = fun s i ->
  item s.within i = 1 && item s.now i = 1 && (match rate_of s (place s i) with Some f -> 0 < f.hit | None -> false)

let[@def] takes : stage @ immutable total -> (int -> int) @ total stateless = fun s i -> if (can_take s) i then 1 else 0

let rec (region_takes @ total) (s : ready) (r : region) (n : {n : int | 0 <= n && n <= Iarray.length s.within}) :
    {u : unit | By_key.sum (place s) (takes s) r n =
      (match rate_of s r with Some f -> if 0 < f.hit then By_key.sum (place s) By_key.one r n else 0 | None -> 0)} =
  ghost_ (By_key.sum_def (place s) (takes s) r n; By_key.sum_def (place s) By_key.one r n;
    if n = 0 then () else begin
      By_key.one_def (n - 1); takes_def s (n - 1); can_take_def s (n - 1); Stage.place_range s (n - 1); region_takes s r (n - 1) end)
[@@decreases let n : int = n in n]

let rec (takes_places @ total) (s : ready) (n : {n : int | 0 <= n && n <= Iarray.length s.within}) :
    {u : unit | By_key.with_key (place s) (takes s) 30_000 n = Plain.how_many (can_take s) n} =
  ghost_ (By_key.with_key_def (place s) (takes s) 30_000 n; Plain.how_many_def (can_take s) n;
    if n = 0 then () else begin takes_def s (n - 1); can_take_def s (n - 1); Stage.place_range s (n - 1); takes_places s (n - 1) end)
[@@decreases let n : int = n in n]

let rec (room_before @ total) (s : {s : ready | not (no_rate s 0)}) (m : {m : int | 0 <= m && m <= 30_000}) :
    {u : unit | Bigint.sub (room (shares s 0)) (room (shares s m)) =
      Bigint.mul 625_000_000Z (Bigint.of_int (By_key.all_keys (place s) (takes s) m (Iarray.length s.within)))
      && 0 <= By_key.all_keys (place s) (takes s) m (Iarray.length s.within)
      && By_key.all_keys (place s) (takes s) m (Iarray.length s.within) <= m * 16_777_216} =
  ghost_ (let n = Iarray.length s.within in
    By_key.all_keys_def (place s) (takes s) m n;
    if m = 0 then () else begin
      let r = m - 1 in
      room_before s r; region_takes s r n; shares_def s r; room_def (shares s r); region_range s r; fraction s r; is_fraction_def (rate_of s r);
      pixels_of_def s r; By_key.count_def (place s) r n;
      if 1 <= pixels_of s r then Stage.has_rate s 0 r else ()
    end)
[@@decreases let m : int = m in m]

(* With every region rated, the stage is refused exactly when T is more than P for each pixel with a
   rate above 0. *)
let (room_says @ total) (s : ready) (r : {r : stage_result | is_stage s r}) :
    {u : unit | (let most = Bigint.mul 625_000_000Z (Bigint.of_int (Plain.how_many (can_take s) (Iarray.length s.within))) in
      match r.answer with
      | No_rate -> true
      | No_room -> most < Bigint.of_int r.total
      | Spread _ -> Bigint.of_int r.total <= most)} =
  ghost_ (is_stage_def s r; too_much_def s; let n = Iarray.length s.within in
    match r.answer with
    | No_rate -> ()
    | _ -> room_before s 30_000; shares_def s 30_000; room_def (shares s 30_000); By_key.kept (place s) (takes s) 30_000 n; takes_places s n)

(* {1 The pixels} *)

let[@def] forest : stage @ immutable total -> (int -> bool) @ total stateless = fun s i -> item s.within i = 1 && item s.now i = 1

(* The sum of the densities, with nothing for a pixel of -1. *)
let[@def] rec poured (v : column) (n : int) =
  if 0 < n then poured v (n - 1) + (let d = item v (n - 1) in if d < 0 then 0 else d) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (poured_is @ total) (s : ready) (p : {p : spread | is_spread s p}) (n : {n : int | 0 <= n && n <= Iarray.length s.within}) :
    {u : unit | poured p.densities n = handed_out s p.densities n && Laws.movable s n = Plain.how_many (forest s) n} =
  ghost_ (poured_def p.densities n; handed_out_def s p.densities n; Laws.movable_def s n; Plain.how_many_def (forest s) n;
    if n = 0 then () else begin
      let i = n - 1 in
      forest_def s i; poured_is s p i; Stage.place_range s i; Laws.pixel_limit s p i; is_spread_def s p;
      Laws.pixel_at s p.level p.densities (Iarray.length s.within) i; pixel_density_def s p.level i (item p.densities i)
    end)
[@@decreases let n : int = n in n]

(* One density for each pixel of the input and no more. They add up to T with [rest], which is 0 or
   less than 1 mm2 for each pixel of forest. *)
let (all_says @ total) (s : ready) (r : {r : stage_result | is_stage s r}) :
    {u : unit | match r.answer with
      | Spread p -> (let n = Iarray.length s.within in
        Iarray.length p.densities = n && poured p.densities n + p.rest = r.total
        && 0 <= p.rest && (p.rest = 0 || p.rest < Plain.how_many (forest s) n))
      | _ -> true} =
  ghost_ (is_stage_def s r;
    match r.answer with
    | Spread p -> is_spread_def s p; Laws.adds_up s p; poured_is s p (Iarray.length s.within)
    | _ -> ())

(* Pixel [i] has -1 outside or where the state is not known, 0 where there is no forest, and
   otherwise the density on the line of its class and division. *)
let (pixel_says @ total) (s : ready) (p : {p : spread | is_spread s p}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) (c : cls) (g : division) :
    {u : unit | (let d = item p.densities i in
      if item s.within i <> 1 || (item s.now i <> 1 && item s.now i <> 0) then d = -1
      else if item s.now i = 0 then d = 0
      else place s i <> number c g || (match outcome_of c g p.outcomes with Some o -> d = o.o_density | None -> false))} =
  ghost_ (is_spread_def s p; let x = p.level in
    Laws.pixel_at s x p.densities (Iarray.length s.within) i; pixel_density_def s x i (item p.densities i); Stage.place_range s i;
    outcomes_say s x 0 p.outcomes c g; number_def c g;
    if 0 <= place s i then begin
      Stage.has_pixel s i;
      if place s i = number c g then
        (match outcome_of c g p.outcomes with
         | Some o -> Laws.one_density s x x (place s i) (item p.densities i) o.o_density
         | None -> ())
      else ()
    end else ())
