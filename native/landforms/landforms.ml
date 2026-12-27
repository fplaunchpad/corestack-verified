(* Landforms from elevation: the contract and the code. *)
open Landforms_spec
open Ring
open Measure

(* {1 What the caller gives} *)

(* [Fixed k]: k thousandths of a deviation. [Relief]: the limit of [is_limit]. *)
type limit_rule = Fixed of {k : int | 300 <= k && k <= 3000} | Relief

type annulus = {k : ring | k.inner < k.outer}

(* [clip]: the rings see only pixels inside the zone. *)
type rule = { small : annulus; large : annulus; clip : bool; limit : limit_rule }

type maps = { heights : grid; zone : grid; slopes : grid }

let[@def] rec same_widths (a : grid) (b : grid) (m : int) =
  if 0 < m then width a (m - 1) = width b (m - 1) && same_widths a b (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] same_shape (a : grid) (b : grid) = Iarray.length a = Iarray.length b && same_widths a b (Iarray.length b)

(* The three maps have the same shape. *)
let[@def] accepted (m : maps) = same_shape m.zone m.heights && same_shape m.slopes m.heights

(* {1 The answer} *)

let[@def] positions (heights : grid) (ring : ring) = Position { from = heights; ring }

(* [status]: 0 when there is an answer, 1 when the maps are refused, 2 when a part that was filled
   in is not right. *)
type outcome = {
  status : int; classes : grid; small_position : grid; large_position : grid; clipped : grid;
  limit_used : int; shown : limit; relief : sums; small_sums : sums; large_sums : sums }

let[@def] limit_right (l : limit_rule) (relief : sums) (shown : limit) (k : int) =
  match l with Fixed f -> k = f | Relief -> k = shown.k && is_limit relief shown

let[@def] answered (r : rule) (m : maps) (o : outcome) =
  let seen : grid = if r.clip then o.clipped else m.heights in
  holds (Clipped { heights = m.heights; zone = m.zone }) m.heights o.clipped
  && holds (positions seen r.small) m.heights o.small_position
  && holds (positions seen r.large) m.heights o.large_position
  && sums_of o.clipped o.relief && sums_of o.small_position o.small_sums && sums_of o.large_position o.large_sums
  && limit_right r.limit o.relief o.shown o.limit_used
  && holds (Landform { within = m.zone; small = o.small_position; large = o.large_position; slopes = m.slopes;
                       limit = o.limit_used; s = o.small_sums; l = o.large_sums }) m.heights o.classes

let[@def] right (r : rule) (m : maps) (o : outcome) =
  (o.status = 0 || o.status = 1 || o.status = 2)
  && (o.status = 1) = not (accepted m)
  && (if o.status = 0 then
        answered r m o
      else Iarray.length o.classes = 0)

(* {1 Checking a map}  Whatever fills a map in, this code looks at every place. *)

let (one_answer @ total) (w : wish) (r : int) (i : int) (v : {v : int | wanted w r i v}) (x : {v : int | wanted w r i v}) :
    {u : unit | v = x} =
  wanted_def w r i v; wanted_def w r i x;
  match w with
  | Position p -> one_position p.from p.ring r i v x
  | Clipped _ | Slope _ | Landform _ -> ()

type row_number = {r : int | 0 <= r && r < 40_000}

let rec (check_row @ total) (w : wish)
    (make : ((r : row_number) -> (i : row_number) -> {v : int | wanted w r i v}) @ total)
    (g : grid) (r : row_number) (n : {n : int | 0 <= n && n <= 40_000}) : {b : bool | b = row_holds w g r n} =
  ghost_ (row_holds_def w g r n);
  if n = 0 then true
  else begin
    let v = value g r (n - 1) in
    let x = make r (n - 1) in
    ghost_ (if wanted w r (n - 1) v then one_answer w r (n - 1) v x else ());
    v = x && check_row w make g r (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (w : wish)
    (make : ((r : row_number) -> (i : row_number) -> {v : int | wanted w r i v}) @ total)
    (like : grid) (g : grid) (m : {m : int | 0 <= m && m <= 40_000}) : {b : bool | b = rows_hold w like g m} =
  ghost_ (rows_hold_def w like g m);
  if m = 0 then true
  else begin
    let n = width_of like (m - 1) in
    width_of g (m - 1) = n && check_row w make g (m - 1) n && check_rows w make like g (m - 1)
  end
[@@decreases let m : int = m in m]

let (check @ total) (w : wish) (make : ((r : row_number) -> (i : row_number) -> {v : int | wanted w r i v}) @ total)
    (like : grid) (g : grid) : {b : bool | b = holds w like g} =
  ghost_ (holds_def w like g);
  let n : {n : int | n = Iarray.length like && 0 <= n && n <= 40_000} = Iarray.length like in
  Iarray.length g = n && check_rows w make like g n

(* {1 What a map says at each place} *)

let rec (row_place @ total) (w : wish) (g : grid) (r : int) (n : {n : int | 0 <= n && row_holds w g r n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | wanted w r i (at g r i)} =
  row_holds_def w g r n;
  if i = n - 1 then () else row_place w g r (n - 1) i
[@@decreases let n : int = n in n]

let rec (row_of @ total) (w : wish) (like : grid) (g : grid) (m : {m : int | 0 <= m && rows_hold w like g m})
    (r : {r : int | 0 <= r && r < m}) : {u : unit | width g r = width like r && row_holds w g r (width like r)} =
  rows_hold_def w like g m;
  if r = m - 1 then () else row_of w like g (m - 1) r
[@@decreases let m : int = m in m]

(* Inside the map the wanted number, outside none. *)
let (place @ total) (w : wish) (like : grid) (g : {g : grid | holds w like g}) (r : int) (i : int) :
    {u : unit | if 0 <= i && i < width like r then wanted w r i (at g r i) else at g r i = none ()} =
  holds_def w like g; width_def like r; width_def g r;
  let n : {n : int | n = Iarray.length like && 0 <= n} = Iarray.length like in
  if 0 <= r && r < n then begin
    row_of w like g n r; width_range like r;
    if 0 <= i && i < width like r then row_place w g r (width like r) i else beyond g r i
  end else beyond g r i

(* {1 The numbers of each map} *)

let (clip_at @ total) (heights : grid) (zone : grid) (r : int) (i : int) : 
    {v : int | v = (if inside (at zone r i) && is_height (at heights r i) then at heights r i else none ())} =
  let h = value heights r i in
  if value zone r i = 1 && is_height h then h else none ()

let[@inline] (length_of @ total) (a : int iarray) (r : int) : {v : int | v = length_at a r} =
  ghost_ (length_at_def a r);
  if 0 <= r && r < Iarray.length a then Iarray.Refined.get a r else 0

let (level_of @ total) (n : Bigint.t) (d : Bigint.t) : {v : int | v = level n d} = level n d

let (slope_at @ total) (heights : grid) (east : int iarray) (south : int iarray) (r : row_number) (i : row_number) :
    {v : int | v = slope_level heights east south r i} =
  ghost_ (slope_level_def heights east south r i);
  let a = value heights r (i + 1) in
  let b = value heights r (i - 1) in
  let c = value heights (r + 1) i in
  let d = value heights (r - 1) i in
  if is_height a && is_height b && is_height c && is_height d then begin
    let x = length_of east r in
    let y = length_of south r in
    level_of (Exact.rise (a - b) (c - d) x y) (Exact.ground x y)
  end else none ()

let[@inline] (place_at @ total) (s : counted) (k : int) (c : {c : cuts | is_cuts s k c}) (t : position) :
    {p : place | p === place_of s k t} =
  ghost_ (cut_places s k c t);
  if t <= c.low then Low else if c.high <= t then High else Middle

let (class_of @ total) (zone : grid) (small : grid) (large : grid) (slopes : grid) (limit : int)
    (s : counted) (l : counted) (cs : {c : cuts | is_cuts s limit c}) (cl : {c : cuts | is_cuts l limit c})
    (r : int) (i : int) : {v : int | v = class_at zone small large slopes limit s l r i} =
  ghost_ (class_at_def zone small large slopes limit s l r i);
  if value zone r i <> 1 then 15
  else begin
    let t = value small r i in
    let u = value large r i in
    if t = none () || u = none () then 14
    else begin
      let p = place_at s limit cs t in
      let q = place_at l limit cl u in
      landform p q (value slopes r i)
    end
  end

(* {1 The parts}  Filled in by ordinary code. [judge] says whether they are right. *)

type parts = {
  clipped : grid; small_tools : tools; large_tools : tools; small_position : grid; large_position : grid;
  shown : limit; classes : grid }

let (check_ready @ total) (g : grid) (k : annulus) (t : tools) : {b : bool | b = ready g k t} =
  ghost_ (ready_def g k t);
  check_table Cells g t.cells && check_table Heights g t.heights
  && check_halved k.inner k.outer t.small k.outer && check_halved k.outer k.outer t.large k.outer

let (check_position @ total) (g : grid) (k : annulus) (t : {t : tools | ready g k t}) (like : grid) (p : grid) :
    {b : bool | b = holds (positions g k) like p} =
  let w : wish = Position { from = g; ring = k } in
  ghost_ (positions_def g k);
  let (make @ total) (r : row_number) (i : row_number) : {v : int | wanted w r i v} =
    let v = position_of g k t r i in
    ghost_ (wanted_def w r i v);
    v in
  check w make like p

let rec (check_widths @ total) (a : grid) (b : grid) (m : {m : int | 0 <= m}) : {x : bool | x = same_widths a b m} =
  ghost_ (same_widths_def a b m);
  if m = 0 then true else width_of a (m - 1) = width_of b (m - 1) && check_widths a b (m - 1)
[@@decreases let m : int = m in m]

let (check_shape @ total) (a : grid) (b : grid) : {x : bool | x = same_shape a b} =
  ghost_ (same_shape_def a b);
  Iarray.length a = Iarray.length b && check_widths a b (Iarray.length b)

let (check_accepted @ total) (m : maps) : {b : bool | b = accepted m} =
  ghost_ (accepted_def m);
  check_shape m.zone m.heights && check_shape m.slopes m.heights

let (check_limit @ total) (l : limit_rule) (relief : sums) (shown : limit) (k : {k : int | k = (match l with Fixed f -> f | Relief -> shown.k)}) :
    {b : bool | b = limit_right l relief shown k} =
  ghost_ (limit_right_def l relief shown k);
  match l with Fixed _ -> true | Relief -> Limits.check_limit relief shown

(* The parts are right: the tables that the code uses, and the maps themselves. *)
let[@def] good_parts (r : rule) (m : maps) (p : parts) (s : sums) (small : sums) (large : sums) (k : int) =
  let seen : grid = if r.clip then p.clipped else m.heights in
  holds (Clipped { heights = m.heights; zone = m.zone }) m.heights p.clipped
  && ready seen r.small p.small_tools && ready seen r.large p.large_tools
  && holds (positions seen r.small) m.heights p.small_position
  && holds (positions seen r.large) m.heights p.large_position
  && limit_right r.limit s p.shown k
  && holds (Landform { within = m.zone; small = p.small_position; large = p.large_position; slopes = m.slopes;
                       limit = k; s = small; l = large }) m.heights p.classes

let (judge @ total) (r : rule) (m : maps) (p : parts) :
    {o : outcome | right r m o
      && (o.status = 0) = (accepted m && good_parts r m p o.relief o.small_sums o.large_sums o.limit_used)
      && sums_of p.clipped o.relief && sums_of p.small_position o.small_sums && sums_of p.large_position o.large_sums} =
  let seen : grid = if r.clip then p.clipped else m.heights in
  let relief = sums_for p.clipped in
  let s = sums_for p.small_position in
  let l = sums_for p.large_position in
  ghost_ (spread_from_0 p.small_position s; spread_from_0 p.large_position l; spread_from_0 p.clipped relief);
  let k = match r.limit with Fixed f -> f | Relief -> p.shown.k in
  let cs = cuts_for s k in
  let cl = cuts_for l k in
  let clip : wish = Clipped { heights = m.heights; zone = m.zone } in
  let (clip_make @ total) (r : row_number) (i : row_number) : {v : int | wanted clip r i v} =
    let v = clip_at m.heights m.zone r i in
    ghost_ (wanted_def clip r i v);
    v in
  let form : wish = Landform { within = m.zone; small = p.small_position; large = p.large_position; slopes = m.slopes; limit = k; s; l } in
  let (form_make @ total) (r : row_number) (i : row_number) : {v : int | wanted form r i v} =
    let v = class_of m.zone p.small_position p.large_position m.slopes k s l cs cl r i in
    ghost_ (wanted_def form r i v);
    v in
  let known = check_accepted m in
  let good = known
    && check clip clip_make m.heights p.clipped
    && check_ready seen r.small p.small_tools && check_ready seen r.large p.large_tools
    && check_position seen r.small p.small_tools m.heights p.small_position
    && check_position seen r.large p.large_tools m.heights p.large_position
    && check_limit r.limit relief p.shown k
    && check form form_make m.heights p.classes in
  let empty : grid = [: :] in
  let o = {
    status = (if good then 0 else if known then 2 else 1);
    classes = (if good then p.classes else empty);
    small_position = p.small_position; large_position = p.large_position; clipped = p.clipped;
    limit_used = k; shown = p.shown; relief; small_sums = s; large_sums = l } in
  ghost_ (good_parts_def r m p relief s l k; answered_def r m o; right_def r m o);
  o

(* {1 Filling in}  Not proved, and not trusted: [judge] looks at all of it. *)

let cell (v : int) : cell =
  if v = -1_000_000_000_000 || (-20_000_000_000 <= v && v <= 20_000_000_000) then v else failwith "number out of range"

let grid (rows : int) (width : int -> int) (f : int -> int -> int) : grid =
  let line (r : int) : line =
    let l = (Iarray.init : int -> local_ (int -> cell) -> cell iarray) (width r) (fun i -> cell (f r i)) in
    if Iarray.length l <= 40_000 then l else failwith "row too long" in
  let g = (Iarray.init : int -> local_ (int -> line) -> line iarray) rows line in
  if Iarray.length g <= 40_000 then g else failwith "too many rows"

let table (q : count) (g : grid) : table =
  let row r =
    let w = width_of g r in
    let a = Array.make (w + 1) 0 in
    for i = 0 to w - 1 do a.(i + 1) <- a.(i) + term_of q g r i done;
    Iarray.of_array a in
  (Iarray.init : int -> local_ (int -> int iarray) -> int iarray iarray) (Iarray.length g) row

let halves (s : size) (w : size) : halves =
  (Iarray.init : int -> local_ (int -> int) -> int iarray) 201
    (fun j -> let m = j - 100 in if -w <= m && m <= w then half_of s m else 0)

let position_grid (g : grid) (k : annulus) (t : tools) : grid =
  if not (check_ready g k t) then failwith "running sums" else
  grid (Iarray.length g) (fun r -> width_of g r) (fun r i ->
    if 0 <= r && r < 40_000 && 0 <= i && i < 40_000 then position_of g k t r i else none ())

let landforms (r : rule) (m : maps) : {o : outcome | right r m o} =
  let like f : grid = grid (Iarray.length m.heights) (fun r -> width_of m.heights r) f in
  let clipped : grid = like (fun r i -> clip_at m.heights m.zone r i) in
  let seen : grid = if r.clip then clipped else m.heights in
  let cells = table Cells seen in
  let heights = table Heights seen in
  let tools (k : annulus) = { cells; heights; small = halves k.inner k.outer; large = halves k.outer k.outer } in
  let small_tools = tools r.small in
  let large_tools = tools r.large in
  let small_position : grid = position_grid seen r.small small_tools in
  let large_position : grid = position_grid seen r.large large_tools in
  let shown = match r.limit with Relief -> Limits.find (sums_for clipped) | Fixed k -> { k; step = 0; before = 0 } in
  let k = shown.k in
  let s = sums_for small_position in
  let l = sums_for large_position in
  ghost_ (spread_from_0 small_position s; spread_from_0 large_position l);
  let cs = cuts_for s k in
  let cl = cuts_for l k in
  let classes : grid = like (fun r i -> class_of m.zone small_position large_position m.slopes k s l cs cl r i) in
  judge r m { clipped; small_tools; large_tools; small_position; large_position; shown; classes }

(* {1 From elevation}  The slopes come from the same heights, also those outside the zone. *)

type land_maps = { ground : grid; area : grid; east : int iarray; south : int iarray }

let[@def] rec all_positive (a : int iarray) (m : int) =
  if 0 < m then 0 < length_at a (m - 1) && all_positive a (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

(* Every row has a width and a height of its pixels. *)
let[@def] surveyed (m : land_maps) =
  Iarray.length m.east = Iarray.length m.ground && Iarray.length m.south = Iarray.length m.ground
  && all_positive m.east (Iarray.length m.ground) && all_positive m.south (Iarray.length m.ground)

let[@def] slopes_of (m : land_maps) = Slope { relief = m.ground; east = m.east; south = m.south }

type answer = { found : outcome; slope_map : grid }

let[@def] with_slopes (m : land_maps) (slopes : grid) = { heights = m.ground; zone = m.area; slopes }

(* An answer has the slopes of the rule and the landforms that [right] describes, with these slopes. *)
let[@def] from_right (r : rule) (m : land_maps) (a : answer) =
  if a.found.status = 0 then
    surveyed m && holds (slopes_of m) m.ground a.slope_map && accepted (with_slopes m a.slope_map)
    && answered r (with_slopes m a.slope_map) a.found
  else
    (a.found.status = 1 || a.found.status = 2) && Iarray.length a.found.classes = 0
    && (a.found.status = 1) = not (surveyed m && same_shape m.area m.ground)

let rec (check_positive @ total) (a : int iarray) (m : {m : int | 0 <= m}) : {b : bool | b = all_positive a m} =
  ghost_ (all_positive_def a m);
  if m = 0 then true else 0 < length_of a (m - 1) && check_positive a (m - 1)
[@@decreases let m : int = m in m]

let (check_surveyed @ total) (m : land_maps) : {b : bool | b = surveyed m} =
  ghost_ (surveyed_def m);
  let n = Iarray.length m.ground in
  Iarray.length m.east = n && Iarray.length m.south = n && check_positive m.east n && check_positive m.south n

let (check_slopes @ total) (m : land_maps) (g : grid) : {b : bool | b = holds (slopes_of m) m.ground g} =
  let w : wish = Slope { relief = m.ground; east = m.east; south = m.south } in
  ghost_ (slopes_of_def m);
  let (make @ total) (r : row_number) (i : row_number) : {v : int | wanted w r i v} =
    let v = slope_at m.ground m.east m.south r i in
    ghost_ (wanted_def w r i v);
    v in
  check w make m.ground g

let rec (same_as_held @ total) (w : wish) (like : grid) (g : grid) (m : {m : int | 0 <= m && rows_hold w like g m}) :
    {u : unit | same_widths g like m} =
  rows_hold_def w like g m; same_widths_def g like m;
  if m = 0 then () else same_as_held w like g (m - 1)
[@@decreases let m : int = m in m]

let slope_grid (m : land_maps) : grid =
  grid (Iarray.length m.ground) (fun r -> width_of m.ground r) (fun r i ->
    if 0 <= r && r < 40_000 && 0 <= i && i < 40_000 then slope_at m.ground m.east m.south r i else none ())

let refused (r : rule) (m : land_maps) (slopes : grid) (o : outcome) (status : {s : int | s = 1 || s = 2}) :
    {a : answer | a.found.status = status && Iarray.length a.found.classes = 0} =
  let empty : grid = [: :] in
  { found = { o with status; classes = empty }; slope_map = slopes }

let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =
  let slopes : grid = if check_surveyed m then slope_grid m else [: :] in
  let m' = { heights = m.ground; zone = m.area; slopes } in
  let shaped = check_shape m.area m.ground in
  let ok = check_surveyed m && shaped && check_slopes m slopes in
  let o = if ok then landforms r m' else landforms r { heights = [: :]; zone = [: :]; slopes = [: :] } in
  ghost_ (with_slopes_def m slopes; right_def r m' o; accepted_def m');
  if ok then begin
    ghost_ (holds_def (slopes_of m) m.ground slopes; same_shape_def slopes m.ground;
            same_as_held (slopes_of m) m.ground slopes (Iarray.length m.ground));
    let a = { found = o; slope_map = slopes } in
    ghost_ (from_right_def r m a);
    a
  end else begin
    let a = refused r m slopes o (if check_surveyed m && shaped then 2 else 1) in
    ghost_ (from_right_def r m a);
    a
  end
