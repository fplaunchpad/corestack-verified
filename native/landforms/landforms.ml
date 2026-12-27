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

let[@def] positions (heights : grid) (zone : grid) (ring : ring) = Position { from = heights; area = zone; ring }

(* [status]: 0 when there is an answer, 1 when the maps are refused. [shown] has the limit that is used, and with
   [Relief] what shows that it is the right one. *)
type outcome = {
  status : int; classes : grid; small_position : grid; large_position : grid; clipped : grid;
  limit_used : int; shown : limit; relief : sums; small_sums : sums; large_sums : sums }

let[@def] limit_right (l : limit_rule) (relief : sums) (shown : limit) (k : int) =
  k = shown.k && (match l with Fixed f -> k = f | Relief -> is_limit relief shown)

(* With [clip] the rings see the heights of the zone alone. *)
let[@def] answered (r : rule) (m : maps) (o : outcome) =
  let seen : grid = if r.clip then o.clipped else m.heights in
  holds (Clipped { heights = m.heights; zone = m.zone }) m.heights o.clipped
  && holds (positions seen m.zone r.small) m.heights o.small_position
  && holds (positions seen m.zone r.large) m.heights o.large_position
  && sums_of o.clipped o.relief && sums_of o.small_position o.small_sums && sums_of o.large_position o.large_sums
  && limit_right r.limit o.relief o.shown o.limit_used
  && holds (Landform { within = m.zone; small = o.small_position; large = o.large_position; slopes = m.slopes;
                       limit = o.limit_used; s = o.small_sums; l = o.large_sums }) m.heights o.classes

let[@def] nothing (o : outcome) =
  Iarray.length o.classes = 0 && Iarray.length o.clipped = 0
  && Iarray.length o.small_position = 0 && Iarray.length o.large_position = 0

let[@def] right (r : rule) (m : maps) (o : outcome) =
  if accepted m then o.status = 0 && answered r m o else o.status = 1 && nothing o

type row_number = {r : int | 0 <= r && r < 40_000}

(* {1 A map with the wanted number at every place} *)

(* One row, and all rows. *)
module Cells_ = struct
  type key = { w : wish; r : int }
  type elem = cell
  let[@def] test (k : key) (i : int) (v : cell) = let v : int = v in wanted k.w k.r i v
end
module Cells = Filled.Filled (Cells_)

module Lines_ = struct
  type key = { w : wish; like : grid }
  type elem = line
  let[@def] test (k : key) (r : int) (l : line) =
    Iarray.length l = width k.like r && Cells.all { w = k.w; r } 0 l (width k.like r)
end
module Lines = Filled.Filled (Lines_)

let rec (row_when @ total) (w : wish) (g : grid) (r : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | wanted w r i (at g r i)}) @ total) : {u : unit | row_holds w g r n} =
  row_holds_def w g r n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | wanted w r i (at g r i)} = each i in
    row_when w g r k fewer; each k
  end
[@@decreases let n : int = n in n]

let rec (rows_when @ total) (w : wish) (like : grid) (g : grid) (m : {m : int | 0 <= m})
    (each : ((r : {r : int | 0 <= r && r < m}) -> {u : unit | width g r = width like r && row_holds w g r (width like r)}) @ total) :
    {u : unit | rows_hold w like g m} =
  rows_hold_def w like g m;
  if m = 0 then () else begin
    let k : {k : int | k = m - 1 && 0 <= k} = m - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | width g r = width like r && row_holds w g r (width like r)} = each r in
    rows_when w like g k fewer; each k
  end
[@@decreases let m : int = m in m]

type number = {v : int | v = -1_000_000_000_000 || (-20_000_000_000 <= v && v <= 20_000_000_000)}

let map (w : wish) (like : grid) (make : (r : row_number) -> (i : row_number) -> {v : number | wanted w r i v}) :
    {g : grid | holds w like g} =
  let m : {m : int | m = Iarray.length like && 0 <= m && m <= 40_000} = Iarray.length like in
  let lines : Lines_.key = { w; like } in
  let line (r : {r : int | 0 <= r && r < m}) : {l : line | Lines_.test lines r l} =
    let n : {n : int | n = width like r && 0 <= n && n <= 40_000} = width_of like r in
    let cells : Cells_.key = { w; r } in
    let one (i : {i : int | 0 <= i && i < n}) : {v : cell | Cells_.test cells i v} =
      let v : cell = make r i in
      ghost_ (Cells_.test_def cells i v);
      v in
    let l : line = Cells.fill cells n one 0 n in
    ghost_ (Lines_.test_def lines r l);
    l in
  let g : grid = Lines.fill lines m line 0 m in
  ghost_ (
    let (row @ total) (r : {r : int | 0 <= r && r < m}) : {u : unit | width g r = width like r && row_holds w g r (width like r)} =
      let l : line = Iarray.Refined.get g r in
      Lines.at lines 0 g m r; Lines.good_def lines 0 g r; Lines_.test_def lines r l; width_def g r; width_range like r;
      let n : {n : int | n = width like r && 0 <= n} = width like r in
      let cells : Cells_.key = { w; r } in
      let (each @ total) (i : {i : int | 0 <= i && i < n}) : {u : unit | wanted w r i (at g r i)} =
        Cells.at cells 0 l n i; Cells.good_def cells 0 l i; Cells_.test_def cells i (Iarray.Refined.get l i);
        at_def g r i; cell_of_def l i in
      row_when w g r n each in
    holds_def w like g; rows_when w like g m row);
  g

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

let (slope_small @ total) (heights : grid) (east : int iarray) (south : int iarray) (r : int) (i : int) :
    {u : unit | let v = slope_level heights east south r i in v = none () || (0 <= v && v <= 4)} =
  slope_level_def heights east south r i;
  let n = Exact.rise (at heights r (i + 1) - at heights r (i - 1)) (at heights (r + 1) i - at heights (r - 1) i) (length_at east r) (length_at south r) in
  let d = Exact.ground (length_at east r) (length_at south r) in
  level_def n d

let (class_small @ total) (zone : grid) (small : grid) (large : grid) (slopes : grid) (k : int) (s : sums) (l : sums) (r : int) (i : int) :
    {u : unit | let v = class_at zone small large slopes k s l r i in 1 <= v && v <= 15} =
  class_at_def zone small large slopes k s l r i;
  let v : int = at slopes r i in
  landform_def (place_of s k (at small r i)) (place_of l k (at large r i)) v;
  by_slope_def v 5 6 8 1 3; by_slope_def v 7 8 8 2 3

(* {1 The program} *)

let position_map (g : grid) (zone : grid) (k : annulus) (t : {t : tools | ready g k t}) (like : grid) :
    {p : grid | holds (positions g zone k) like p} =
  let w : wish = Position { from = g; area = zone; ring = k } in
  ghost_ (positions_def g zone k);
  map w like (fun r i ->
    if value zone r i = 1 then begin
      let v = position_of g k t r i in
      ghost_ (wanted_def w r i v; is_position_def g k r i v);
      v
    end else begin ghost_ (wanted_def w r i (none ())); none () end)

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

let limit_for (l : limit_rule) (relief : sums) : {s : limit | limit_right l relief s s.k} =
  let shown : limit = match l with Fixed k -> { k; step = 0; before = 0 } | Relief -> Limits.find relief in
  ghost_ (limit_right_def l relief shown shown.k);
  shown

let empty : {g : grid | Iarray.length g = 0} = [: :]

(* Not total: filling can run out of memory. *)
let landforms (r : rule) (m : maps) : {o : outcome | right r m o} =
  if check_accepted m then begin
    let clip : wish = Clipped { heights = m.heights; zone = m.zone } in
    let clipped : {g : grid | holds clip m.heights g} = map clip m.heights (fun r i ->
      let v = clip_at m.heights m.zone r i in
      ghost_ (wanted_def clip r i v);
      v) in
    let seen : grid = if r.clip then clipped else m.heights in
    let cells = table Cells seen in
    let heights = table Heights seen in
    let small_position = position_map seen m.zone r.small (tools_for seen r.small cells heights) m.heights in
    let large_position = position_map seen m.zone r.large (tools_for seen r.large cells heights) m.heights in
    let relief = sums_for clipped in
    let s = sums_for small_position in
    let l = sums_for large_position in
    ghost_ (spread_from_0 small_position s; spread_from_0 large_position l);
    let shown = limit_for r.limit relief in
    let k = shown.k in
    let cs = cuts_for s k in
    let cl = cuts_for l k in
    let form : wish = Landform { within = m.zone; small = small_position; large = large_position; slopes = m.slopes; limit = k; s; l } in
    let classes : {g : grid | holds form m.heights g} = map form m.heights (fun r i ->
      let v = class_of m.zone small_position large_position m.slopes k s l cs cl r i in
      ghost_ (wanted_def form r i v; class_small m.zone small_position large_position m.slopes k s l r i);
      v) in
    let o = { status = 0; classes; small_position; large_position; clipped; limit_used = k; shown; relief; small_sums = s; large_sums = l } in
    ghost_ (answered_def r m o; right_def r m o);
    o
  end else begin
    let z = { n = 0Z; sum = 0Z; squares = 0Z } in
    let o = { status = 1; classes = empty; small_position = empty; large_position = empty; clipped = empty; limit_used = 3000;
              shown = { k = 3000; step = 0; before = 0 }; relief = z; small_sums = z; large_sums = z } in
    ghost_ (right_def r m o; nothing_def o);
    o
  end

(* {1 From elevation}  The slopes come from the same heights, also those outside the zone. *)

type land_maps = { ground : grid; area : grid; east : int iarray; south : int iarray }

let[@def] rec all_positive (a : int iarray) (m : int) =
  if 0 < m then 0 < length_at a (m - 1) && all_positive a (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

(* Every row has a width and a height of its pixels, above 0, and the zone the shape of the heights. *)
let[@def] surveyed (m : land_maps) =
  Iarray.length m.east = Iarray.length m.ground && Iarray.length m.south = Iarray.length m.ground
  && all_positive m.east (Iarray.length m.ground) && all_positive m.south (Iarray.length m.ground)
  && same_shape m.area m.ground

let[@def] slopes_of (m : land_maps) = Slope { relief = m.ground; east = m.east; south = m.south }

type answer = { found : outcome; slope_map : grid }

let[@def] with_slopes (m : land_maps) (slopes : grid) = { heights = m.ground; zone = m.area; slopes }

(* An answer has the slopes of the rule and the landforms that [right] describes, with these slopes. *)
let[@def] from_right (r : rule) (m : land_maps) (a : answer) =
  if surveyed m then
    a.found.status = 0 && holds (slopes_of m) m.ground a.slope_map && accepted (with_slopes m a.slope_map)
    && answered r (with_slopes m a.slope_map) a.found
  else a.found.status = 1 && nothing a.found && Iarray.length a.slope_map = 0

let rec (check_positive @ total) (a : int iarray) (m : {m : int | 0 <= m}) : {b : bool | b = all_positive a m} =
  ghost_ (all_positive_def a m);
  if m = 0 then true else 0 < length_of a (m - 1) && check_positive a (m - 1)
[@@decreases let m : int = m in m]

let (check_surveyed @ total) (m : land_maps) : {b : bool | b = surveyed m} =
  ghost_ (surveyed_def m);
  let n = Iarray.length m.ground in
  Iarray.length m.east = n && Iarray.length m.south = n && check_positive m.east n && check_positive m.south n
  && check_shape m.area m.ground

let rec (same_as_held @ total) (w : wish) (like : grid) (g : grid) (m : {m : int | 0 <= m && rows_hold w like g m}) :
    {u : unit | same_widths g like m} =
  rows_hold_def w like g m; same_widths_def g like m;
  if m = 0 then () else same_as_held w like g (m - 1)
[@@decreases let m : int = m in m]

let slope_map_of (m : land_maps) : {g : grid | holds (slopes_of m) m.ground g} =
  let w : wish = Slope { relief = m.ground; east = m.east; south = m.south } in
  ghost_ (slopes_of_def m);
  map w m.ground (fun r i ->
    let v = slope_at m.ground m.east m.south r i in
    ghost_ (wanted_def w r i v; slope_small m.ground m.east m.south r i);
    v)

let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =
  if check_surveyed m then begin
    let slopes = slope_map_of m in
    let m' = { heights = m.ground; zone = m.area; slopes } in
    ghost_ (surveyed_def m; with_slopes_def m slopes; accepted_def m'; holds_def (slopes_of m) m.ground slopes;
            same_shape_def slopes m.ground; same_as_held (slopes_of m) m.ground slopes (Iarray.length m.ground));
    let o = landforms r m' in
    let a = { found = o; slope_map = slopes } in
    ghost_ (right_def r m' o; from_right_def r m a);
    a
  end else begin
    let bad = { heights = [: [: 0 :] :]; zone = [: :]; slopes = [: :] } in
    let o = landforms r bad in
    let a = { found = o; slope_map = empty } in
    ghost_ (accepted_def bad; same_shape_def bad.zone bad.heights; right_def r bad o; from_right_def r m a);
    a
  end
