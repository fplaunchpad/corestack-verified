(* A map of codes moved to another grid: the value of the source pixel that holds the centre.

   Maps are those of [Zone]: codes 0 to 15, with 14 for no data and 15 for outside. *)
open Zone
open Grid_spec
open Grid_laws

(* {1 Maps on grids} *)

type grid = { rows : axis; cols : axis }

let[@def] width (z : rows) (r : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    Iarray.length v
  else 0

(* Pixel [i] of row [r], or 15 when there is none. *)
let[@def] at (z : rows) (r : int) (i : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    pixel v i
  else 15

let[@def] rec even (z : rows) (w : int) (n : int) =
  if 0 < n then width z (n - 1) = w && even z w (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The map has a row for each row of the grid, and in each a pixel for each column. *)
let[@def] fits (z : rows) (g : grid) =
  good g.rows && good g.cols && Iarray.length z = g.rows.size && even z g.cols.size g.rows.size

(* {1 The rule} *)

(* The code of a target pixel. [shown] is the code of the outline there: where it is 15, the
   pixel is outside. [found] is the code of the source pixel, 15 when there is none. Land inside
   has the class of its source pixel, 1 to 13, or no data when it has no source pixel, or one
   without a class. *)
let[@def] carried (shown : int) (found : int) = meaning (shown <> 15) found

let[@def] wanted (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (r : int) (i : int) =
  carried (at outline r i) (at from (Values.item row_of r) (Values.item col_of i))

let[@def] rec row_carried (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows)
    (r : int) (n : int) =
  if 0 < n then at z r (n - 1) = wanted from outline row_of col_of r (n - 1)
    && row_carried from outline row_of col_of z r (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_carried (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows)
    (w : int) (n : int) =
  if 0 < n then row_carried from outline row_of col_of z (n - 1) w
    && rows_carried from outline row_of col_of z w (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The input: the source map on its grid, the target grid, and a map on it whose code 15 says
   which pixels are outside. *)
type input = { from : rows; source : grid; target : grid; outline : rows }

let[@def] accepted (m : input) = fits m.from m.source && fits m.outline m.target

(* [status]: 0 when there is a map, 1 when the input is refused, 2 when something that was filled
   in is not what it has to be. Without a map, [map] has no rows and the lists no places. *)
type outcome = { status : int; row_of : int iarray; col_of : int iarray; map : rows }

(* [row_of], [col_of] and [map] are the lists of source rows and columns, and the map made with them. *)
let[@def] made (e : edge) (m : input) (row_of : int iarray) (col_of : int iarray) (map : rows) =
  placed e m.source.rows m.target.rows row_of && placed e m.source.cols m.target.cols col_of
  && fits map m.target && rows_carried m.from m.outline row_of col_of map m.target.cols.size m.target.rows.size

let[@def] right (e : edge) (m : input) (o : outcome) =
  if o.status = 0 then accepted m && made e m o.row_of o.col_of o.map
  else
    ((o.status = 1 && not (accepted m)) || (o.status = 2 && accepted m))
    && Iarray.length o.map = 0 && Iarray.length o.row_of = 0 && Iarray.length o.col_of = 0

(* {1 What is accepted} *)

let rec (even_when @ total) (z : rows) (w : int) (n : {n : int | 0 <= n})
    (each : ((r : {r : int | 0 <= r && r < n}) -> {u : unit | width z r = w}) @ total) : {u : unit | even z w n} =
  even_def z w n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | width z r = w} = each r in
    even_when z w k fewer; each k
  end
[@@decreases let n : int = n in n]

let rec (even_at @ total) (z : rows) (w : int) (n : {n : int | 0 <= n && even z w n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | width z r = w} =
  even_def z w n;
  if r = n - 1 then () else even_at z w (n - 1) r
[@@decreases let n : int = n in n]

(* Steps above 0, and for each map a row for each row of its grid and a pixel for each column: that is enough. *)
let (enough @ total) (m : {m : input | 0Z < m.source.rows.step && 0Z < m.source.cols.step && 0Z < m.target.rows.step
      && 0Z < m.target.cols.step && 0 <= m.source.cols.size && 0 <= m.target.cols.size
      && Iarray.length m.from = m.source.rows.size && Iarray.length m.outline = m.target.rows.size})
    (source : ((r : {r : int | 0 <= r && r < m.source.rows.size}) -> {u : unit | width m.from r = m.source.cols.size}) @ total)
    (target : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> {u : unit | width m.outline r = m.target.cols.size}) @ total) :
    {u : unit | accepted m} =
  let h : {h : int | h = m.source.rows.size && 0 <= h} = Iarray.length m.from in
  let k : {k : int | k = m.target.rows.size && 0 <= k} = Iarray.length m.outline in
  accepted_def m; fits_def m.from m.source; fits_def m.outline m.target;
  good_def m.source.rows; good_def m.source.cols; good_def m.target.rows; good_def m.target.cols;
  let (one @ total) (r : {r : int | 0 <= r && r < h}) : {u : unit | width m.from r = m.source.cols.size} = source r in
  let (two @ total) (r : {r : int | 0 <= r && r < k}) : {u : unit | width m.outline r = m.target.cols.size} = target r in
  even_when m.from m.source.cols.size h one; even_when m.outline m.target.cols.size k two

(* And all of it is needed. *)
let (needed @ total) (m : {m : input | accepted m}) (r : int) :
    {u : unit | 0Z < m.source.rows.step && 0Z < m.source.cols.step && 0Z < m.target.rows.step && 0Z < m.target.cols.step
      && 0 <= m.source.cols.size && 0 <= m.target.cols.size
      && Iarray.length m.from = m.source.rows.size && Iarray.length m.outline = m.target.rows.size
      && (not (0 <= r && r < m.source.rows.size) || width m.from r = m.source.cols.size)
      && (not (0 <= r && r < m.target.rows.size) || width m.outline r = m.target.cols.size)} =
  accepted_def m; fits_def m.from m.source; fits_def m.outline m.target;
  good_def m.source.rows; good_def m.source.cols; good_def m.target.rows; good_def m.target.cols;
  (if 0 <= r && r < m.source.rows.size then even_at m.from m.source.cols.size m.source.rows.size r else ());
  if 0 <= r && r < m.target.rows.size then even_at m.outline m.target.cols.size m.target.rows.size r else ()

(* {1 What it says about each place} *)

let (beyond @ total) (z : rows) (r : int) (i : {i : int | i < 0 || width z r <= i}) : {u : unit | at z r i = 15} =
  at_def z r i; width_def z r;
  if 0 <= r && r < Iarray.length z then pixel_def (Iarray.Refined.get z r) i else ()

let (code_range @ total) (z : rows) (r : int) (i : int) : {u : unit | 0 <= at z r i && at z r i <= 15} =
  at_def z r i;
  if 0 <= r && r < Iarray.length z then Laws.pixel_range (Iarray.Refined.get z r) i else ()

let rec (row_place @ total) (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows)
    (r : int) (n : {n : int | 0 <= n && row_carried from outline row_of col_of z r n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | at z r i = wanted from outline row_of col_of r i} =
  row_carried_def from outline row_of col_of z r n;
  if i = n - 1 then () else row_place from outline row_of col_of z r (n - 1) i
[@@decreases let n : int = n in n]

let rec (rows_place @ total) (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows)
    (w : int) (n : {n : int | 0 <= n && rows_carried from outline row_of col_of z w n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | row_carried from outline row_of col_of z r w} =
  rows_carried_def from outline row_of col_of z w n;
  if r = n - 1 then () else rows_place from outline row_of col_of z w (n - 1) r
[@@decreases let n : int = n in n]

type answer = {o : outcome | o.status = 0}

(* Each pixel of the target, with its source pixel, and all places beyond the target. *)
let (every_place @ total) (e : edge) (m : input) (o : {o : answer | right e m o}) (r : int) (i : int) :
    {u : unit | if 0 <= r && r < m.target.rows.size && 0 <= i && i < m.target.cols.size then
        under e m.source.rows m.target.rows r (Values.item o.row_of r)
        && under e m.source.cols m.target.cols i (Values.item o.col_of i)
        && at o.map r i = carried (at m.outline r i) (at m.from (Values.item o.row_of r) (Values.item o.col_of i))
      else at o.map r i = 15} =
  let h = m.target.rows.size in let w = m.target.cols.size in
  right_def e m o; made_def e m o.row_of o.col_of o.map; fits_def o.map m.target;
  if 0 <= r && r < h then begin
    even_at o.map w h r;
    if 0 <= i && i < w then begin
      placed_def e m.source.rows m.target.rows o.row_of; placed_def e m.source.cols m.target.cols o.col_of;
      placed_at e m.source.rows m.target.rows o.row_of h r; placed_at e m.source.cols m.target.cols o.col_of w i;
      rows_place m.from m.outline o.row_of o.col_of o.map w h r;
      row_place m.from m.outline o.row_of o.col_of o.map r w i;
      wanted_def m.from m.outline o.row_of o.col_of r i
    end else beyond o.map r i
  end else begin width_def o.map r; at_def o.map r i end

(* The same without the lists: when source pixel ([y], [x]) holds the centre of a target pixel, the
   target pixel has its code. *)
let (arrives @ total) (e : edge) (m : input) (o : {o : answer | right e m o})
    (r : {r : int | 0 <= r && r < m.target.rows.size}) (i : {i : int | 0 <= i && i < m.target.cols.size})
    (y : {y : int | 0 <= y && y < m.source.rows.size && inside e m.source.rows y (Twice.centre m.target.rows r)})
    (x : {x : int | 0 <= x && x < m.source.cols.size && inside e m.source.cols x (Twice.centre m.target.cols i)}) :
    {u : unit | at o.map r i = carried (at m.outline r i) (at m.from y x)} =
  let p = Twice.centre m.target.rows r in let q = Twice.centre m.target.cols i in
  every_place e m o r i; right_def e m o; accepted_def m; fits_def m.from m.source;
  let y' : {k : int | k = Values.item o.row_of r} = Values.item o.row_of r in
  let x' : {k : int | k = Values.item o.col_of i} = Values.item o.col_of i in
  let _ : {n : int | n = Iarray.length m.from && n <= 40_000} = Iarray.length m.from in
  even_at m.from m.source.cols.size m.source.rows.size y; width_def m.from y;
  let v : row = Iarray.Refined.get m.from y in
  let _ : {n : int | n = Iarray.length v && n <= 40_000} = Iarray.length v in
  under_def e m.source.rows m.target.rows r y'; under_def e m.source.cols m.target.cols i x';
  not_both e m.source.rows p y; not_both e m.source.cols q x;
  unique e m.source.rows p y y'; unique e m.source.cols q x x'

(* A centre that no source pixel holds, above, below or beside the source, has no data. *)
let (nothing_there @ total) (e : edge) (m : input) (o : {o : answer | right e m o})
    (r : {r : int | 0 <= r && r < m.target.rows.size})
    (i : {i : int | 0 <= i && i < m.target.cols.size
      && (outside e m.source.rows (Twice.centre m.target.rows r) || outside e m.source.cols (Twice.centre m.target.cols i))}) :
    {u : unit | at o.map r i = if at m.outline r i = 15 then 15 else 14} =
  let p = Twice.centre m.target.rows r in let q = Twice.centre m.target.cols i in
  every_place e m o r i; right_def e m o; accepted_def m; fits_def m.from m.source;
  let y : {k : int | k = Values.item o.row_of r} = Values.item o.row_of r in
  let x : {k : int | k = Values.item o.col_of i} = Values.item o.col_of i in
  under_def e m.source.rows m.target.rows r y; under_def e m.source.cols m.target.cols i x;
  carried_def (at m.outline r i) (at m.from y x); meaning_def (at m.outline r i <> 15) (at m.from y x);
  let _ : {n : int | n = Iarray.length m.from && n <= 40_000} = Iarray.length m.from in
  if y = -1 then at_def m.from y x
  else begin
    even_at m.from m.source.cols.size m.source.rows.size y; width_def m.from y;
    let v : row = Iarray.Refined.get m.from y in
    let _ : {n : int | n = Iarray.length v && n <= 40_000} = Iarray.length v in
    if x = -1 then beyond m.from y x
    else begin
      if outside e m.source.rows p then not_both e m.source.rows p y else not_both e m.source.cols q x
    end
  end

(* The map has the outline that was given. *)
let (same_outline @ total) (e : edge) (m : input) (o : {o : answer | right e m o})
    (r : {r : int | 0 <= r && r < m.target.rows.size}) (i : {i : int | 0 <= i && i < m.target.cols.size}) :
    {u : unit | (at o.map r i = 15) = (at m.outline r i = 15)} =
  every_place e m o r i;
  let found = at m.from (Values.item o.row_of r) (Values.item o.col_of i) in
  carried_def (at m.outline r i) found; meaning_def (at m.outline r i <> 15) found

(* Without status 0 there is no map and no list. *)
let (nothing_given @ total) (e : edge) (m : input) (o : {o : outcome | right e m o && o.status <> 0}) :
    {u : unit | Iarray.length o.map = 0 && Iarray.length o.row_of = 0 && Iarray.length o.col_of = 0} = right_def e m o

(* {1 When there is an answer}  Accepted input, a list and a map with the right value in each place: that is
   all that [made] asks for. So only filling them in wrongly can leave accepted input without a map. *)

let rec (row_when @ total) (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows) (r : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | at z r i = wanted from outline row_of col_of r i}) @ total) : {u : unit | row_carried from outline row_of col_of z r n} =
  row_carried_def from outline row_of col_of z r n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | at z r i = wanted from outline row_of col_of r i} = each i in
    row_when from outline row_of col_of z r k fewer; each k
  end
[@@decreases let n : int = n in n]

let rec (rows_when @ total) (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows) (w : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | row_carried from outline row_of col_of z i w}) @ total) : {u : unit | rows_carried from outline row_of col_of z w n} =
  rows_carried_def from outline row_of col_of z w n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | row_carried from outline row_of col_of z i w} = each i in
    rows_when from outline row_of col_of z w k fewer; each k
  end
[@@decreases let n : int = n in n]

let (made_when @ total) (e : edge) (m : {m : input | accepted m})
    (row_of : {l : int iarray | Iarray.length l = m.target.rows.size}) (col_of : {l : int iarray | Iarray.length l = m.target.cols.size})
    (z : {z : rows | fits z m.target})
    (row : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> {u : unit | under e m.source.rows m.target.rows r (Values.item row_of r)}) @ total)
    (col : ((i : {i : int | 0 <= i && i < m.target.cols.size}) -> {u : unit | under e m.source.cols m.target.cols i (Values.item col_of i)}) @ total)
    (each : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> (i : {i : int | 0 <= i && i < m.target.cols.size}) ->
      {u : unit | at z r i = wanted m.from m.outline row_of col_of r i}) @ total) : {u : unit | made e m row_of col_of z} =
  let h : {h : int | h = m.target.rows.size && 0 <= h} = Iarray.length row_of in
  let w : {w : int | w = m.target.cols.size && 0 <= w} = Iarray.length col_of in
  let (rows @ total) (r : {r : int | 0 <= r && r < h}) : {u : unit | under e m.source.rows m.target.rows r (Values.item row_of r)} = row r in
  let (cols @ total) (i : {i : int | 0 <= i && i < w}) : {u : unit | under e m.source.cols m.target.cols i (Values.item col_of i)} = col i in
  let (line @ total) (r : {r : int | 0 <= r && r < h}) : {u : unit | row_carried m.from m.outline row_of col_of z r w} =
    let (place @ total) (i : {i : int | 0 <= i && i < w}) : {u : unit | at z r i = wanted m.from m.outline row_of col_of r i} = each r i in
    row_when m.from m.outline row_of col_of z r w place in
  made_def e m row_of col_of z; placed_def e m.source.rows m.target.rows row_of; placed_def e m.source.cols m.target.cols col_of;
  under_when e m.source.rows m.target.rows row_of h rows; under_when e m.source.cols m.target.cols col_of w cols;
  rows_when m.from m.outline row_of col_of z w h line

(* {1 Code} *)

let[@inline] (value @ total) (z : rows) (r : int) (i : int) : {v : int | v = at z r i} =
  ghost_ (at_def z r i);
  if 0 <= r && r < Iarray.length z then begin
    let v : row = Iarray.Refined.get z r in
    ghost_ (pixel_def v i);
    if 0 <= i && i < Iarray.length v then Kernel.get v i else 15
  end else 15

let (width_of @ total) (z : rows) (r : int) : {n : int | n = width z r} =
  ghost_ (width_def z r);
  if 0 <= r && r < Iarray.length z then Iarray.length (Iarray.Refined.get z r) else 0

let rec (check_even @ total) (z : rows) (w : int) (n : {n : int | 0 <= n}) : {b : bool | b = even z w n} =
  ghost_ (even_def z w n);
  if n = 0 then true else width_of z (n - 1) = w && check_even z w (n - 1)
[@@decreases let n : int = n in n]

let (check_fits @ total) (z : rows) (g : grid) : {b : bool | b = fits z g} =
  ghost_ (fits_def z g; good_def g.rows);
  Place.is_good g.rows && Place.is_good g.cols && Iarray.length z = g.rows.size && check_even z g.cols.size g.rows.size

let[@inline] (wanted_of @ total) (from : rows) (outline : rows) (y : int) (col_of : int iarray)
    (row_of : int iarray) (r : {r : int | y = Values.item row_of r}) (i : int) :
    {g : code | g = wanted from outline row_of col_of r i} =
  let x = Values.get col_of i in
  ghost_ (wanted_def from outline row_of col_of r i; carried_def (at outline r i) (at from y x));
  Kernel.code (value outline r i <> 15) (value from y x)

let rec (check_row @ total) (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows)
    (r : int) (y : {y : int | y = Values.item row_of r}) (n : {n : int | 0 <= n}) :
    {b : bool | b = row_carried from outline row_of col_of z r n} =
  ghost_ (row_carried_def from outline row_of col_of z r n);
  if n = 0 then true
  else value z r (n - 1) = wanted_of from outline y col_of row_of r (n - 1)
    && check_row from outline row_of col_of z r y (n - 1)
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (from : rows) (outline : rows) (row_of : int iarray) (col_of : int iarray) (z : rows)
    (w : {w : int | 0 <= w}) (n : {n : int | 0 <= n}) : {b : bool | b = rows_carried from outline row_of col_of z w n} =
  ghost_ (rows_carried_def from outline row_of col_of z w n);
  if n = 0 then true
  else check_row from outline row_of col_of z (n - 1) (Values.get row_of (n - 1)) w
    && check_rows from outline row_of col_of z w (n - 1)
[@@decreases let n : int = n in n]

let nothing : {z : rows | Iarray.length z = 0} = [: :]
let no_places : {l : int iarray | Iarray.length l = 0} = [: :]

(* The outcome from lists and a map that may hold anything: there is an answer exactly when the
   input is accepted and they are what they have to be. *)
let (moved_from @ total) (e : edge) (m : input) (row_of : int iarray) (col_of : int iarray) (map : rows) :
    {o : outcome | right e m o && (o.status = 1) = not (accepted m)
      && (o.status = 0) = (accepted m && made e m row_of col_of map)} =
  ghost_ (accepted_def m; fits_def m.from m.source; fits_def m.outline m.target; made_def e m row_of col_of map;
          good_def m.target.cols; good_def m.target.rows);
  if check_fits m.from m.source && check_fits m.outline m.target then
    if Place.check_placed e m.source.rows m.target.rows row_of && Place.check_placed e m.source.cols m.target.cols col_of
      && check_fits map m.target && check_rows m.from m.outline row_of col_of map m.target.cols.size m.target.rows.size
    then begin
      let o = { status = 0; row_of; col_of; map } in
      ghost_ (right_def e m o); o
    end else begin
      let o = { status = 2; row_of = no_places; col_of = no_places; map = nothing } in
      ghost_ (right_def e m o); o
    end
  else begin
    let o = { status = 1; row_of = no_places; col_of = no_places; map = nothing } in
    ghost_ (right_def e m o); o
  end

(* {2 Other values}  Soil codes, slopes and rain do not fit in the codes of [Zone]. The lists do not
   depend on the values, so any map can be read through them. *)

type sheet = int iarray iarray

(* Pixel [i] of row [r], or [missing] when there is none. *)
let[@def] cell (missing : int) (z : sheet) (r : int) (i : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : int iarray = Iarray.Refined.get z j in
    if 0 <= i && i < Iarray.length v then Values.item v i else missing
  else missing

(* A cell is the value at its own place, and [missing] above, below and beside the sheet. *)
let (cell_inside @ total) (missing : int) (z : sheet) (r : {r : int | 0 <= r && r < Iarray.length z})
    (v : {v : int iarray | v === Iarray.Refined.get z r}) (i : {i : int | 0 <= i && i < Iarray.length v}) :
    {u : unit | cell missing z r i = Iarray.Refined.get v i} =
  cell_def missing z r i; Values.item_def v i

let (cell_outside @ total) (missing : int) (z : sheet) (r : {r : int | r < 0 || Iarray.length z <= r}) (i : int) :
    {u : unit | cell missing z r i = missing} = cell_def missing z r i

let (cell_beside @ total) (missing : int) (z : sheet) (r : {r : int | 0 <= r && r < Iarray.length z})
    (v : {v : int iarray | v === Iarray.Refined.get z r}) (i : {i : int | i < 0 || Iarray.length v <= i}) :
    {u : unit | cell missing z r i = missing} = cell_def missing z r i

(* The value for the pixel ([r], [i]) of the target, and its source pixel. *)
type taken = { y : int; x : int; value : int }

let (take @ total) (e : edge) (source : grid) (target : grid) (missing : int) (z : sheet)
    (row_of : {l : int iarray | placed e source.rows target.rows l})
    (col_of : {l : int iarray | placed e source.cols target.cols l})
    (r : {r : int | 0 <= r && r < target.rows.size}) (i : {i : int | 0 <= i && i < target.cols.size}) :
    {t : taken | under e source.rows target.rows r t.y && under e source.cols target.cols i t.x
      && t.value = cell missing z t.y t.x} =
  let y = Values.get row_of r in let x = Values.get col_of i in
  ghost_ (placed_def e source.rows target.rows row_of; placed_def e source.cols target.cols col_of;
          placed_at e source.rows target.rows row_of target.rows.size r;
          placed_at e source.cols target.cols col_of target.cols.size i; cell_def missing z y x);
  let value =
    if 0 <= y && y < Iarray.length z then begin
      let v = Iarray.Refined.get z y in
      if 0 <= x && x < Iarray.length v then Values.get v x else missing
    end else missing in
  { y; x; value }

(* {2 The program} *)

(* The lists and the map, filled in. Each value is proved right for its place. Nothing is proved about
   how [Iarray.init] and [Input] put it there: [moved_from] compares each place with its definition. *)
let list (n : int) (f : int -> int) : int iarray = (Iarray.init : int -> local_ (int -> int) -> int iarray) n f

let sources (e : edge) (s : axis) (t : axis) : int iarray =
  if Place.is_good s && Place.is_good t && s.size <= 1_000_000_000_000 then begin
    let f (i : int) : {j : int | under e s t i j} = Place.under_of e s t i in list t.size (fun i -> f i)
  end else no_places

(* The list for other values, checked. It stops when the grids are not good. *)
let sure_sources (e : edge) (s : axis) (t : axis) : {l : int iarray | placed e s t l} =
  let l = sources e s t in
  if Place.is_good t then if Place.check_placed e s t l then l else failwith "no list of sources" else failwith "not a grid"

(* Not total: filling can run out of memory. *)
let regrid (e : edge) (m : input) : {o : outcome | right e m o && (o.status = 1) = not (accepted m)} =
  if check_fits m.from m.source && check_fits m.outline m.target then begin
    let row_of = sources e m.source.rows m.target.rows in
    let col_of = sources e m.source.cols m.target.cols in
    let map = Input.rows m.target.rows.size (fun r ->
      let y = Values.get row_of r in
      let f (i : int) : {g : code | g = wanted m.from m.outline row_of col_of r i} = wanted_of m.from m.outline y col_of row_of r i in
      Input.row m.target.cols.size (fun i -> value m.outline r i <> 15) (fun i -> f i)) in
    moved_from e m row_of col_of map
  end else moved_from e m no_places no_places nothing
