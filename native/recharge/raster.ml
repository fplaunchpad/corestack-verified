(* The code of section 3. In a row of pixels each edge of an outline counts for the pixels in front of one column, and enters the pixels from one
   column up to another, so a row changes in few columns and is the same between them. *)
open Bigint
open Fraction_spec
open Region_spec
open Raster_spec
module I = Stdlib

(* {1 The column where something ends} *)

(* c d < n for the columns in front of the result, and for no other. *)
let[@def transparent] ends_at (n : t) (d : {d : t | 0Z < d}) : t = (n - 1Z) / d + 1Z
let (ends_is @ total) (n : t) (d : {d : t | 0Z < d}) (c : t) : {u : unit | (c * d < n) === (c < (n - 1Z) / d + 1Z)} =
  let q = (n - 1Z) / d in let _ : {u : unit | q * d <= n - 1Z && n - 1Z < q * d + d} = () in
  if c <= q then (let _ : {u : unit | 0Z <= (q - c) * d} = () in ()) else (let _ : {u : unit | 0Z <= (c - q - 1Z) * d} = () in ())

type columns = {n : int | I.( <= ) 0 n && I.( <= ) n 1_000_000_000}
(* A column as a number of the machine, and one end of the row when it lies beyond that. *)
let[@def] clamp (cols : int) (k : t) : int = if k <= 0Z then 0 else if of_int cols <= k then cols else match to_int_opt k with Some k -> k | None -> 0
let (clamp_is @ total) (cols : columns) (k : t) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) : {u : unit | (of_int c < k) === I.( < ) c (clamp cols k) && I.( <= ) 0 (clamp cols k) && I.( <= ) (clamp cols k) cols} = clamp_def cols k

(* {1 One edge in one row} *)

type row = { south : t; north : t; middle : t }
(* The latitudes of row [r], and twice that of its centres. *)
let[@def] row_of (g : grid) (r : t) : row = let s : t = g.side in { south = g.top - (r + 1Z) * s; north = g.top - r * s; middle = 2Z * g.top - (2Z * r + 1Z) * s }
type limit = Never | Before of int

(* The edge counts for the centres in front of this column. *)
let[@def] east_of (g : grid) (cols : int) (w : row) (low : point) (high : point) : int =
  let s : t = g.side in let h = high.y - low.y in
  let d = 2Z * s * h in if 0Z < d then clamp cols (ends_at ((w.middle - 2Z * low.y) * (high.x - low.x) - (2Z * g.left + s - 2Z * low.x) * h) d) else 0
let[@def] counting (g : grid) (cols : int) (w : row) (e : edge) : limit =
  let a = w.middle < 2Z * e.a.y in let b = w.middle < 2Z * e.b.y in
  if a then (if b then Never else Before (east_of g cols w e.b e.a)) else if b then Before (east_of g cols w e.a e.b) else Never
let[@def] here (l : limit) (c : int) : bool = match l with Never -> false | Before k -> I.( < ) c k
let (place_is @ total) (left : t) (s : {s : t | 0Z < s}) (x : t) (low : t) (h : {h : t | 0Z < h}) (n : t) : {u : unit | ((2Z * left + (2Z * x + 1Z) * s - low * 2Z) * h < n) === (x < (n - (2Z * left + s - 2Z * low) * h - 1Z) / (2Z * s * h) + 1Z)} =
  let d = 2Z * s * h in let k = 2Z * left + s - 2Z * low in
  let _ : {u : unit | 0Z < d} = () in ends_is (n - k * h) d x;
  let _ : {u : unit | 2Z * left + (2Z * x + 1Z) * s - low * 2Z = k + 2Z * (x * s)} = () in
  let _ : {u : unit | (k + 2Z * (x * s)) * h = k * h + x * d} = () in ()
let (east_is @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (low : point) (high : {p : point | let m = (row_of g r).middle in 2Z * low.y <= m && m < 2Z * p.y}) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | is_east low high (centre g r (of_int c)) === I.( < ) c (east_of g cols (row_of g r) low high)} =
  let w = row_of g r in let x = of_int c in let s : t = g.side in let h = high.y - low.y in
  row_of_def g r; centre_def g r x; is_east_def low high (centre g r x); turn_def low high (centre g r x); east_of_def g cols w low high;
  let _ : {u : unit | 0Z < h} = () in let _ : {u : unit | 0Z < 2Z * s * h} = () in
  let z = centre g r x in let k : t = z.size in let _ : {u : unit | k = 2Z && low.x * k = low.x * 2Z && low.y * k = low.y * 2Z && z.sy = w.middle && z.sx = 2Z * g.left + (2Z * x + 1Z) * s} = () in
  let _ : {u : unit | (z.sx - low.x * k) * h = (2Z * g.left + (2Z * x + 1Z) * s - low.x * 2Z) * h} = () in
  let m = (w.middle - 2Z * low.y) * (high.x - low.x) in
  let _ : {u : unit | (z.sy - low.y * k) * (high.x - low.x) = m} = () in
  let _ : {u : unit | is_east low high z === ((z.sx - low.x * k) * h < m)} = () in
  place_is g.left s x low.x h m;
  clamp_is cols ((m - (2Z * g.left + s - 2Z * low.x) * h - 1Z) / (2Z * s * h) + 1Z) c
let (counting_is @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (e : edge) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | counts e (centre g r (of_int c)) === here (counting g cols (row_of g r) e) c} =
  let w = row_of g r in let s = centre g r (of_int c) in
  counting_def g cols w e; here_def (counting g cols w e) c; counts_def e s; is_north_def e.a s; is_north_def e.b s; row_of_def g r; centre_def g r (of_int c);
  let a = w.middle < 2Z * e.a.y in let b = w.middle < 2Z * e.b.y in
  if a then (if b then () else east_is g cols r e.b e.a c) else if b then east_is g cols r e.a e.b c else ()

(* The edge enters the pixels from one column up to and without another. *)
type span = { from_ : int; upto_ : int }
(* The first column whose east side is east of the place, and the first whose west side is not west of it. *)
let[@def] first_east (g : grid) (cols : int) (f : fraction) : int = let s : t = g.side in let d : t = f.d in let k = s * d in if 0Z < k then clamp cols ((f.n - g.left * d) / k) else 0
let[@def] first_past (g : grid) (cols : int) (f : fraction) : int = let s : t = g.side in let d : t = f.d in let k = s * d in if 0Z < k then clamp cols (ends_at (f.n - g.left * d) k) else 0
let[@def] entering (g : grid) (cols : int) (w : row) (e : edge) : span =
  if (w.south < e.a.y || w.south < e.b.y) && (e.a.y < w.north || e.b.y < w.north) then
    match stretch e w.south w.north with
    | Outside -> { from_ = 0; upto_ = 0 }
    | Along (from, upto) ->
      let a = first_east g cols from in let b = first_east g cols upto in let c = first_past g cols from in let d = first_past g cols upto in
      { from_ = (if I.( < ) a b then a else b); upto_ = (if I.( < ) c d then d else c) }
  else { from_ = 0; upto_ = 0 }
let[@def] within (s : span) (c : int) : bool = I.( <= ) s.from_ c && I.( < ) c s.upto_
let (sides_are @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (f : fraction) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | let s : t = g.side in less (whole (g.left + of_int c * s)) f === I.( < ) c (first_past g cols f) && less f (whole (g.left + (of_int c + 1Z) * s)) === I.( <= ) (first_east g cols f) c} =
  let s : t = g.side in let d : t = f.d in let k = s * d in let x = of_int c in let n = f.n - g.left * d in
  let west = whole (g.left + x * s) in let east = whole (g.left + (x + 1Z) * s) in
  whole_def (g.left + x * s); whole_def (g.left + (x + 1Z) * s); less_def west f; less_def f east; first_past_def g cols f; first_east_def g cols f;
  let _ : {u : unit | 0Z < k} = () in
  ends_is n k x; clamp_is cols (ends_at n k) c;
  let _ : {u : unit | (g.left + x * s) * d = g.left * d + x * k && (g.left + (x + 1Z) * s) * d = g.left * d + (x + 1Z) * k} = () in
  let q = n / k in clamp_is cols q c; ends_is (n + 1Z) k (x + 1Z);
  let _ : {u : unit | (n < (x + 1Z) * k) === (q < x + 1Z)} = () in ()
let (entering_is @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (e : edge) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | enters g e r (of_int c) === within (entering g cols (row_of g r) e) c} =
  let w = row_of g r in row_of_def g r; enters_def g e r (of_int c); entering_def g cols w e; within_def (entering g cols w e) c; stretch_def e w.south w.north;
  match stretch e w.south w.north with Outside -> () | Along (from, upto) -> sides_are g cols from c; sides_are g cols upto c

(* {1 One outline in one row} *)

type slice = { value_ : t; thresholds : int list list; spans : span list }
let[@def] rec odd_at (l : int list) (c : int) : bool = match l with [] -> false | k :: rest -> differ (I.( < ) c k) (odd_at rest c)
let[@def] rec some_odd (l : int list list) (c : int) : bool = match l with [] -> false | p :: rest -> odd_at p c || some_odd rest c
let[@def] rec some_span (l : span list) (c : int) : bool = match l with [] -> false | s :: rest -> within s c || some_span rest c
let[@def] is_taken (s : slice) (c : int) : bool = some_odd s.thresholds c || some_span s.spans c

let[@def] rec thresholds_of (g : grid) (cols : int) (w : row) (l : edge list) : int list =
  match l with [] -> [] | e :: rest -> (match counting g cols w e with Never -> thresholds_of g cols w rest | Before k -> k :: thresholds_of g cols w rest)
let[@def] rec all_thresholds (g : grid) (cols : int) (w : row) (l : edge list list) : int list list =
  match l with [] -> [] | p :: rest -> (match thresholds_of g cols w p with [] -> all_thresholds g cols w rest | k -> k :: all_thresholds g cols w rest)
let[@def] rec spans_of (g : grid) (cols : int) (w : row) (l : edge list) (onto : span list) : span list =
  match l with [] -> onto | e :: rest -> let s = entering g cols w e in if I.( < ) s.from_ s.upto_ then s :: spans_of g cols w rest onto else spans_of g cols w rest onto
let[@def] rec all_spans (g : grid) (cols : int) (w : row) (l : edge list list) : span list = match l with [] -> [] | p :: rest -> spans_of g cols w p (all_spans g cols w rest)

let rec (thresholds_are @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (l : edge list) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | odd_edges l (centre g r (of_int c)) === odd_at (thresholds_of g cols (row_of g r) l) c} =
  let w = row_of g r in odd_edges_def l (centre g r (of_int c)); thresholds_of_def g cols w l; odd_at_def (thresholds_of g cols w l) c;
  match l with [] -> () | e :: rest -> counting_is g cols r e c; here_def (counting g cols w e) c; thresholds_are g cols r rest c
let rec (all_thresholds_are @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (l : edge list list) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | in_some l (centre g r (of_int c)) === some_odd (all_thresholds g cols (row_of g r) l) c} =
  let w = row_of g r in in_some_def l (centre g r (of_int c)); all_thresholds_def g cols w l; some_odd_def (all_thresholds g cols w l) c; odd_at_def [] c;
  match l with [] -> () | p :: rest -> thresholds_are g cols r p c; all_thresholds_are g cols r rest c
let[@def] rec enters_some (g : grid) (l : edge list list) (r : t) (c : t) : bool = match l with [] -> false | p :: rest -> some_enters g p r c || enters_some g rest r c
let rec (spans_are @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (l : edge list) (onto : span list) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | (some_enters g l r (of_int c) || some_span onto c) === some_span (spans_of g cols (row_of g r) l onto) c} =
  let w = row_of g r in some_enters_def g l r (of_int c); spans_of_def g cols w l onto;
  match l with [] -> () | e :: rest -> entering_is g cols r e c; within_def (entering g cols w e) c; some_span_def (entering g cols w e :: spans_of g cols w rest onto) c; spans_are g cols r rest onto c
let rec (all_spans_are @ total) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (l : edge list list) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | enters_some g l r (of_int c) === some_span (all_spans g cols (row_of g r) l) c} =
  let w = row_of g r in enters_some_def g l r (of_int c); all_spans_def g cols w l; some_span_def [] c;
  match l with [] -> () | p :: rest -> spans_are g cols r p (all_spans g cols w rest) c; all_spans_are g cols r rest c

(* The edges of the parts enter what the rings enter. *)
let rec (path_enters @ total) (g : grid) (from : point) (p : path) (onto : edge list) (r : t) (c : t) : {u : unit | some_enters g (path_edges from p onto) r c === (some_enters g (path_edges from p []) r c || some_enters g onto r c)} =
  path_edges_def from p onto; path_edges_def from p []; some_enters_def g [] r c;
  match p with [] -> () | next :: rest -> let e = { a = from; b = next } in some_enters_def g (e :: path_edges next rest onto) r c; some_enters_def g (e :: path_edges next rest []) r c; path_enters g next rest onto r c
let rec (parts_enter @ total) (g : grid) (p : part) (r : t) (c : t) : {u : unit | some_enters g (edges_of_part p) r c === part_enters g p r c} =
  edges_of_part_def p; part_enters_def g p r c; some_enters_def g [] r c;
  match p with
  | [] -> ()
  | q :: more ->
    let onto = edges_of_part more in ring_edges_def q onto; ring_edges_def q []; parts_enter g more r c;
    match q with [] -> () | first :: rest -> let e = { a = last first rest; b = first } in some_enters_def g (e :: path_edges first rest onto) r c; some_enters_def g (e :: path_edges first rest []) r c; path_enters g first rest onto r c
let rec (region_enters_is @ total) (g : grid) (l : region) (r : t) (c : t) : {u : unit | enters_some g (edges_of l) r c === region_enters g l r c} =
  edges_of_def l; region_enters_def g l r c; enters_some_def g (edges_of l) r c; match l with [] -> () | p :: rest -> parts_enter g p r c; region_enters_is g rest r c

let[@def] slice_of (t : take) (g : grid) (cols : int) (w : row) (value_ : t) (l : edge list list) : slice =
  { value_; thresholds = all_thresholds g cols w l; spans = (match t with Centre -> [] | Touched -> all_spans g cols w l) }
let (slice_is @ total) (t : take) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (o : outline) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) :
    {u : unit | takes t g o r (of_int c) === is_taken (slice_of t g cols (row_of g r) o.value (edges_of o.parts)) c} =
  let w = row_of g r in let l = edges_of o.parts in let s = slice_of t g cols w o.value l in
  takes_def t g o r (of_int c); slice_of_def t g cols w o.value l; is_taken_def s c; some_span_def [] c;
  Region_laws.region_is o.parts (centre g r (of_int c)); all_thresholds_are g cols r l c; region_enters_is g o.parts r (of_int c); all_spans_are g cols r l c

(* {1 All outlines in one row} *)

(* An outline with its edges, and two latitudes with all of them between them. *)
type ready = { edges : edge list list; its_value : t; low : t; high : t }
let[@def] rec edges_between (l : edge list) (low : t) (high : t) : bool = match l with [] -> true | e :: rest -> low <= e.a.y && low <= e.b.y && e.a.y <= high && e.b.y <= high && edges_between rest low high
let[@def] rec parts_between (l : edge list list) (low : t) (high : t) : bool = match l with [] -> true | p :: rest -> edges_between p low high && parts_between rest low high
let[@def] is_ready (o : outline) (p : ready) : bool @ ghost = ghost_ (p.edges === edges_of o.parts && p.its_value = o.value && parts_between p.edges p.low p.high)
let[@def] rec are_ready (l : outline list) (m : ready list) : bool @ ghost = ghost_ (match l, m with [], [] -> true | o :: l, p :: m -> is_ready o p && are_ready l m | _ -> false)

let[@def] is_away (p : ready) (w : row) : bool = p.high <= w.south || w.north <= p.low
let rec (edges_away @ total) (g : grid) (cols : int) (r : t) (l : edge list) (p : {p : ready | edges_between l p.low p.high && is_away p (row_of g r)}) (onto : span list) :
    {u : unit | thresholds_of g cols (row_of g r) l === [] && spans_of g cols (row_of g r) l onto === onto} =
  let w = row_of g r in row_of_def g r; is_away_def p w; edges_between_def l p.low p.high; thresholds_of_def g cols w l; spans_of_def g cols w l onto;
  match l with
  | [] -> ()
  | e :: rest ->
    let s : t = g.side in let _ : {u : unit | w.middle = w.south + w.north && w.south + s = w.north} = (let _ : {u : unit | (r + 1Z) * s = r * s + s && (2Z * r + 1Z) * s = 2Z * (r * s) + s} = () in ()) in
    counting_def g cols w e; entering_def g cols w e; edges_away g cols r rest p onto
let rec (all_away @ total) (g : grid) (cols : int) (r : t) (l : edge list list) (p : {p : ready | parts_between l p.low p.high && is_away p (row_of g r)}) :
    {u : unit | all_thresholds g cols (row_of g r) l === [] && all_spans g cols (row_of g r) l === []} =
  let w = row_of g r in parts_between_def l p.low p.high; all_thresholds_def g cols w l; all_spans_def g cols w l; match l with [] -> () | q :: rest -> all_away g cols r rest p; edges_away g cols r q p []

let[@def] rec value_at (l : slice list) (c : int) (before : t) : t = match l with [] -> before | s :: rest -> value_at rest c (if is_taken s c then s.value_ else before)
let[@def] rec slices_of (t : take) (g : grid) (cols : int) (w : row) (l : ready list) : slice list =
  match l with
  | [] -> []
  | p :: rest -> if is_away p w then slices_of t g cols w rest else slice_of t g cols w p.its_value p.edges :: slices_of t g cols w rest
let rec (slices_are @ total) (t : take) (g : grid) (cols : {n : columns | of_int n = g.cols}) (r : t) (l : outline list) (m : {m : ready list | are_ready l m}) (c : {c : int | I.( <= ) 0 c && I.( < ) c cols}) (before : t) :
    {u : unit | value_after t g l r (of_int c) before = value_at (slices_of t g cols (row_of g r) m) c before} =
  let w = row_of g r in are_ready_def l m; value_after_def t g l r (of_int c) before; slices_of_def t g cols w m;
  match l, m with
  | o :: l, p :: m ->
    ghost_ (is_ready_def o p); slice_is t g cols r o c;
    let s = slice_of t g cols w o.value (edges_of o.parts) in
    slice_of_def t g cols w o.value p.edges;
    (if is_away p w then begin all_away g cols r p.edges p; is_taken_def s c; some_odd_def [] c; some_span_def [] c end
     else value_at_def (s :: slices_of t g cols w m) c before);
    slices_are t g cols r l m c (if takes t g o r (of_int c) then o.value else before)
  | _ -> value_at_def [] c before

(* {1 Where a row changes} *)

(* The first of [stop] and of the columns behind [c] at which a threshold stands. *)
let[@inline] (sooner @ total) (k : int) (c : int) (stop : {n : int | I.( < ) c n}) : {n : int | I.( < ) c n && I.( <= ) n stop && (I.( <= ) k c || I.( <= ) n k)} = if I.( < ) c k && I.( < ) k stop then k else stop
let[@def] rec steady_odd (l : int list) (c : int) (n : int) : bool = match l with [] -> true | k :: rest -> (I.( <= ) k c || I.( <= ) n k) && steady_odd rest c n
let[@def] rec steady_all (l : int list list) (c : int) (n : int) : bool = match l with [] -> true | p :: rest -> steady_odd p c n && steady_all rest c n
let[@def] rec steady_spans (l : span list) (c : int) (n : int) : bool = match l with [] -> true | s :: rest -> (I.( <= ) s.from_ c || I.( <= ) n s.from_) && (I.( <= ) s.upto_ c || I.( <= ) n s.upto_) && steady_spans rest c n
let[@def] rec steady (l : slice list) (c : int) (n : int) : bool = match l with [] -> true | s :: rest -> steady_all s.thresholds c n && steady_spans s.spans c n && steady rest c n
let rec (odd_less @ total) (l : int list) (c : int) (n : int) (m : {m : int | I.( <= ) m n && steady_odd l c n}) : {u : unit | steady_odd l c m} = steady_odd_def l c n; steady_odd_def l c m; match l with [] -> () | _ :: rest -> odd_less rest c n m
let rec (all_less @ total) (l : int list list) (c : int) (n : int) (m : {m : int | I.( <= ) m n && steady_all l c n}) : {u : unit | steady_all l c m} = steady_all_def l c n; steady_all_def l c m; match l with [] -> () | p :: rest -> odd_less p c n m; all_less rest c n m
let rec (spans_less @ total) (l : span list) (c : int) (n : int) (m : {m : int | I.( <= ) m n && steady_spans l c n}) : {u : unit | steady_spans l c m} = steady_spans_def l c n; steady_spans_def l c m; match l with [] -> () | _ :: rest -> spans_less rest c n m

let rec (next_odd @ total) (l : int list) (c : int) (stop : {n : int | I.( < ) c n}) : {n : int | I.( < ) c n && I.( <= ) n stop && steady_odd l c n} =
  ghost_ (steady_odd_def l c stop);
  match l with [] -> stop | k :: rest -> let m = next_odd rest c stop in let n = sooner k c m in ghost_ (odd_less rest c m n; steady_odd_def l c n); n
let rec (next_all @ total) (l : int list list) (c : int) (stop : {n : int | I.( < ) c n}) : {n : int | I.( < ) c n && I.( <= ) n stop && steady_all l c n} =
  ghost_ (steady_all_def l c stop);
  match l with [] -> stop | p :: rest -> let m = next_all rest c stop in let n = next_odd p c m in ghost_ (all_less rest c m n; steady_all_def l c n); n
let rec (next_span @ total) (l : span list) (c : int) (stop : {n : int | I.( < ) c n}) : {n : int | I.( < ) c n && I.( <= ) n stop && steady_spans l c n} =
  ghost_ (steady_spans_def l c stop);
  match l with [] -> stop | s :: rest -> let m = next_span rest c stop in let n = sooner s.from_ c (sooner s.upto_ c m) in ghost_ (spans_less rest c m n; steady_spans_def l c n); n
let rec (slices_less @ total) (l : slice list) (c : int) (n : int) (m : {m : int | I.( <= ) m n && steady l c n}) : {u : unit | steady l c m} =
  steady_def l c n; steady_def l c m; match l with [] -> () | s :: rest -> all_less s.thresholds c n m; spans_less s.spans c n m; slices_less rest c n m
let rec (next_change @ total) (l : slice list) (c : int) (stop : {n : int | I.( < ) c n}) : {n : int | I.( < ) c n && I.( <= ) n stop && steady l c n} =
  ghost_ (steady_def l c stop);
  match l with
  | [] -> stop
  | s :: rest ->
    let m = next_change rest c stop in let k = next_span s.spans c m in let n = next_all s.thresholds c k in
    ghost_ (slices_less rest c m n; spans_less s.spans c k n; steady_def l c n); n

let rec (odd_same @ total) (l : int list) (c : int) (n : int) (k : {k : int | I.( <= ) c k && I.( < ) k n && steady_odd l c n}) : {u : unit | odd_at l k === odd_at l c} =
  steady_odd_def l c n; odd_at_def l k; odd_at_def l c; match l with [] -> () | _ :: rest -> odd_same rest c n k
let rec (all_same @ total) (l : int list list) (c : int) (n : int) (k : {k : int | I.( <= ) c k && I.( < ) k n && steady_all l c n}) : {u : unit | some_odd l k === some_odd l c} =
  steady_all_def l c n; some_odd_def l k; some_odd_def l c; match l with [] -> () | p :: rest -> odd_same p c n k; all_same rest c n k
let rec (span_same @ total) (l : span list) (c : int) (n : int) (k : {k : int | I.( <= ) c k && I.( < ) k n && steady_spans l c n}) : {u : unit | some_span l k === some_span l c} =
  steady_spans_def l c n; some_span_def l k; some_span_def l c; match l with [] -> () | s :: rest -> within_def s k; within_def s c; span_same rest c n k
let rec (value_same @ total) (l : slice list) (c : int) (n : int) (k : {k : int | I.( <= ) c k && I.( < ) k n && steady l c n}) (before : t) : {u : unit | value_at l k before = value_at l c before} =
  steady_def l c n; value_at_def l k before; value_at_def l c before;
  match l with [] -> () | s :: rest -> is_taken_def s k; is_taken_def s c; all_same s.thresholds c n k; span_same s.spans c n k; value_same rest c n k (if is_taken s c then s.value_ else before)

(* {1 One row} *)

(* What a row needs: the outlines are those of the question and are there to say what the numbers mean. *)
type sheet = { t_ : take; g_ : grid; cols_ : int; row_ : t; slices : slice list }
let[@def] is_sheet (l : outline list) (m : ready list) (s : sheet) : bool @ ghost = ghost_ (
  I.( <= ) 0 s.cols_ && I.( <= ) s.cols_ 1_000_000_000 && of_int s.cols_ = s.g_.cols && are_ready l m && s.slices === slices_of s.t_ s.g_ s.cols_ (row_of s.g_ s.row_) m)
let (pixel_is @ total) (l : outline list) (m : ready list) (s : {s : sheet | is_sheet l m s}) (c : {c : int | I.( <= ) 0 c && I.( < ) c s.cols_}) : {u : unit | pixel s.t_ s.g_ l s.row_ (of_int c) = value_at s.slices c (missing ())} @ ghost = ghost_ (
  is_sheet_def l m s; pixel_def s.t_ s.g_ l s.row_ (of_int c); slices_are s.t_ s.g_ s.cols_ s.row_ l m c (missing ()))

(* The pixels from [c] up to [k] have the value [v], and [made] are those from [k] on. *)
let rec (fill @ total) (l : outline list @ ghost) (m : ready list @ ghost) (s : {s : sheet | is_sheet l m s}) (onto : t list @ ghost) (c : {c : int | I.( <= ) 0 c && I.( < ) c s.cols_}) (n : {n : int | I.( <= ) n s.cols_ && steady s.slices c n} @ ghost)
    (v : {v : t | v = value_at s.slices c (missing ())}) (k : {k : int | I.( <= ) c k && I.( <= ) k n}) (made : {a : t list | a === row_from s.t_ s.g_ l s.row_ (of_int k) onto}) : {a : t list | a === row_from s.t_ s.g_ l s.row_ (of_int c) onto} =
  if I.( = ) k c then made else begin
    let j = I.( - ) k 1 in
    ghost_ (is_sheet_def l m s; row_from_def s.t_ s.g_ l s.row_ (of_int j) onto; pixel_is l m s j; value_same s.slices c n j (missing ()));
    fill l m s onto c n v j (v :: made) end
[@@decreases let k : int = k in let c : int = c in if I.( <= ) 0 c && I.( <= ) c k then I.( - ) k c else 0]
let rec (cells @ total) (l : outline list @ ghost) (m : ready list @ ghost) (s : {s : sheet | is_sheet l m s}) (c : {c : int | I.( <= ) 0 c && I.( <= ) c s.cols_}) (onto : t list) : {a : t list | a === row_from s.t_ s.g_ l s.row_ (of_int c) onto} =
  ghost_ (is_sheet_def l m s; row_from_def s.t_ s.g_ l s.row_ (of_int c) onto);
  if I.( < ) c s.cols_ then begin
    let v = value_at s.slices c (missing ()) in let n = next_change s.slices c s.cols_ in
    let rest = cells l m s n onto in fill l m s (ghost_ onto) c (ghost_ n) v n rest end
  else onto
[@@decreases let c : int = c in let e : int = s.cols_ in if I.( <= ) 0 c && I.( <= ) c e then I.( - ) e c else 0]

(* {1 The map} *)

let rec (rows_of @ total) (t : take) (g : {g : grid | 0Z <= g.cols && g.cols <= 1_000_000_000Z}) (cols : {n : columns | of_int n = g.cols}) (l : outline list @ ghost) (m : {m : ready list | are_ready l m}) (r : t) : {a : t list | a === rows_from t g l r} =
  ghost_ (rows_from_def t g l r);
  if r < g.rows then begin
    let rest = rows_of t g cols l m (r + 1Z) in
    let s = { t_ = t; g_ = g; cols_ = cols; row_ = r; slices = slices_of t g cols (row_of g r) m } in
    ghost_ (is_sheet_def l m s); cells l (ghost_ m) s 0 rest end
  else []
[@@decreases if r < g.rows then g.rows - r else 0Z]

type reach = { least_ : t; most_ : t }
let rec (wider_edges @ total) (l : edge list) (a : t) (b : {b : t | edges_between l a b}) (c : {c : t | c <= a}) (d : {d : t | b <= d}) : {u : unit | edges_between l c d} = edges_between_def l a b; edges_between_def l c d; match l with [] -> () | _ :: rest -> wider_edges rest a b c d
let rec (wider_all @ total) (l : edge list list) (a : t) (b : {b : t | parts_between l a b}) (c : {c : t | c <= a}) (d : {d : t | b <= d}) : {u : unit | parts_between l c d} = parts_between_def l a b; parts_between_def l c d; match l with [] -> () | p :: rest -> wider_edges p a b c d; wider_all rest a b c d
let rec (reach_of @ total) (l : edge list) (z : reach) : {r : reach | edges_between l r.least_ r.most_ && r.least_ <= z.least_ && z.most_ <= r.most_} =
  match l with
  | [] -> ghost_ (edges_between_def l z.least_ z.most_); z
  | e :: rest ->
    let q = reach_of rest z in let r = { least_ = least e.a.y (least e.b.y q.least_); most_ = most e.a.y (most e.b.y q.most_) } in
    ghost_ (least_def e.b.y q.least_; most_def e.b.y q.most_; least_def e.a.y (least e.b.y q.least_); most_def e.a.y (most e.b.y q.most_); wider_edges rest q.least_ q.most_ r.least_ r.most_; edges_between_def l r.least_ r.most_); r
let rec (reach_of_all @ total) (l : edge list list) : {r : reach | parts_between l r.least_ r.most_} =
  match l with
  | [] -> let r = { least_ = 1_000_000_000_000_000_000Z; most_ = -1_000_000_000_000_000_000Z } in ghost_ (parts_between_def l r.least_ r.most_); r
  | p :: rest -> let q = reach_of_all rest in let r = reach_of p q in ghost_ (wider_all rest q.least_ q.most_ r.least_ r.most_; parts_between_def l r.least_ r.most_); r
let rec (ready_of @ total) (l : outline list) : {m : ready list | are_ready l m} =
  match l with
  | [] -> ghost_ (are_ready_def l []); []
  | o :: rest ->
    let m = ready_of rest in let edges = edges_of o.parts in let z = reach_of_all edges in let p = { edges; its_value = o.value; low = z.least_; high = z.most_ } in
    ghost_ (is_ready_def o p; are_ready_def l (p :: m)); p :: m

(* The answer for a map that is not refused. *)
let (figures @ total) (m : {m : map | map_refusal m = 0Z}) : {a : t list | a === map_figures m} =
  ghost_ (map_refusal_def m; map_figures_def m);
  match grid_of m with
  | No_side | Empty -> []
  | Grid g ->
    ghost_ (let _ : {u : unit | g.cols <= g.rows * g.cols} = (let _ : {u : unit | 0Z <= (g.rows - 1Z) * g.cols} = () in ()) in ());
    match to_int_opt g.cols with
    | None -> map_figures m
    | Some cols -> let rest = rows_of m.take g cols (ghost_ m.outlines) (ready_of m.outlines) 0Z in g.rows :: g.cols :: rest
