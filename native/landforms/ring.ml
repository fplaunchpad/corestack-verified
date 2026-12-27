(* Sums over a ring by running sums of the rows. Laws and code. *)
open Landforms_spec

(* {1 Bounds} *)

let (width_range @ total) (g : grid) (r : int) : {u : unit | 0 <= width g r && width g r <= 40_000} =
  width_def g r;
  if 0 <= r && r < Iarray.length g then begin
    let l : line = Iarray.Refined.get g r in
    let _ : {n : int | n = Iarray.length l && 0 <= n && n <= 40_000} = Iarray.length l in
    ()
  end else ()

let (beyond @ total) (g : grid) (r : int) (i : {i : int | i < 0 || width g r <= i}) :
    {u : unit | at g r i = none ()} =
  at_def g r i; width_def g r;
  if 0 <= r && r < Iarray.length g then cell_of_def (Iarray.Refined.get g r) i else ()

let (term_range @ total) (q : count) (g : grid) (r : int) (i : int) :
    {u : unit | -1_000_000 <= term q g r i && term q g r i <= 1_000_000
      && (match q with Cells -> 0 <= term q g r i && term q g r i <= 1 | Heights -> true)} =
  term_def q g r i

(* {1 Running sums of a row} *)

(* The sum over the columns before [k]. *)
let[@def] rec before (q : count) (g : grid) (r : int) (k : int) =
  if 0 < k then before q g r (k - 1) + term q g r (k - 1) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]

type column = {k : int | -100_000 <= k && k <= 100_000}

let rec (before_range @ total) (q : count) (g : grid) (r : int) (k : column) :
    {u : unit | -100_000_000_000 <= before q g r k && before q g r k <= 100_000_000_000
      && (0 < k || before q g r k = 0)
      && (k <= 0 || (-1_000_000 * k <= before q g r k && before q g r k <= 1_000_000 * k))} =
  before_def q g r k;
  if k <= 0 then () else begin before_range q g r (k - 1); term_range q g r (k - 1) end
[@@decreases let k : int = k in if 0 < k then k else 0]

(* Also west of the map, where there is nothing to add. *)
let (next @ total) (q : count) (g : grid) (r : int) (k : column) :
    {u : unit | k = 100_000 || before q g r (k + 1) = before q g r k + term q g r k} =
  if k = 100_000 then () else begin
    before_def q g r (k + 1); before_range q g r k; term_range q g r k;
    if k < 0 then begin before_def q g r k; width_range g r; beyond g r k; term_def q g r k end else ()
  end

(* East of the map the sum stays as it is. *)
let rec (stays @ total) (q : count) (g : grid) (r : int) (k : {k : column | width g r <= k}) :
    {u : unit | before q g r k = before q g r (width g r)} =
  width_range g r;
  if k = width g r then () else begin
    stays q g r (k - 1); before_def q g r k; beyond g r (k - 1); term_def q g r (k - 1)
  end
[@@decreases let k : int = k in k + 100_000]

(* Beside the map there is nothing. *)
let (stays_empty @ total) (q : count) (g : grid) (r : {r : int | r < 0 || Iarray.length g <= r}) (k : {k : column | 0 <= k}) :
    {u : unit | before q g r k = 0} =
  width_def g r; stays q g r k; before_def q g r 0

(* {1 A disc in place of a ring} *)

type size = {n : int | 0 <= n && n <= 100}

let[@def] rec disc_row (q : count) (g : grid) (s : int) (w : size) (r : int) (i : int) (dy : int) (n : int) =
  if -w <= n then
    disc_row q g s w r i dy (n - 1) + (if Exact.within s dy n then term q g (r + dy) (i + n) else 0)
  else 0
[@@decreases let n : int = n in if -w <= n then Bigint.add (Bigint.add (Bigint.of_int n) (Bigint.of_int w)) 1Z else 0Z]

let[@def] rec disc_rows (q : count) (g : grid) (s : int) (w : size) (r : int) (i : int) (m : int) =
  if -w <= m then disc_rows q g s w r i (m - 1) + disc_row q g s w r i m w else 0
[@@decreases let m : int = m in if -w <= m then Bigint.add (Bigint.add (Bigint.of_int m) (Bigint.of_int w)) 1Z else 0Z]

type step = {n : int | -101 <= n && n <= 100}
type spot = {i : int | -1 <= i && i <= 40_000}

let rec (disc_row_range @ total) (q : count) (g : grid) (s : size) (w : size) (r : spot) (i : spot) (dy : step) (n : step) :
    {u : unit | -1_000_000 * (n + 102) <= disc_row q g s w r i dy n && disc_row q g s w r i dy n <= 1_000_000 * (n + 102)} =
  disc_row_def q g s w r i dy n;
  if n < -w then () else begin disc_row_range q g s w r i dy (n - 1); term_range q g (r + dy) (i + n) end
[@@decreases let n : int = n in n + 101]

let rec (disc_rows_range @ total) (q : count) (g : grid) (s : size) (w : size) (r : spot) (i : spot) (m : step) :
    {u : unit | -210_000_000 * (m + 102) <= disc_rows q g s w r i m && disc_rows q g s w r i m <= 210_000_000 * (m + 102)} =
  disc_rows_def q g s w r i m;
  if m < -w then () else begin disc_rows_range q g s w r i (m - 1); disc_row_range q g s w r i m w end
[@@decreases let m : int = m in m + 101]

module Squares = struct
  open Bigint
  let (grow @ total) (a : Bigint.t) (b : {b : Bigint.t | 0Z <= a && a <= b}) : {u : unit | a * a <= b * b} = ()
  let (both @ total) (a : Bigint.t) (b : {b : Bigint.t | -b <= a && a <= b}) : {u : unit | a * a <= b * b} =
    if a < 0Z then grow (- a) b else grow a b
  let (out @ total) (a : Bigint.t) (b : {b : Bigint.t | 0Z <= b && (a <= - b || b <= a)}) : {u : unit | b * b <= a * a} =
    if a < 0Z then grow b (- a) else grow b a
end

(* A smaller circle lies in a larger one. *)
let (nested @ total) (s : size) (b : {b : size | s <= b}) (dy : int) (dx : int) :
    {u : unit | not (Exact.within s dy dx) || Exact.within b dy dx} =
  Exact.within_def s dy dx; Exact.within_def b dy dx; Squares.grow (Bigint.of_int s) (Bigint.of_int b)

module Outside = struct
  open Bigint
  let (farther @ total) (s : {s : Bigint.t | 0Z <= s}) (o : {o : Bigint.t | s + 1Z <= o}) (y : Bigint.t) :
      {u : unit | not (o * o + y * y <= s * s)} =
    let _ : {u : unit | 0Z <= y * y} = () in
    let _ : {u : unit | (s + 1Z) * (s + 1Z) <= o * o} = Squares.grow (s + 1Z) o in
    ()
end

type good_ring = {k : ring | k.inner <= k.outer}

(* The ring is the large disc without the small one. *)
let rec (row_splits @ total) (q : count) (g : grid) (k : good_ring) (r : spot) (i : spot) (dy : step) (n : step) :
    {u : unit | ring_row q g k r i dy n = disc_row q g k.outer k.outer r i dy n - disc_row q g k.inner k.outer r i dy n} =
  ring_row_def q g k r i dy n;
  disc_row_def q g k.outer k.outer r i dy n; disc_row_def q g k.inner k.outer r i dy n;
  if n < -k.outer then () else begin
    row_splits q g k r i dy (n - 1);
    disc_row_range q g k.outer k.outer r i dy (n - 1); disc_row_range q g k.inner k.outer r i dy (n - 1);
    term_range q g (r + dy) (i + n); on_ring_def k dy n; nested k.inner k.outer dy n
  end
[@@decreases let n : int = n in n + 101]

let rec (splits @ total) (q : count) (g : grid) (k : good_ring) (r : spot) (i : spot) (m : step) :
    {u : unit | ring_rows q g k r i m = disc_rows q g k.outer k.outer r i m - disc_rows q g k.inner k.outer r i m} =
  ring_rows_def q g k r i m;
  disc_rows_def q g k.outer k.outer r i m; disc_rows_def q g k.inner k.outer r i m;
  if m < -k.outer then () else begin
    splits q g k r i (m - 1); row_splits q g k r i m k.outer;
    disc_rows_range q g k.outer k.outer r i (m - 1); disc_rows_range q g k.inner k.outer r i (m - 1);
    disc_row_range q g k.outer k.outer r i m k.outer; disc_row_range q g k.inner k.outer r i m k.outer
  end
[@@decreases let m : int = m in m + 101]

(* {1 Half the width of a disc} *)

(* In the row [dy], the disc has the columns from [-o] to [o], and none when [o] is -1. *)
let[@def] is_half (s : int) (dy : int) (o : int) =
  if o = -1 then not (Exact.within s dy 0) else 0 <= o && Exact.within s dy o && not (Exact.within s dy (o + 1))

let (half_width @ total) (s : size) (dy : step) (o : {o : int | -1 <= o && o <= 101 && is_half s dy o}) (dx : step) :
    {u : unit | Exact.within s dy dx = (-o <= dx && dx <= o)} =
  is_half_def s dy o; Exact.within_def s dy dx; Exact.within_def s dy 0; Exact.within_def s dy o; Exact.within_def s dy (o + 1);
  if o = -1 then Squares.out (Bigint.of_int dx) 0Z
  else if -o <= dx && dx <= o then Squares.both (Bigint.of_int dx) (Bigint.of_int o)
  else Squares.out (Bigint.of_int dx) (Bigint.of_int (o + 1))

(* A row of the disc is a difference of two running sums. *)
let rec (row_runs @ total) (q : count) (g : grid) (s : size) (w : {w : size | s <= w}) (r : spot) (i : spot) (dy : step)
    (o : {o : int | -1 <= o && o <= w && is_half s dy o}) (n : step) :
    {u : unit | disc_row q g s w r i dy n
      = (if o < 0 || n < -o then 0
         else if n <= o then before q g (r + dy) (i + n + 1) - before q g (r + dy) (i - o)
         else before q g (r + dy) (i + o + 1) - before q g (r + dy) (i - o))} =
  disc_row_def q g s w r i dy n;
  if n < -w then () else begin
    row_runs q g s w r i dy o (n - 1);
    half_width s dy o n; next q g (r + dy) (i + n);
    before_range q g (r + dy) (i + n); before_range q g (r + dy) (i - o); before_range q g (r + dy) (i + o + 1);
    term_range q g (r + dy) (i + n)
  end
[@@decreases let n : int = n in n + 101]

(* {1 Tables} *)

(* The running sums of row [r]: at place [i] the sum over the columns before [i]. *)
module Sums_ = struct
  type key = { q : count; g : grid; r : int }
  type elem = int
  let[@def] test (k : key) (i : int) (v : int) = v = before k.q k.g k.r i
end
module Sums = Filled.Filled (Sums_)

module Table_ = struct
  type key = { q : count; g : grid }
  type elem = int iarray
  let[@def] test (k : key) (r : int) (a : int iarray) =
    Iarray.length a = width k.g r + 1 && Sums.all { q = k.q; g = k.g; r } 0 a (width k.g r + 1)
end
module Table = Filled.Filled (Table_)

type table = int iarray iarray

let[@def] is_table (q : count) (g : grid) (t : table) =
  Iarray.length t = Iarray.length g && Table.all { q; g } 0 t (Iarray.length g)

let[@inline] (width_of @ total) (g : grid) (r : int) : {n : int | n = width g r && 0 <= n && n <= 40_000} =
  ghost_ (width_def g r; width_range g r);
  if 0 <= r && r < Iarray.length g then begin
    let l : line = Iarray.Refined.get g r in
    Iarray.length l
  end else 0

(* The running sum before column [k] of any row, from a table. *)
let[@inline] (look @ total) (q : count) (g : grid) (t : {t : table | is_table q g t}) (r : int) (k : column) :
    {v : int | v = before q g r k} =
  ghost_ (is_table_def q g t; width_range g r; before_def q g r k; width_def g r);
  if k <= 0 then 0
  else if 0 <= r && r < Iarray.length t then begin
    let w = width_of g r in
    let k' = if k < w then k else w in
    let a = Iarray.Refined.get t r in
    ghost_ ((if k < w then () else stays q g r k);
            Table.at { q; g } 0 t (Iarray.length t) r; Table.good_def { q; g } 0 t r; Table_.test_def { q; g } r a;
            Sums.at { q; g; r } 0 a (w + 1) k'; Sums.good_def { q; g; r } 0 a k');
    let v = Iarray.Refined.get a k' in
    ghost_ (Sums_.test_def { q; g; r } k' v);
    v
  end else begin ghost_ (stays_empty q g r k); 0 end

let[@inline] (value @ total) (g : grid) (r : int) (i : int) :
    {v : int | v = at g r i && (v = none () || (-20_000_000_000 <= v && v <= 20_000_000_000))} =
  ghost_ (at_def g r i);
  if 0 <= r && r < Iarray.length g then begin
    let l : line = Iarray.Refined.get g r in
    ghost_ (cell_of_def l i);
    if 0 <= i && i < Iarray.length l then Iarray.Refined.get l i else -1_000_000_000_000
  end else -1_000_000_000_000

let[@inline] (term_of @ total) (q : count) (g : grid) (r : int) (i : int) : {v : int | v = term q g r i} =
  ghost_ (term_def q g r i);
  let h = value g r i in
  if is_height h then (match q with Cells -> 1 | Heights -> h) else 0

type run = { sums : int iarray; next : int }

(* The running sums before the columns [first] to [first + n - 1], and the one after them. *)
let rec run_of (q : count) (g : grid) (r : int) (first : Filled.count) (now : {v : int | v = before q g r first})
    (n : {n : Filled.count | 1 <= n && first + n <= 100_000}) :
    {o : run | Iarray.length o.sums = n && Sums.all { q; g; r } first o.sums n && o.next = before q g r (first + n)} =
  if n = 1 then begin
    ghost_ (Sums_.test_def { q; g; r } first now; next q g r first; before_range q g r first; term_range q g r first);
    { sums = Sums.single { q; g; r } first now; next = now + term_of q g r first }
  end else begin
    let m = Int.Refined.div n 2 in
    let a = run_of q g r first now m in
    let b = run_of q g r (first + m) a.next (n - m) in
    { sums = Sums.join { q; g; r } first a.sums m b.sums (n - m); next = b.next }
  end

let table (q : count) (g : grid) : {t : table | is_table q g t} =
  let k : Table_.key = { q; g } in
  let n : {n : int | n = Iarray.length g && 0 <= n && n <= 40_000} = Iarray.length g in
  let make (r : {r : int | 0 <= r && r < n}) : {a : int iarray | Table_.test k r a} =
    ghost_ (before_def q g r 0);
    let o = run_of q g r 0 0 (width_of g r + 1) in
    let a = o.sums in
    ghost_ (Table_.test_def { q; g } r a);
    a in
  let t = Table.fill k n make 0 n in
  ghost_ (is_table_def q g t);
  t

(* {1 Discs} *)

(* Half the widths of the disc [s], for the rows from [-w] to [w]. *)
module Halves_ = struct
  type key = { s : int; w : int }
  type elem = int
  let[@def] test (k : key) (i : int) (o : int) = is_half k.s (i - k.w) o && -1 <= o && o <= k.w
end
module Halves = Filled.Filled (Halves_)

type halves = int iarray

let[@def] halved (s : int) (w : size) (a : halves) = Iarray.length a = 2 * w + 1 && Halves.all { s; w } 0 a (2 * w + 1)

let[@inline] (half_at @ total) (s : size) (w : size) (a : {a : halves | halved s w a}) (m : {m : int | -w <= m && m <= w}) :
    {o : int | is_half s m o && -1 <= o && o <= w} =
  ghost_ (halved_def s w a; Halves.at { s; w } 0 a (2 * w + 1) (m + w); Halves.good_def { s; w } 0 a (m + w));
  let o = Iarray.Refined.get a (m + w) in
  ghost_ (Halves_.test_def { s; w } (m + w) o);
  o

let rec (disc @ total) (q : count) (g : grid) (t : {t : table | is_table q g t}) (s : size) (w : {w : size | s <= w})
    (a : {a : halves | halved s w a}) (r : spot) (i : spot) (m : {m : int | -w <= m && m <= w + 1})
    (sum : {v : int | v = disc_rows q g s w r i (m - 1)}) : {v : int | v = disc_rows q g s w r i w} =
  if m = w + 1 then sum
  else begin
    let o = half_at s w a m in
    ghost_ (row_runs q g s w r i m o w; disc_rows_def q g s w r i m;
            disc_rows_range q g s w r i (m - 1); disc_row_range q g s w r i m w);
    if o < 0 then disc q g t s w a r i (m + 1) sum
    else disc q g t s w a r i (m + 1) (sum + (look q g t (r + m) (i + o + 1) - look q g t (r + m) (i - o)))
  end
[@@decreases let m : int = m in w + 1 - m]

(* Half the widths, by trying one after the other. *)
let rec (find_half @ total) (s : size) (dy : step) (o : {o : int | 0 <= o && o <= 100 && Exact.within s dy o}) :
    {o : int | is_half s dy o && 0 <= o && o <= 100} =
  ghost_ (is_half_def s dy o);
  if o = 100 then begin
    ghost_ (Exact.within_def s dy 101; Squares.grow (Bigint.of_int s) 100Z);
    100
  end else begin
    let more = Exact.within s dy (o + 1) in
    if more then find_half s dy (o + 1) else o
  end
[@@decreases let o : int = o in 100 - o]

let (half_of @ total) (s : size) (dy : step) : {o : int | is_half s dy o && -1 <= o && o <= 100} =
  ghost_ (is_half_def s dy (-1));
  let some = Exact.within s dy 0 in
  if some then find_half s dy 0 else -1

(* It is no more than the radius. *)
let (half_small @ total) (s : size) (dy : step) (o : {o : int | -1 <= o && o <= 100 && is_half s dy o}) : {u : unit | o <= s} =
  is_half_def s dy o; Exact.within_def s dy o;
  if s < o then Outside.farther (Bigint.of_int s) (Bigint.of_int o) (Bigint.of_int dy) else ()

let halves (s : size) (w : {w : size | s <= w}) : {a : halves | halved s w a} =
  let k : Halves_.key = { s; w } in
  let n : {n : int | n = 2 * w + 1 && 1 <= n && n <= 201} = 2 * w + 1 in
  let make (i : {i : int | 0 <= i && i < n}) : {o : int | Halves_.test k i o} =
    let m = i - w in
    let o = half_of s m in
    ghost_ (half_small s m o; Halves_.test_def { s; w } i o);
    o in
  let a = Halves.fill k n make 0 n in
  ghost_ (halved_def s w a);
  a

(* {1 The sums over a ring} *)

let (sum_of @ total) (q : count) (g : grid) (k : good_ring) (t : {t : table | is_table q g t})
    (small : {a : halves | halved k.inner k.outer a}) (large : {a : halves | halved k.outer k.outer a})
    (r : spot) (i : spot) : {v : int | v = ring_sum q g k r i && -90_000_000_000 <= v && v <= 90_000_000_000} =
  ghost_ (ring_sum_def q g k r i; splits q g k r i k.outer;
          disc_rows_def q g k.outer k.outer r i (-k.outer - 1); disc_rows_def q g k.inner k.outer r i (-k.outer - 1);
          disc_rows_range q g k.outer k.outer r i k.outer; disc_rows_range q g k.inner k.outer r i k.outer);
  disc q g t k.outer k.outer large r i (-k.outer) 0 - disc q g t k.inner k.outer small r i (-k.outer) 0

(* {1 The mean is a height}  The heights on a ring add up to no more than their number allows. *)

let rec (row_mean @ total) (g : grid) (k : ring) (r : spot) (i : spot) (dy : step) (n : step) :
    {u : unit | -100_000 * ring_row Cells g k r i dy n <= ring_row Heights g k r i dy n
      && ring_row Heights g k r i dy n <= 1_000_000 * ring_row Cells g k r i dy n
      && 0 <= ring_row Cells g k r i dy n && ring_row Cells g k r i dy n <= n + 102} =
  ring_row_def Cells g k r i dy n; ring_row_def Heights g k r i dy n;
  if n < -k.outer then () else begin
    row_mean g k r i dy (n - 1); term_def Cells g (r + dy) (i + n); term_def Heights g (r + dy) (i + n)
  end
[@@decreases let n : int = n in n + 101]

let rec (rows_mean @ total) (g : grid) (k : ring) (r : spot) (i : spot) (m : step) :
    {u : unit | -100_000 * ring_rows Cells g k r i m <= ring_rows Heights g k r i m
      && ring_rows Heights g k r i m <= 1_000_000 * ring_rows Cells g k r i m
      && 0 <= ring_rows Cells g k r i m && ring_rows Cells g k r i m <= 202 * (m + 102)} =
  ring_rows_def Cells g k r i m; ring_rows_def Heights g k r i m;
  if m < -k.outer then () else begin rows_mean g k r i (m - 1); row_mean g k r i m k.outer end
[@@decreases let m : int = m in m + 101]
