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

open Values

(* From column [k] on, [a] holds the running sums of row [r]. *)
let[@def] rec summed (q : count) (g : grid) (r : int) (a : int iarray) (k : int) =
  item a k = before q g r k && (if 0 <= k && k < width g r then summed q g r a (k + 1) else true)
[@@decreases let k : int = k in if 0 <= k && k < width g r then width g r - k else 0]

type table = int iarray iarray

let[@def] rec tabled (q : count) (g : grid) (t : table) (m : int) =
  if 0 < m then
    (if m - 1 < Iarray.length t then
       let j : {i : int | 0 <= i && i < Iarray.length t} = m - 1 in
       let a : int iarray = Iarray.Refined.get t j in
       summed q g (m - 1) a 0
     else false) && tabled q g t (m - 1)
  else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@def] is_table (q : count) (g : grid) (t : table) = Iarray.length t = Iarray.length g && tabled q g t (Iarray.length g)

let rec (sum_there @ total) (q : count) (g : grid) (r : int) (a : int iarray) (k : {k : int | 0 <= k && summed q g r a k})
    (j : {j : int | k <= j && j <= width g r}) : {u : unit | item a j = before q g r j} =
  summed_def q g r a k; width_range g r;
  if j = k then () else sum_there q g r a (k + 1) j
[@@decreases let k : int = k in let j : int = j in j - k]

let[@def] entry (t : table) (r : int) (k : int) =
  if 0 <= r && r < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = r in
    let a : int iarray = Iarray.Refined.get t j in
    item a k
  else 0

let rec (entry_there @ total) (q : count) (g : grid) (t : table)
    (m : {m : int | 0 <= m && m <= Iarray.length t && tabled q g t m})
    (r : {r : int | 0 <= r && r < m}) (j : {j : int | 0 <= j && j <= width g r}) :
    {u : unit | entry t r j = before q g r j} =
  tabled_def q g t m;
  if r = m - 1 then begin entry_def t r j; sum_there q g r (Iarray.Refined.get t r) 0 j end
  else entry_there q g t (m - 1) r j
[@@decreases let m : int = m in m]

let[@inline] (width_of @ total) (g : grid) (r : int) : {n : int | n = width g r && 0 <= n && n <= 40_000} =
  ghost_ (width_def g r; width_range g r);
  if 0 <= r && r < Iarray.length g then begin
    let l : line = Iarray.Refined.get g r in
    Iarray.length l
  end else 0

(* The running sum before column [k] of any row, from a table. *)
let[@inline] (look @ total) (q : count) (g : grid) (t : {t : table | is_table q g t}) (r : int) (k : column) :
    {v : int | v = before q g r k} =
  ghost_ (is_table_def q g t; width_range g r; before_def q g r k; before_def q g r 0);
  if k <= 0 then 0
  else begin
    let w = width_of g r in
    let k' = if k < w then k else w in
    ghost_ (if k < w then () else stays q g r k; entry_def t r k'; width_def g r);
    if 0 <= r && r < Iarray.length t then begin
      ghost_ (entry_there q g t (Iarray.length t) r k');
      let a = Iarray.Refined.get t r in
      get a k'
    end else 0
  end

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

let rec (check_summed @ total) (q : count) (g : grid) (r : int) (a : int iarray)
    (k : {k : int | 0 <= k && k <= width g r}) (now : {v : int | v = before q g r k}) :
    {b : bool | b = summed q g r a k} =
  ghost_ (summed_def q g r a k; width_range g r; next q g r k);
  if get a k <> now then false
  else if k < width_of g r then check_summed q g r a (k + 1) (now + term_of q g r k)
  else true
[@@decreases let k : int = k in width g r - k]

let rec (check_tabled @ total) (q : count) (g : grid) (t : table) (m : {m : int | 0 <= m}) : {b : bool | b = tabled q g t m} =
  ghost_ (tabled_def q g t m);
  if m = 0 then true
  else if m - 1 < Iarray.length t then begin
    let a = Iarray.Refined.get t (m - 1) in
    ghost_ (before_def q g (m - 1) 0; width_range g (m - 1));
    check_summed q g (m - 1) a 0 0 && check_tabled q g t (m - 1)
  end else false
[@@decreases let m : int = m in m]

let (check_table @ total) (q : count) (g : grid) (t : table) : {b : bool | b = is_table q g t} =
  ghost_ (is_table_def q g t);
  Iarray.length t = Iarray.length g && check_tabled q g t (Iarray.length g)

(* {1 Discs} *)

(* Place [dy + 100] of [a] holds half the width of the disc in row [dy], from [-w] up to [m]. *)
let[@def] rec halved (s : int) (w : size) (a : int iarray) (m : int) =
  if -w <= m then
    is_half s m (item a (m + 100)) && -1 <= item a (m + 100) && item a (m + 100) <= w && halved s w a (m - 1)
  else true
[@@decreases let m : int = m in if -w <= m then Bigint.add (Bigint.add (Bigint.of_int m) (Bigint.of_int w)) 1Z else 0Z]

let rec (half_there @ total) (s : size) (w : size) (a : int iarray) (m : {m : step | halved s w a m})
    (j : {j : int | -w <= j && j <= m}) :
    {u : unit | is_half s j (item a (j + 100)) && -1 <= item a (j + 100) && item a (j + 100) <= w} =
  halved_def s w a m;
  if j = m then () else half_there s w a (m - 1) j
[@@decreases let m : int = m in m + 101]

type halves = int iarray

let rec (disc @ total) (q : count) (g : grid) (t : {t : table | is_table q g t}) (s : size) (w : {w : size | s <= w})
    (a : {a : halves | halved s w a w}) (r : spot) (i : spot) (m : {m : int | -w <= m && m <= w + 1})
    (sum : {v : int | v = disc_rows q g s w r i (m - 1)}) : {v : int | v = disc_rows q g s w r i w} =
  if m = w + 1 then sum
  else begin
    let o = get a (m + 100) in
    ghost_ (half_there s w a w m; row_runs q g s w r i m o w; disc_rows_def q g s w r i m;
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

(* A row has one half width. *)
let (one_half @ total) (s : size) (dy : step) (o : {o : int | -1 <= o && o <= 100 && is_half s dy o})
    (p : {p : int | -1 <= p && p <= 100 && is_half s dy p}) : {u : unit | o = p} =
  let (not_more @ total) (o : {o : int | -1 <= o && o <= 100 && is_half s dy o})
      (p : {p : int | -1 <= p && p <= 100 && is_half s dy p}) : {u : unit | p <= o} =
    is_half_def s dy p;
    if o < p then half_width s dy o p else () in
  not_more o p; not_more p o

let rec (check_halved @ total) (s : size) (w : size) (a : int iarray) (m : step) : {b : bool | b = halved s w a m} =
  ghost_ (halved_def s w a m);
  if m < -w then true
  else begin
    let o = get a (m + 100) in
    let h = half_of s m in
    ghost_ (if -1 <= o && o <= 100 && is_half s m o then one_half s m o h else ());
    o = h && o <= w && check_halved s w a (m - 1)
  end
[@@decreases let m : int = m in m + 101]

(* {1 The sums over a ring} *)

let (sum_of @ total) (q : count) (g : grid) (k : good_ring) (t : {t : table | is_table q g t})
    (small : {a : halves | halved k.inner k.outer a k.outer}) (large : {a : halves | halved k.outer k.outer a k.outer})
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
