(* A map of codes moved to a coarser grid: the most frequent code of the source pixels whose
   centres the target pixel holds. *)
open Zone
open Grid_spec
open Grid_laws
open Regrid

(* {1 Specification} *)

(* The pixels of row [r] from column [c] to before [d] that have the code [g]. *)
let[@def] rec row_votes (z : rows) (g : int) (r : int) (c : int) (d : int) =
  if 0 <= c && c < d then row_votes z g r c (d - 1) + (if at z r (d - 1) = g then 1 else 0) else 0
[@@decreases let c : int = c in let d : int = d in if 0 <= c && c < d then d - c else 0]

(* The same for the rows from [a] to before [b]. *)
let[@def] rec votes (z : rows) (g : int) (a : int) (b : int) (c : int) (d : int) =
  if 0 <= a && a < b then votes z g a (b - 1) c d + row_votes z g (b - 1) c d else 0
[@@decreases let a : int = a in let b : int = b in if 0 <= a && a < b then b - a else 0]

(* The votes for the code at place [k] of the list. *)
let[@def] votes_for (z : rows @ total) (order : int iarray @ total) (a : int) (b : int) (c : int) (d : int) (k : int) =
  votes z (Values.item order k) a b c d

(* The place in the list of the code with the most votes. Of equally many the first in the list. -1
   when no code of the list is there. *)
let[@def] winner (z : rows @ total) (order : int iarray @ total) (a : int) (b : int) (c : int) (d : int) =
  Best.best (Mode.rule ()) (votes_for z order a b c d) Mode.no_key (Iarray.length order)

let[@def] common (z : rows) (order : int iarray) (a : int) (b : int) (c : int) (d : int) =
  let w : int = winner z order a b c d in
  if w < 0 then 14 else Values.item order w

(* A list of the codes that count: 1 to 14. A list with 14 lets missing data win. *)
let[@def] rec codes_only (order : int iarray) (n : int) =
  if 0 < n then 1 <= Values.item order (n - 1) && Values.item order (n - 1) <= 14 && codes_only order (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The code of pixel [i] of row [r]. The target pixel holds the source rows from [item row_cuts r] to
   before [item row_cuts (r + 1)], and the columns likewise. *)
let[@def] due (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (r : int) (i : int) =
  carried (at m.outline r i) (common m.from order (Values.item row_cuts r) (Values.item row_cuts (r + 1))
    (Values.item col_cuts i) (Values.item col_cuts (i + 1)))

let[@def] rec row_right (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows)
    (r : int) (n : int) =
  if 0 < n then at z r (n - 1) = due m order row_cuts col_cuts r (n - 1) && row_right m order row_cuts col_cuts z r (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_right (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows)
    (w : int) (n : int) =
  if 0 < n then row_right m order row_cuts col_cuts z (n - 1) w && rows_right m order row_cuts col_cuts z w (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] allowed (m : input) (order : int iarray) = accepted m && codes_only order (Iarray.length order)

type outcome = { status : int; row_cuts : int iarray; col_cuts : int iarray; map : rows }

let[@def] gathered (e : edge) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (map : rows) =
  divided e m.source.rows m.target.rows row_cuts && divided e m.source.cols m.target.cols col_cuts
  && fits map m.target && rows_right m order row_cuts col_cuts map m.target.cols.size m.target.rows.size

(* The statuses are those of [Regrid]. *)
let[@def] most_right (e : edge) (m : input) (order : int iarray) (o : outcome) =
  if o.status = 0 then allowed m order && gathered e m order o.row_cuts o.col_cuts o.map
  else
    ((o.status = 1 && not (allowed m order)) || (o.status = 2 && allowed m order))
    && Iarray.length o.map = 0 && Iarray.length o.row_cuts = 0 && Iarray.length o.col_cuts = 0

(* {1 Laws of the votes} *)

type few = {n : int | 0 <= n && n <= 40_000}

let rec (row_votes_range @ total) (z : rows) (g : int) (r : int) (c : few) (d : few) :
    {u : unit | 0 <= row_votes z g r c d && row_votes z g r c d <= 40_000 && (c > d || row_votes z g r c d <= d - c)} =
  row_votes_def z g r c d;
  if c < d then row_votes_range z g r c (d - 1) else ()
[@@decreases let c : int = c in let d : int = d in if c < d then d - c else 0]

let rec (votes_range @ total) (z : rows) (g : int) (a : few) (b : few) (c : few) (d : few) :
    {u : unit | 0 <= votes z g a b c d && votes z g a b c d <= 40_000 * b} =
  votes_def z g a b c d;
  if a < b then begin votes_range z g a (b - 1) c d; row_votes_range z g (b - 1) c d end else ()
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

type spot = { row : int; col : int }

let rec (in_row @ total) (z : rows) (g : int) (r : int) (c : {c : int | 0 <= c}) (d : {d : int | row_votes z g r c d <> 0}) :
    {i : int | c <= i && i < d && at z r i = g} =
  row_votes_def z g r c d;
  if c < d then (if at z r (d - 1) = g then d - 1 else in_row z g r c (d - 1)) else c
[@@decreases let c : int = c in let d : int = d in if c < d then d - c else 0]

(* A code with a vote is somewhere among these pixels. *)
let rec (somewhere @ total) (z : rows) (g : int) (a : {a : int | 0 <= a}) (b : int) (c : {c : int | 0 <= c})
    (d : {d : int | votes z g a b c d <> 0}) :
    {s : spot | a <= s.row && s.row < b && c <= s.col && s.col < d && at z s.row s.col = g} =
  votes_def z g a b c d;
  if a < b then begin
    if row_votes z g (b - 1) c d <> 0 then begin
      let i = in_row z g (b - 1) c d in { row = b - 1; col = i }
    end else somewhere z g a (b - 1) c d
  end else { row = a; col = c }
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

let rec (row_counts @ total) (z : rows) (r : int) (c : few) (d : few) (i : {i : int | c <= i && i < d}) :
    {u : unit | 0 < row_votes z (at z r i) r c d} =
  row_votes_def z (at z r i) r c d; row_votes_range z (at z r i) r c (d - 1);
  if i = d - 1 then () else row_counts z r c (d - 1) i
[@@decreases let c : int = c in let d : int = d in if c < d then d - c else 0]

(* And each of these pixels gives its code a vote. *)
let rec (counts @ total) (z : rows) (a : few) (b : few) (c : few) (d : few) (r : {r : int | a <= r && r < b})
    (i : {i : int | c <= i && i < d}) : {u : unit | 0 < votes z (at z r i) a b c d} =
  let g = at z r i in
  votes_def z g a b c d; votes_range z g a (b - 1) c d; row_votes_range z g (b - 1) c d;
  if r = b - 1 then row_counts z r c d i else counts z a (b - 1) c d r i
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

(* No code of the list has more votes than the winner, and none before it has as many. There is no
   winner only when none has a vote. *)
let (wins @ total) (z : rows) (order : int iarray) (a : few) (b : few) (c : few) (d : few)
    (k : {k : int | 0 <= k && k < Iarray.length order}) :
    {u : unit | let w : int = winner z order a b c d in
      -1 <= w && w < Iarray.length order
      && votes z (Values.item order k) a b c d <= (if w < 0 then 0 else votes z (Values.item order w) a b c d)
      && (w < 0 || 0 < votes z (Values.item order w) a b c d)
      && (w <= k || votes z (Values.item order k) a b c d < votes z (Values.item order w) a b c d)} =
  let score = votes_for z order a b c d in
  let n = Iarray.length order in
  let w : {w : int | w = winner z order a b c d} = winner z order a b c d in
  winner_def z order a b c d; Mode.rule_def (); Best.best_range (Mode.rule ()) score Mode.no_key n;
  votes_for_def z order a b c d k; votes_for_def z order a b c d w; votes_range z (Values.item order k) a b c d;
  Values.present_def (Mode.rule ()).range (score k); Values.present_def (Mode.rule ()).range (score w);
  if 0 < score k then begin
    Best.none_better (Mode.rule ()) score Mode.no_key n k; Best.better_def (Mode.rule ()) score Mode.no_key k w
  end else ()

let rec (codes_at @ total) (order : int iarray) (n : {n : int | 0 <= n && codes_only order n}) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | 1 <= Values.item order k && Values.item order k <= 14} =
  codes_only_def order n;
  if k = n - 1 then () else codes_at order (n - 1) k
[@@decreases let n : int = n in n]

(* {1 What it says about each place} *)

let rec (row_place @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows)
    (r : int) (n : {n : int | 0 <= n && row_right m order row_cuts col_cuts z r n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | at z r i = due m order row_cuts col_cuts r i} =
  row_right_def m order row_cuts col_cuts z r n;
  if i = n - 1 then () else row_place m order row_cuts col_cuts z r (n - 1) i
[@@decreases let n : int = n in n]

let rec (rows_place @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows)
    (w : int) (n : {n : int | 0 <= n && rows_right m order row_cuts col_cuts z w n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | row_right m order row_cuts col_cuts z r w} =
  rows_right_def m order row_cuts col_cuts z w n;
  if r = n - 1 then () else rows_place m order row_cuts col_cuts z w (n - 1) r
[@@decreases let n : int = n in n]

type answer = {o : outcome | o.status = 0}

(* Each pixel of the target has the winner of its own votes, and its cuts are those of the grids:
   by [between_cuts] they enclose exactly the source pixels whose centres it holds. *)
let (every_place @ total) (e : edge) (m : input) (order : int iarray) (o : {o : answer | most_right e m order o})
    (r : {r : int | 0 <= r && r < m.target.rows.size}) (i : {i : int | 0 <= i && i < m.target.cols.size}) :
    {u : unit | at o.map r i = due m order o.row_cuts o.col_cuts r i
      && cut e m.source.rows m.target.rows r (Values.item o.row_cuts r)
      && cut e m.source.rows m.target.rows (r + 1) (Values.item o.row_cuts (r + 1))
      && cut e m.source.cols m.target.cols i (Values.item o.col_cuts i)
      && cut e m.source.cols m.target.cols (i + 1) (Values.item o.col_cuts (i + 1))} =
  let h = m.target.rows.size in let w = m.target.cols.size in
  most_right_def e m order o; gathered_def e m order o.row_cuts o.col_cuts o.map;
  divided_def e m.source.rows m.target.rows o.row_cuts; divided_def e m.source.cols m.target.cols o.col_cuts;
  cut_at e m.source.rows m.target.rows o.row_cuts (h + 1) r; cut_at e m.source.rows m.target.rows o.row_cuts (h + 1) (r + 1);
  cut_at e m.source.cols m.target.cols o.col_cuts (w + 1) i; cut_at e m.source.cols m.target.cols o.col_cuts (w + 1) (i + 1);
  rows_place m order o.row_cuts o.col_cuts o.map w h r;
  row_place m order o.row_cuts o.col_cuts o.map r w i

(* Without status 0 there is no map and no cut. *)
let (nothing_given @ total) (e : edge) (m : input) (order : int iarray) (o : {o : outcome | most_right e m order o && o.status <> 0}) :
    {u : unit | Iarray.length o.map = 0 && Iarray.length o.row_cuts = 0 && Iarray.length o.col_cuts = 0} = most_right_def e m order o

(* {1 When there is an answer}  As in [Regrid]: right in each place is all that is asked for. *)

let rec (row_when @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows) (r : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | at z r i = due m order row_cuts col_cuts r i}) @ total) : {u : unit | row_right m order row_cuts col_cuts z r n} =
  row_right_def m order row_cuts col_cuts z r n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | at z r i = due m order row_cuts col_cuts r i} = each i in
    row_when m order row_cuts col_cuts z r k fewer; each k
  end
[@@decreases let n : int = n in n]

let rec (rows_when @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows) (w : int) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | row_right m order row_cuts col_cuts z i w}) @ total) : {u : unit | rows_right m order row_cuts col_cuts z w n} =
  rows_right_def m order row_cuts col_cuts z w n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | row_right m order row_cuts col_cuts z i w} = each i in
    rows_when m order row_cuts col_cuts z w k fewer; each k
  end
[@@decreases let n : int = n in n]

let (gathered_when @ total) (e : edge) (m : input) (order : {l : int iarray | allowed m l})
    (row_cuts : {l : int iarray | Iarray.length l = m.target.rows.size + 1}) (col_cuts : {l : int iarray | Iarray.length l = m.target.cols.size + 1})
    (z : {z : rows | fits z m.target && m.target.cols.size < 1_000_000_000_000})
    (row : ((r : {r : int | 0 <= r && r <= m.target.rows.size}) -> {u : unit | cut e m.source.rows m.target.rows r (Values.item row_cuts r)}) @ total)
    (col : ((i : {i : int | 0 <= i && i <= m.target.cols.size}) -> {u : unit | cut e m.source.cols m.target.cols i (Values.item col_cuts i)}) @ total)
    (each : ((r : {r : int | 0 <= r && r < m.target.rows.size}) -> (i : {i : int | 0 <= i && i < m.target.cols.size}) ->
      {u : unit | at z r i = due m order row_cuts col_cuts r i}) @ total) : {u : unit | gathered e m order row_cuts col_cuts z} =
  fits_def z m.target; good_def m.target.rows; good_def m.target.cols;
  let h : {h : int | h = m.target.rows.size && 0 <= h && h <= 40_000} = Iarray.length z in
  let w : {w : int | w = m.target.cols.size && 0 <= w && w < 1_000_000_000_000} = m.target.cols.size in
  let h1 : {n : int | n = h + 1 && 0 <= n} = h + 1 in let w1 : {n : int | n = w + 1 && 0 <= n} = w + 1 in
  let (rows @ total) (r : {r : int | 0 <= r && r < h1}) : {u : unit | cut e m.source.rows m.target.rows r (Values.item row_cuts r)} = row r in
  let (cols @ total) (i : {i : int | 0 <= i && i < w1}) : {u : unit | cut e m.source.cols m.target.cols i (Values.item col_cuts i)} = col i in
  let (line @ total) (r : {r : int | 0 <= r && r < h}) : {u : unit | row_right m order row_cuts col_cuts z r w} =
    let (place @ total) (i : {i : int | 0 <= i && i < w}) : {u : unit | at z r i = due m order row_cuts col_cuts r i} = each r i in
    row_when m order row_cuts col_cuts z r w place in
  gathered_def e m order row_cuts col_cuts z; divided_def e m.source.rows m.target.rows row_cuts; divided_def e m.source.cols m.target.cols col_cuts;
  cut_when e m.source.rows m.target.rows row_cuts h1 rows; cut_when e m.source.cols m.target.cols col_cuts w1 cols;
  rows_when m order row_cuts col_cuts z w h line

(* {1 Code} *)

let rec (tally @ total) (z : rows) (g : int) (r : int) (c : {c : int | 0 <= c}) (d : int)
    (t : {t : int | true}) : {v : int | v = t + row_votes z g r c d} =
  ghost_ (row_votes_def z g r c d);
  if c < d then tally z g r c (d - 1) (if value z r (d - 1) = g then t + 1 else t) else t
[@@decreases let c : int = c in let d : int = d in if c < d then d - c else 0]

let rec (tally_rows @ total) (z : rows) (g : int) (a : {a : int | 0 <= a}) (b : int) (c : {c : int | 0 <= c}) (d : int)
    (t : int) : {v : int | v = t + votes z g a b c d} =
  ghost_ (votes_def z g a b c d);
  if a < b then tally_rows z g a (b - 1) c d (tally z g (b - 1) c d t) else t
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

let (common_of @ total) (z : rows) (order : int iarray) (a : int) (b : int) (c : int) (d : int) :
    {g : int | g = common z order a b c d} =
  ghost_ (common_def z order a b c d; winner_def z order a b c d; Mode.rule_def ());
  let score = votes_for z order a b c d in
  let (f @ total) (k : int) : {v : int | v = score k} =
    ghost_ (votes_for_def z order a b c d k; votes_def z (Values.item order k) a b c d);
    if 0 <= a && 0 <= c then tally_rows z (Values.get order k) a b c d 0
    else votes z (Values.get order k) a b c d in
  let (g @ total) (k : int) : {v : int | v = Mode.no_key k} = ghost_ (Mode.no_key_def k); 0 in
  let w = Best.best_by (Mode.rule ()) score Mode.no_key f g (Iarray.length order) in
  if w < 0 then 14 else Values.get order w

let[@inline] (due_of @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray)
    (r : int) (i : int) : {g : code | g = due m order row_cuts col_cuts r i} =
  let found = ghost_ (common m.from order (Values.item row_cuts r) (Values.item row_cuts (r + 1))
    (Values.item col_cuts i) (Values.item col_cuts (i + 1))) in
  ghost_ (due_def m order row_cuts col_cuts r i; carried_def (at m.outline r i) found;
          meaning_def false found);
  if value m.outline r i = 15 then 15
  else Kernel.code true (common_of m.from order (Values.get row_cuts r) (Values.get row_cuts (r + 1))
    (Values.get col_cuts i) (Values.get col_cuts (i + 1)))

let rec (check_codes @ total) (order : int iarray) (n : {n : int | 0 <= n}) : {b : bool | b = codes_only order n} =
  ghost_ (codes_only_def order n);
  if n = 0 then true
  else 1 <= Values.get order (n - 1) && Values.get order (n - 1) <= 14 && check_codes order (n - 1)
[@@decreases let n : int = n in n]

let rec (check_row @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows)
    (r : int) (n : {n : int | 0 <= n}) : {b : bool | b = row_right m order row_cuts col_cuts z r n} =
  ghost_ (row_right_def m order row_cuts col_cuts z r n);
  if n = 0 then true
  else value z r (n - 1) = due_of m order row_cuts col_cuts r (n - 1) && check_row m order row_cuts col_cuts z r (n - 1)
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray) (z : rows)
    (w : {w : int | 0 <= w}) (n : {n : int | 0 <= n}) : {b : bool | b = rows_right m order row_cuts col_cuts z w n} =
  ghost_ (rows_right_def m order row_cuts col_cuts z w n);
  if n = 0 then true
  else check_row m order row_cuts col_cuts z (n - 1) w && check_rows m order row_cuts col_cuts z w (n - 1)
[@@decreases let n : int = n in n]

(* The outcome from cuts and a map that may hold anything. *)
let (gathered_from @ total) (e : edge) (m : input) (order : int iarray) (row_cuts : int iarray) (col_cuts : int iarray)
    (map : rows) :
    {o : outcome | most_right e m order o && (o.status = 1) = not (allowed m order)
      && (o.status = 0) = (allowed m order && gathered e m order row_cuts col_cuts map)} =
  ghost_ (allowed_def m order; accepted_def m; fits_def m.from m.source; fits_def m.outline m.target;
          gathered_def e m order row_cuts col_cuts map; good_def m.target.cols; good_def m.target.rows);
  let empty (status : {k : int | (k = 1 && not (allowed m order)) || (k = 2 && allowed m order)}) :
      {o : outcome | most_right e m order o && o.status = status} =
    let o = { status; row_cuts = no_places; col_cuts = no_places; map = nothing } in
    ghost_ (most_right_def e m order o); o in
  if check_fits m.from m.source && check_fits m.outline m.target && check_codes order (Iarray.length order) then
    if Place.check_divided e m.source.rows m.target.rows row_cuts && Place.check_divided e m.source.cols m.target.cols col_cuts
      && check_fits map m.target && check_rows m order row_cuts col_cuts map m.target.cols.size m.target.rows.size
    then begin
      let o = { status = 0; row_cuts; col_cuts; map } in
      ghost_ (most_right_def e m order o); o
    end else empty 2
  else empty 1

let cuts (e : edge) (s : axis) (t : axis) : int iarray =
  if Place.is_good s && Place.is_good t && s.size <= 1_000_000_000_000 then begin
    let f (j : int) : {k : int | cut e s t j k} = Place.cut_of e s t j in list (t.size + 1) (fun j -> f j)
  end else no_places

(* Not total: filling can run out of memory. *)
let most (e : edge) (m : input) (order : int iarray) :
    {o : outcome | most_right e m order o && (o.status = 1) = not (allowed m order)} =
  if check_fits m.from m.source && check_fits m.outline m.target then begin
    let row_cuts = cuts e m.source.rows m.target.rows in
    let col_cuts = cuts e m.source.cols m.target.cols in
    let map = Input.rows m.target.rows.size (fun r ->
      let f (i : int) : {g : code | g = due m order row_cuts col_cuts r i} = due_of m order row_cuts col_cuts r i in
      Input.row m.target.cols.size (fun i -> value m.outline r i <> 15) (fun i -> f i)) in
    gathered_from e m order row_cuts col_cuts map
  end else gathered_from e m order no_places no_places nothing

(* {1 Each source pixel has one vote}  With these laws there is one way to count. *)

let (one_vote @ total) (z : rows) (g : int) (r : {r : int | 0 <= r && r <= 40_000}) (i : {i : int | 0 <= i && i <= 40_000}) :
    {u : unit | votes z g r (r + 1) i (i + 1) = if at z r i = g then 1 else 0} =
  votes_def z g r (r + 1) i (i + 1); votes_def z g r r i (i + 1); row_votes_def z g r i (i + 1); row_votes_def z g r i i

let (no_pixels @ total) (z : rows) (g : int) (a : few) (b : few) (c : few) (d : {d : few | b <= a || d <= c}) :
    {u : unit | votes z g a b c d = 0} =
  if votes z g a b c d <> 0 then begin let _ = somewhere z g a b c d in () end else ()

let rec (columns_add @ total) (z : rows) (g : int) (r : int) (c : few) (d : {d : few | c <= d}) (f : {f : few | d <= f}) :
    {u : unit | row_votes z g r c f = row_votes z g r c d + row_votes z g r d f} =
  row_votes_def z g r c f; row_votes_def z g r d f;
  if d < f then columns_add z g r c d (f - 1) else ()
[@@decreases let d : int = d in let f : int = f in if d < f then f - d else 0]

(* The votes of two blocks side by side add up, and those of two blocks one below the other. *)
let rec (side_by_side @ total) (z : rows) (g : int) (a : few) (b : few) (c : few) (d : {d : few | c <= d}) (f : {f : few | d <= f}) :
    {u : unit | votes z g a b c f = votes z g a b c d + votes z g a b d f} =
  votes_def z g a b c f; votes_def z g a b c d; votes_def z g a b d f;
  if a < b then begin columns_add z g (b - 1) c d f; side_by_side z g a (b - 1) c d f end else ()
[@@decreases let a : int = a in let b : int = b in if a < b then b - a else 0]

let rec (one_below @ total) (z : rows) (g : int) (a : few) (b : {b : few | a <= b}) (h : {h : few | b <= h}) (c : few) (d : few) :
    {u : unit | votes z g a h c d = votes z g a b c d + votes z g b h c d} =
  votes_def z g a h c d; votes_def z g b h c d;
  if b < h then one_below z g a b (h - 1) c d else ()
[@@decreases let b : int = b in let h : int = h in if b < h then h - b else 0]

(* {1 What is accepted}  Any list of codes from 1 to 14, and [codes_at] says that no other is. *)
let rec (codes_when @ total) (order : int iarray) (n : {n : int | 0 <= n})
    (each : ((k : {k : int | 0 <= k && k < n}) -> {u : unit | 1 <= Values.item order k && Values.item order k <= 14}) @ total) :
    {u : unit | codes_only order n} =
  codes_only_def order n;
  if n = 0 then () else begin
    let j : {j : int | j = n - 1 && 0 <= j} = n - 1 in
    let (fewer @ total) (k : {k : int | 0 <= k && k < j}) : {u : unit | 1 <= Values.item order k && Values.item order k <= 14} = each k in
    codes_when order j fewer; each j
  end
[@@decreases let n : int = n in n]

let (list_enough @ total) (m : {m : input | accepted m}) (order : int iarray)
    (each : ((k : {k : int | 0 <= k && k < Iarray.length order}) -> {u : unit | 1 <= Values.item order k && Values.item order k <= 14}) @ total) :
    {u : unit | allowed m order} =
  allowed_def m order;
  let n : {n : int | n = Iarray.length order && 0 <= n} = Iarray.length order in
  let (all @ total) (k : {k : int | 0 <= k && k < n}) : {u : unit | 1 <= Values.item order k && Values.item order k <= 14} = each k in
  codes_when order n all

let (list_needed @ total) (m : input) (order : {l : int iarray | allowed m l}) (k : {k : int | 0 <= k && k < Iarray.length order}) :
    {u : unit | accepted m && 1 <= Values.item order k && Values.item order k <= 14} =
  allowed_def m order; codes_at order (Iarray.length order) k

(* {1 The code in the map}  Its place in the list, for a pixel inside. No code of the list has more votes in
   the block of the pixel, and none before that place has as many. It is -1 when the map has no
   data because no code of the list has a vote. For a list with 14 the place can be that of 14. *)
let (elected @ total) (e : edge) (m : input) (order : int iarray) (o : {o : answer | most_right e m order o})
    (r : {r : int | 0 <= r && r < m.target.rows.size})
    (i : {i : int | 0 <= i && i < m.target.cols.size && at m.outline r i <> 15}) (k : int) :
    {w : int | let a : int = Values.item o.row_cuts r in let b : int = Values.item o.row_cuts (r + 1) in
      let c : int = Values.item o.col_cuts i in let d : int = Values.item o.col_cuts (i + 1) in
      let g : int = at o.map r i in
      let v : int = votes m.from (Values.item order k) a b c d in
      let real : bool = 0 <= k && k < Iarray.length order in
      if w < 0 then g = 14 && (not real || v = 0)
      else w < Iarray.length order && g = Values.item order w && 0 < votes m.from g a b c d
        && (not real || (v <= votes m.from g a b c d && (w <= k || v < votes m.from g a b c d)))} =
  every_place e m order o r i; most_right_def e m order o; allowed_def m order; accepted_def m; fits_def m.from m.source;
  let a : {x : int | x = Values.item o.row_cuts r} = Values.item o.row_cuts r in
  let b : {x : int | x = Values.item o.row_cuts (r + 1)} = Values.item o.row_cuts (r + 1) in
  let c : {x : int | x = Values.item o.col_cuts i} = Values.item o.col_cuts i in
  let d : {x : int | x = Values.item o.col_cuts (i + 1)} = Values.item o.col_cuts (i + 1) in
  cut_def e m.source.rows m.target.rows r a; cut_def e m.source.rows m.target.rows (r + 1) b;
  cut_def e m.source.cols m.target.cols i c; cut_def e m.source.cols m.target.cols (i + 1) d;
  let _ : {n : int | n = Iarray.length m.from && n <= 40_000} = Iarray.length m.from in
  let w : {w : int | w = winner m.from order a b c d} = winner m.from order a b c d in
  let g : {g : int | g = common m.from order a b c d} = common m.from order a b c d in
  let n = Iarray.length order in
  due_def m order o.row_cuts o.col_cuts r i; common_def m.from order a b c d;
  carried_def (at m.outline r i) g; meaning_def true g;
  winner_def m.from order a b c d; Mode.rule_def ();
  Best.best_range (Mode.rule ()) (votes_for m.from order a b c d) Mode.no_key n;
  votes_for_def m.from order a b c d w; Values.present_def (Mode.rule ()).range (votes_for m.from order a b c d w);
  (if 0 <= w then codes_at order n w else ());
  (if 0 <= k && k < n then begin
    if 0 < m.source.rows.size then begin
      even_at m.from m.source.cols.size m.source.rows.size 0; width_def m.from 0;
      let _ : {n : int | n = width m.from 0 && n <= 40_000} = Iarray.length (Iarray.Refined.get m.from 0) in
      wins m.from order a b c d k; votes_range m.from (Values.item order k) a b c d
    end else begin votes_def m.from (Values.item order k) a b c d; votes_def m.from (Values.item order w) a b c d end
  end else ());
  w

(* {1 In terms of the grids} *)

(* A class in the map is the class of a source pixel whose centre the target pixel holds: here is one. *)
let (seen @ total) (e : edge) (m : input) (order : int iarray) (o : {o : answer | most_right e m order o})
    (r : {r : int | 0 <= r && r < m.target.rows.size})
    (i : {i : int | 0 <= i && i < m.target.cols.size && at o.map r i < 14}) :
    {s : spot | 0 <= s.row && s.row < m.source.rows.size && 0 <= s.col && s.col < m.source.cols.size
      && inside e m.target.rows r (Twice.centre m.source.rows s.row)
      && inside e m.target.cols i (Twice.centre m.source.cols s.col)
      && at m.from s.row s.col = at o.map r i} =
  every_place e m order o r i; most_right_def e m order o; allowed_def m order; accepted_def m;
  gathered_def e m order o.row_cuts o.col_cuts o.map;
  fits_def m.from m.source; fits_def m.outline m.target; fits_def o.map m.target;
  let a : {k : int | k = Values.item o.row_cuts r} = Values.item o.row_cuts r in
  let b : {k : int | k = Values.item o.row_cuts (r + 1)} = Values.item o.row_cuts (r + 1) in
  let c : {k : int | k = Values.item o.col_cuts i} = Values.item o.col_cuts i in
  let d : {k : int | k = Values.item o.col_cuts (i + 1)} = Values.item o.col_cuts (i + 1) in
  let g : {g : int | g = common m.from order a b c d} = common m.from order a b c d in
  due_def m order o.row_cuts o.col_cuts r i; carried_def (at m.outline r i) g; meaning_def (at m.outline r i <> 15) g;
  common_def m.from order a b c d;
  let w : {w : int | w = winner m.from order a b c d} = winner m.from order a b c d in
  winner_def m.from order a b c d; Mode.rule_def ();
  Best.best_range (Mode.rule ()) (votes_for m.from order a b c d) Mode.no_key (Iarray.length order);
  votes_for_def m.from order a b c d w; Values.present_def (Mode.rule ()).range (votes_for m.from order a b c d w);
  cut_def e m.source.rows m.target.rows r a; cut_def e m.source.rows m.target.rows (r + 1) b;
  cut_def e m.source.cols m.target.cols i c; cut_def e m.source.cols m.target.cols (i + 1) d;
  let _ : {n : int | n = Iarray.length m.from && n <= 40_000} = Iarray.length m.from in
  let _ : {n : int | n = Iarray.length m.outline && n <= 40_000} = Iarray.length m.outline in
  let s = somewhere m.from g a b c d in
  even_at m.outline m.target.cols.size m.target.rows.size r; width_def m.outline r;
  let _ : {n : int | n = width m.outline r && n <= 40_000} = Iarray.length (Iarray.Refined.get m.outline r) in
  between_cuts e m.source.rows m.target.rows r a b s.row;
  between_cuts e m.source.cols m.target.cols i c d s.col;
  s
