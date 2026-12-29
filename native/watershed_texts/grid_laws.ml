(* Section 17, what its entries share: the cells that grid_spec.ml picks stand where grid_plain.ml says, and an answer that shows some items is the only one. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Plain
open Rows_plain
open Grid_plain
open Place_laws
open Rows_laws

(* {1 Columns} *)

(* The cells [c] are read from place [p] on, whether they are well formed or not. *)
let[@def] is_read (l : word list) (p : t) (c : cell) : bool @ ghost = ghost_ (c === cell_of (word_at l p) (word_at l (p + 1Z)))
let[@def] rec reads (l : word list) (p : t) (c : cell list) : bool @ ghost = ghost_ (match c with [] -> true | x :: r -> is_read l p x && reads l (p + 2Z) r)
let rec (reads_all @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n && amount l = p + 2Z * n}) : {u : unit | let c = cells_of (rest_at l p) in count c = n && reads l p c} =
  let r = rest_at l p in step l p; step l (p + 1Z); cells_of_def r; let c = cells_of r in count_def c; reads_def l p c;
  match r with [] -> () | [ _ ] -> () | v :: w :: _ -> is_read_def l p (cell_of v w); reads_all l (p + 2Z) (n - 1Z)
[@@decreases n]
let rec (behind_reads @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && n <= count c}) : {u : unit | let b = cells_behind n c in reads l (p + 2Z * n) b && count b = count c - n} =
  cells_behind_def n c; reads_def l p c; count_def c; match c with [] -> () | _ :: r -> count_up r; if n = 0Z then () else behind_reads l (p + 2Z) (n - 1Z) r

(* The [n] cells of [c] stand at place [p] and each [step] places on. *)
let[@def] rec in_column (l : word list) (p : t) (step : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (match c with [] -> n <= 0Z | x :: more -> 1Z <= n && is_at l p x && in_column l (p + step) step (n - 1Z) more)
let (one_less @ total) (m : t) (n : t) : {u : unit | m * n = m + m * (n - 1Z)} = ()
let (not_less @ total) (m : {m : t | 0Z <= m}) (n : {n : t | 0Z <= n}) : {u : unit | 0Z <= m * n} = ()
let rec (every_is @ total) (l : word list) (p : t) (step : {s : t | 1Z <= s}) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && (n = 0Z || step * (n - 1Z) < count c)}) (low : t) (high : t) :
    {u : unit | let e = every step n c in are_cells low high e === not (bad_column l p (2Z * step) n low high) && (not (are_cells low high e) || in_column l p (2Z * step) n e)} =
  every_def step n c; reads_def l p c; count_def c; count_up c; let e = every step n c in in_column_def l p (2Z * step) n e; are_cells_def low high e; bad_column_def l p (2Z * step) n low high;
  if n = 0Z then () else match c with
    | [] -> not_less step (n - 1Z)
    | x :: _ ->
      is_read_def l p x; cell_is l p low high; not_less step (n - 1Z);
      if n = 1Z then begin let b = cells_behind step c in every_def step 0Z b; in_column_def l (p + 2Z * step) (2Z * step) 0Z []; are_cells_def low high []; bad_column_def l (p + 2Z * step) (2Z * step) 0Z low high end
      else begin one_less step (n - 1Z); not_less step (n - 2Z); behind_reads l p step c; every_is l (p + 2Z * step) step (n - 1Z) (cells_behind step c) low high end
[@@decreases n]
let (pick_is @ total) (l : word list) (p : t) (at : {at : t | 0Z <= at}) (step : {s : t | 1Z <= s}) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && at <= count c && (n = 0Z || at + step * (n - 1Z) < count c)}) (low : t) (high : t) :
    {u : unit | let e = pick at step n c in let q = p + 2Z * at in are_cells low high e === not (bad_column l q (2Z * step) n low high) && (not (are_cells low high e) || in_column l q (2Z * step) n e)} =
  pick_def at step n c; behind_reads l p at c; every_is l (p + 2Z * at) step n (cells_behind at c) low high
let rec (column_is @ total) (l : word list) (p : t) (at : {at : t | 0Z <= at}) (step : {s : t | 1Z <= s}) (years : {n : t | 0Z <= n}) (size : {s : t | at <= s && (years = 0Z || at + step * (years - 1Z) < s)}) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads l p c && count c = size * n}) (low : t) (high : t) : {u : unit | column_fits low high at step years size n c === not (bad_in_watersheds l (p + 2Z * at) (2Z * step) years (2Z * size) n low high)} =
  column_fits_def low high at step years size n c; bad_in_watersheds_def l (p + 2Z * at) (2Z * step) years (2Z * size) n low high;
  if n = 0Z then () else begin one_less size n; not_less size (n - 1Z); pick_is l p at step years c low high; behind_reads l p size c; column_is l (p + 2Z * size) at step years size (n - 1Z) (cells_behind size c) low high end
[@@decreases n]

(* {1 Columns as the entries of a row}  From entry [j] on. *)

let rec (single_is @ total) (l : word list) (r : {r : row | r.y < 0Z}) (j : t) (c : {c : cell list | in_column l (x_at r j) r.x_step (r.n - j + 1Z) c}) : {u : unit | stands l r j (single c)} =
  single_def c; stands_def l r j (single c); in_column_def l (x_at r j) r.x_step (r.n - j + 1Z) c; x_at_def r j; x_at_def r (j + 1Z);
  match c with [] -> () | x :: more -> is_entry_def l r j { x; y = known 1Z }; single_is l r (j + 1Z) more
let rec (beside_is @ total) (l : word list) (r : {r : row | 0Z <= r.y}) (j : t) (c : {c : cell list | in_column l (x_at r j) r.x_step (r.n - j + 1Z) c}) (d : {d : cell list | in_column l (y_at r j) r.y_step (r.n - j + 1Z) d}) :
    {u : unit | stands l r j (beside c d)} =
  beside_def c d; stands_def l r j (beside c d); in_column_def l (x_at r j) r.x_step (r.n - j + 1Z) c; in_column_def l (y_at r j) r.y_step (r.n - j + 1Z) d; x_at_def r j; x_at_def r (j + 1Z); y_at_def r j; y_at_def r (j + 1Z);
  match c, d with x :: more, y :: more' -> is_entry_def l r j { x; y }; beside_is l r (j + 1Z) more more' | _ -> ()
let rec (all_with_is @ total) (l : word list) (r : {r : row | 0Z <= r.y && r.y_step = 0Z}) (j : t) (c : {c : cell list | in_column l (x_at r j) r.x_step (r.n - j + 1Z) c}) (y : {y : cell | is_at l r.y y}) : {u : unit | stands l r j (all_with c y)} =
  all_with_def c y; stands_def l r j (all_with c y); in_column_def l (x_at r j) r.x_step (r.n - j + 1Z) c; x_at_def r j; x_at_def r (j + 1Z); y_at_def r j;
  match c with [] -> () | x :: more -> is_entry_def l r j { x; y }; all_with_is l r (j + 1Z) more y

(* {1 What an answer shows} *)

(* [r] is what is given out for the items. *)
let[@def] rec is_written (r : t option list) (items : item list) : bool @ ghost = ghost_ (match items with
  | [] -> r === []
  | Number v :: rest -> (match r with w :: more -> w === Some v && is_written more rest | [] -> false)
  | Figure (reason, top, under) :: rest -> (reason <> 0Z || 0Z < under) && (match r with v :: w :: more -> let f = over reason (nearest top under) in v === f.v && w === Some f.why && is_written more rest | _ -> false))
let rec (written_shows @ total) (a : t option list) (o : {o : t | 0Z <= o && o <= size a}) (items : {i : item list | is_written (tail a o) i}) : {u : unit | shows a o items} =
  is_written_def (tail a o) items; shows_def a o items; tail_size a o; tail_step a o; tail_step a (o + 1Z); tail_step a (o + 2Z); size_def [];
  match items with
  | [] -> ()
  | Number v :: rest -> gives_def a o v; tail_size a (o + 1Z); reaches a o v; written_shows a (o + 1Z) rest
  | Figure (reason, top, under) :: rest -> let f = over reason (nearest top under) in quotient_told a o reason top under; gives_def a (o + 1Z) f.why; reaches a (o + 1Z) f.why; written_shows a (o + 2Z) rest
let rec (one_shown @ total) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o}) (items : {i : item list | shows a o i && shows b o i}) : {u : unit | a === b} =
  shows_def a o items; shows_def b o items;
  match items with
  | [] -> same_list a b
  | Number v :: rest -> one_more a b o v; one_shown a b (o + 1Z) rest
  | Figure (reason, top, under) :: rest -> quotient_more a b o reason top under; one_shown a b (o + 2Z) rest

(* One more item in front. *)
let (number_put @ total) (v : t) (r : t option list) (items : {i : item list | is_written r i}) : {u : unit | is_written (Some v :: r) (Number v :: items)} = is_written_def (Some v :: r) (Number v :: items)
let (cell_put @ total) (reason : t) (top : t) (under : {u : t | reason <> 0Z || 0Z < u}) (f : {f : cell | f === over reason (nearest top under)}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put f r) (Figure (reason, top, under) :: items)} = put_def f r; is_written_def (put f r) (Figure (reason, top, under) :: items)
let (whole_put @ total) (reason : t) (v : t) (f : {f : cell | f === over reason v}) (r : t option list) (items : {i : item list | is_written r i}) : {u : unit | is_written (put f r) (Figure (reason, v, 1Z) :: items)} =
  nearest_def v 1Z; cell_put reason v 1Z f r items
let (rounded_put @ total) (scale : t) (e : exact) (reason : t) (top : t) (under : {u : t | e.lack = reason && (reason <> 0Z || (0Z < u && e.top = top && e.under = u))}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (rounded scale e) r) (Figure (reason, scale * top, under) :: items)} =
  rounded_def scale e; over_def reason (nearest (scale * top) under); over_def reason (nearest (scale * e.top) e.under); cell_put reason (scale * top) under (rounded scale e) r items

(* A cell that every watershed has once, taken from all of them, and from one. *)
let rec (behind_twice @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) (c : cell list) : {u : unit | cells_behind a (cells_behind b c) === cells_behind (a + b) c} =
  cells_behind_def b c; cells_behind_def (a + b) c; cells_behind_def a []; if b = 0Z then () else match c with [] -> () | _ :: more -> behind_twice a (b - 1Z) more
let rec (whole_column @ total) (l : word list) (p : t) (at : {at : t | 0Z <= at}) (size : {s : t | at < s}) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && count c = size * n}) (low : t)
    (high : {h : t | column_fits low h at 1Z 1Z size n c}) : {u : unit | let e = pick at size n c in in_column l (p + 2Z * at) (2Z * size) n e && are_cells low high e} =
  are_cells_def low high []; are_cells_def low high (pick at size n c); are_cells_def low high (pick at 1Z 1Z c); column_fits_def low high at 1Z 1Z size n c;
  if n = 0Z then begin pick_def at size n c; every_def size 0Z (cells_behind at c); in_column_def l (p + 2Z * at) (2Z * size) 0Z [] end
  else begin
    one_less size n; not_less size (n - 1Z); pick_is l p at 1Z 1Z c low high; let e = pick at 1Z 1Z c in in_column_def l (p + 2Z * at) 2Z 1Z e; behind_reads l p size c; let later = cells_behind size c in whole_column l (p + 2Z * size) at size (n - 1Z) later low high;
    pick_def at 1Z 1Z c; let b = cells_behind at c in behind_reads l p at c; every_def 1Z 1Z b; pick_def at size n c; every_def size n b; in_column_def l (p + 2Z * at) (2Z * size) n (pick at size n c); pick_def at size (n - 1Z) later;
    behind_twice at size c; behind_twice size at c end
[@@decreases n]

(* {1 Picks from cells that are known to be in their range} *)

let rec (every_stands @ total) (l : word list) (p : t) (step : {s : t | 1Z <= s}) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && (n = 0Z || step * (n - 1Z) < count c)}) : {u : unit | in_column l p (2Z * step) n (every step n c)} =
  every_def step n c; stand_def l p c; count_def c; count_up c; in_column_def l p (2Z * step) n (every step n c);
  if n = 0Z then () else match c with
    | [] -> not_less step (n - 1Z)
    | _ :: _ ->
      if n = 1Z then begin every_def step 0Z (cells_behind step c); in_column_def l (p + 2Z * step) (2Z * step) 0Z [] end
      else begin one_less step (n - 1Z); not_less step (n - 2Z); parted l p c step; every_stands l (p + 2Z * step) step (n - 1Z) (cells_behind step c) end
[@@decreases n]
let (pick_stands @ total) (l : word list) (p : t) (at : {at : t | 0Z <= at}) (step : {s : t | 1Z <= s}) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && at <= count c && (n = 0Z || at + step * (n - 1Z) < count c)}) :
    {u : unit | in_column l (p + 2Z * at) (2Z * step) n (pick at step n c)} = pick_def at step n c; parted l p c at; every_stands l (p + 2Z * at) step n (cells_behind at c)
let rec (cell_in_column @ total) (l : word list) (p : t) (step : t) (n : t) (c : {c : cell list | in_column l p step n c}) (i : {i : t | 1Z <= i && i <= n}) : {u : unit | is_at l (p + (i - 1Z) * step) (Latest_spec.cell_in c i)} =
  in_column_def l p step n c; Latest_spec.cell_in_def c i; match c with [] -> () | _ :: more -> if i = 1Z then () else cell_in_column l (p + step) step (n - 1Z) more (i - 1Z)
