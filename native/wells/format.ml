(* The words of an input file, and the lines of the output.

   An input is an array of whole numbers, its words. One number is one word, a list is its length and
   then its numbers, and a table is its number of rows and then its rows, each one a list. *)
open Values
open Borrow_iarray
open Spelled
open Rule

(* {1 Pieces} *)

type piece = One of int | Row of column | Rows of rows

let[@def transparent] most = 1_000_000_000_000_000

(* The words from place [k] up to [e] are these pieces, one after another. *)
let[@def] rec stand (w : words @ immutable total) (k : int) (l : piece list) (e : int) =
  match l with
  | [] -> k = e && 0 <= k && k <= Iarray.length w
  | One v :: later -> there w k && item w k = v && stand w (k + 1) later e
  | Row a :: later -> row_is w k a && stand w (row_end w k) later e
  | Rows a :: later -> list_is (row_is w) (row_end w) w k a && stand w (list_end most (row_end w) w k) later e

(* {2 The two kinds of input}  The first word says which: 1 is the whole pipeline and 2 is an archive. *)

let[@def] of_grids (g : grids) (later : piece list) = One g.size :: Row g.at :: Rows g.values :: Rows g.centre :: Rows g.touched :: Rows g.share :: later

let[@def] of_lists (i : input) =
  Row i.hours :: Rows i.rates :: Row i.id :: Row i.cell :: of_grids i.daily (of_grids i.monthly [Row i.covered; Row i.yield; Row i.known; Row i.first; Row i.last])

let[@def] pieces (i : input) =
  One 1 :: One i.year :: One i.month :: One i.day :: One i.days :: One i.cells :: One i.sheds
  :: One i.need :: One i.start :: One i.strict :: One i.gaps :: One i.low :: One i.gap :: One i.weight :: One i.each :: One i.part :: One i.n :: of_lists i

let[@def] archive_pieces (a : Archive.archive) = [
  One 2; One a.strict; One a.marked; One a.west; One a.north; One a.dx; One a.dy; One a.nx; One a.ny;
  One a.area_west; One a.area_south; One a.area_east; One a.area_north; Row a.have; Row a.want; Rows a.rain]

(* {1 Reading} *)

type shape = Number | List | Table
let[@def] rec shapes (l : piece list) = match l with [] -> [] | One _ :: later -> Number :: shapes later | Row _ :: later -> List :: shapes later | Rows _ :: later -> Table :: shapes later

let[@def] grid_shapes (later : shape list) = Number :: List :: Table :: Table :: Table :: Table :: later
let[@def] run_shapes () =
  Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number :: Number
  :: List :: Table :: List :: List :: grid_shapes (grid_shapes [List; List; List; List; List])
let[@def] archive_shapes () =
  [Number; Number; Number; Number; Number; Number; Number; Number; Number; Number; Number; Number; Number; List; List; Table]

(* Where a piece of this shape ends, or -1. *)
let[@def] piece_end (w : words @ immutable total) (k : int) (s : shape) =
  match s with Number -> if there w k then k + 1 else -1 | List -> row_end w k | Table -> list_end most (row_end w) w k

let rec (rows_inside @ total) (w : words) (n : int) (k : {k : int | k <= Iarray.length w}) : {u : unit | things_end (row_end w) n k <= Iarray.length w} =
  things_end_def (row_end w) n k; row_ends_at w k; if 0 < n && 0 <= k then rows_inside w (n - 1) (row_end w k) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (piece_end_is @ total) (w : words) (k : int) (s : shape) : {e : int | e = piece_end w k s && (e < 0 || (0 <= k && e <= Iarray.length w))} =
  ghost_ (piece_end_def w k s; row_ends_at w k; list_end_def most (row_end w) w k; if there w k then rows_inside w (item w k) (k + 1) else ());
  match s with
  | Number -> if there w k then k + 1 else -1
  | List -> if there w k then begin let n = get w k in if 0 <= n && n < Iarray.length w - k then k + 1 + n else -1 end else -1
  | Table -> list_end most (row_end w) w k

let[@def] rec spans (w : words @ immutable total) (k : int) (l : shape list) =
  match l with [] -> k | s :: later -> let e = piece_end w k s in if e < 0 then -1 else spans w e later

let (from_there @ total) (w : words) (k : int) (l : piece list) (e : {e : int | stand w k l e}) : {u : unit | 0 <= k} = stand_def w k l e; match l with
  | [] | One _ :: _ -> () | Row a :: _ -> row_is_def w k a | Rows a :: _ -> list_is_def (row_is w) (row_end w) w k a

(* What stands in the words spans them. *)
let rec (stands @ total) (w : words) (k : int) (l : piece list) (e : {e : int | stand w k l e}) : {u : unit | spans w k (shapes l) = e && 0 <= e} =
  stand_def w k l e; shapes_def l; spans_def w k (shapes l);
  match l with
  | [] -> ()
  | One _ :: later -> piece_end_def w k Number; let _e = piece_end_is w k Number in stands w (k + 1) later e
  | Row _ :: later -> piece_end_def w k List; stands w (row_end w k) later e; let _e = piece_end_is w k List in stand_def w (row_end w k) later e; from_there w (row_end w k) later e
  | Rows _ :: later -> piece_end_def w k Table; stands w (list_end most (row_end w) w k) later e; from_there w (list_end most (row_end w) w k) later e

type room = rows
type read = Nothing | Pieces of piece list * int

let rec (read_pieces @ total) (w : words) (room : {p : room | Iarray.length w <= Iarray.length p}) (k : {k : int | 0 <= k && k <= Iarray.length w}) (l : shape list) :
    {r : read | match r with Nothing -> spans w k l = -1 | Pieces (p, e) -> stand w k p e && shapes p === l} =
  ghost_ (spans_def w k l; stand_def w k [] k; shapes_def []);
  match l with
  | [] -> Pieces ([], k)
  | s :: later ->
    let e = piece_end_is w k s in
    if e < 0 then Nothing
    else begin
      ghost_ (piece_end_def w k s);
      let p = (match s with Number -> One (get w k) | List -> Row (read_row w k) | Table -> Rows (read_list most (row_is w) (row_end w) (fun k -> read_row w k) w room k)) in
      match read_pieces w room e later with
      | Nothing -> Nothing
      | Pieces (rest, e) -> ghost_ (stand_def w k (p :: rest) e; shapes_def (p :: rest)); Pieces (p :: rest, e)
    end

(* The same words are not two lists of pieces of the same shapes. *)
let rec (only @ total) (w : words) (k : int) (a : piece list) (b : {b : piece list | shapes a === shapes b}) (e : {e : int | stand w k a e && stand w k b e}) : {u : unit | a === b} =
  stand_def w k a e; stand_def w k b e; shapes_def a; shapes_def b;
  match a, b with
  | One _ :: a, One _ :: b -> only w (k + 1) a b e
  | Row x :: a, Row y :: b -> row_same w k x y; only w (row_end w k) a b e
  | Rows x :: a, Rows y :: b -> list_same (row_is w) (row_end w) (fun k u v -> row_same w k u v) w k x y; only w (list_end most (row_end w) w k) a b e
  | _ -> ()

(* {2 From pieces to an input} *)

type a_number = { v : int; after : piece list }
type a_list = { row : column; after_row : piece list }
type a_table = { rows : rows; after_rows : piece list }

let[@def transparent] first (l : shape list) (s : shape) = match l, s with Number :: _, Number | List :: _, List | Table :: _, Table -> true | _ -> false
let[@def transparent] tail (l : shape list) = match l with _ :: later -> later | [] -> []

let (number @ total) (l : {l : piece list | first (shapes l) Number}) : {a : a_number | l === One a.v :: a.after && shapes a.after === tail (shapes l)} =
  ghost_ (shapes_def l); match l with One v :: after -> { v; after } | _ -> { v = 0; after = [] }
let (list @ total) (l : {l : piece list | first (shapes l) List}) : {a : a_list | l === Row a.row :: a.after_row && shapes a.after_row === tail (shapes l)} =
  ghost_ (shapes_def l); match l with Row row :: after_row -> { row; after_row } | _ -> { row = [: :]; after_row = [] }
let (table @ total) (l : {l : piece list | first (shapes l) Table}) : {a : a_table | l === Rows a.rows :: a.after_rows && shapes a.after_rows === tail (shapes l)} =
  ghost_ (shapes_def l); match l with Rows rows :: after_rows -> { rows; after_rows } | _ -> { rows = [: :]; after_rows = [] }

type of_kind = { grids : grids; rest : piece list }
let (grids_of @ total) (later : shape list @ ghost) (l : {l : piece list | shapes l === grid_shapes later}) :
    {g : of_kind | l === of_grids g.grids g.rest && shapes g.rest === later} =
  ghost_ (grid_shapes_def later);
  let size = number l in let at = list size.after in let values = table at.after_row in let centre = table values.after_rows in let touched = table centre.after_rows in let share = table touched.after_rows in
  let g = { size = size.v; at = at.row; values = values.rows; centre = centre.rows; touched = touched.rows; share = share.rows } in
  ghost_ (of_grids_def g share.after_rows); { grids = g; rest = share.after_rows }

let (run_of @ total) (l : {l : piece list | shapes l === run_shapes ()}) : {i : input | match l with One kind :: later -> pieces i === One 1 :: later | _ -> false} =
  ghost_ (run_shapes_def ());
  let kind = number l in
  let year = number kind.after in let month = number year.after in let day = number month.after in let days = number day.after in let cells = number days.after in let sheds = number cells.after in
  let need = number sheds.after in let start = number need.after in let strict = number start.after in let gaps = number strict.after in let low = number gaps.after in let gap = number low.after in
  let weight = number gap.after in let each = number weight.after in let part = number each.after in let n = number part.after in
  let hours = list n.after in let rates = table hours.after_row in let id = list rates.after_rows in let cell = list id.after_row in
  let five = ghost_ [List; List; List; List; List] in
  let daily = grids_of (ghost_ (grid_shapes five)) cell.after_row in let monthly = grids_of five daily.rest in
  let covered = list monthly.rest in let yield = list covered.after_row in let known = list yield.after_row in let first = list known.after_row in let last = list first.after_row in
  ghost_ (shapes_def last.after_row);
  let i = {
    year = year.v; month = month.v; day = day.v; days = days.v; cells = cells.v; sheds = sheds.v; need = need.v; start = start.v; strict = strict.v; gaps = gaps.v; low = low.v; gap = gap.v; weight = weight.v; each = each.v; part = part.v; n = n.v;
    hours = hours.row; rates = rates.rows; id = id.row; cell = cell.row; daily = daily.grids; monthly = monthly.grids; covered = covered.row; yield = yield.row; known = known.row; first = first.row; last = last.row } in
  ghost_ (pieces_def i; of_lists_def i); i

let (archive_of @ total) (l : {l : piece list | shapes l === archive_shapes ()}) : {a : Archive.archive | match l with One kind :: later -> archive_pieces a === One 2 :: later | _ -> false} =
  ghost_ (archive_shapes_def ());
  let kind = number l in
  let strict = number kind.after in let marked = number strict.after in let west = number marked.after in let north = number west.after in let dx = number north.after in let dy = number dx.after in
  let nx = number dy.after in let ny = number nx.after in let area_west = number ny.after in let area_south = number area_west.after in let area_east = number area_south.after in
  let area_north = number area_east.after in
  let have = list area_north.after in let want = list have.after_row in let rain = table want.after_row in
  ghost_ (shapes_def rain.after_rows);
  let a = { Archive.strict = strict.v; marked = marked.v; west = west.v; north = north.v; dx = dx.v; dy = dy.v; nx = nx.v; ny = ny.v; area_west = area_west.v; area_south = area_south.v; area_east = area_east.v; area_north = area_north.v; have = have.row; want = want.row; rain = rain.rows } in
  ghost_ (archive_pieces_def a); a

(* {2 The file} *)

type file = Unread | Run of input | Of_archive of Archive.archive

(* All the words are the pieces of an input. *)
let[@def] is_file (w : words @ immutable total) (f : file) =
  match f with
  | Run i -> stand w 0 (pieces i) (Iarray.length w)
  | Of_archive a -> stand w 0 (archive_pieces a) (Iarray.length w)
  | Unread -> not (item w 0 = 1 && spans w 0 (run_shapes ()) = Iarray.length w) && not (item w 0 = 2 && spans w 0 (archive_shapes ()) = Iarray.length w)

let (read @ total) (w : words) (room : {p : room | Iarray.length w <= Iarray.length p}) : {f : file | is_file w f} =
  ghost_ (is_file_def w Unread; item_def w 0);
  let kind = if 0 < Iarray.length w then get w 0 else 0 in
  if kind = 1 then
    (match read_pieces w room 0 (run_shapes ()) with
     | Pieces (l, e) ->
       ghost_ (stands w 0 l e);
       if e = Iarray.length w then begin let i = run_of l in ghost_ (stand_def w 0 l e; stand_def w 0 (pieces i) e; is_file_def w (Run i)); Run i end else Unread
     | Nothing -> Unread)
  else if kind = 2 then
    (match read_pieces w room 0 (archive_shapes ()) with
     | Pieces (l, e) ->
       ghost_ (stands w 0 l e);
       if e = Iarray.length w then begin let a = archive_of l in ghost_ (stand_def w 0 l e; stand_def w 0 (archive_pieces a) e; is_file_def w (Of_archive a)); Of_archive a end else Unread
     | Nothing -> Unread)
  else Unread

(* {3 What stands is read}  A file that holds an input is never unread, and it holds no other one. *)

let[@def transparent] shape_of (p : piece) = match p with One _ -> Number | Row _ -> List | Rows _ -> Table

let (four @ total) (l : piece list) : {r : piece list | match l with a :: b :: c :: d :: later -> r === later && shapes l === shape_of a :: shape_of b :: shape_of c :: shape_of d :: shapes later | _ -> true} =
  shapes_def l;
  match l with
  | a :: b :: c :: d :: later -> shapes_def (b :: c :: d :: later); shapes_def (c :: d :: later); shapes_def (d :: later); later
  | _ -> l

let (shapes_of @ total) (i : input) : {u : unit | shapes (pieces i) === run_shapes ()} =
  pieces_def i; of_lists_def i; run_shapes_def ();
  let five = [Row i.covered; Row i.yield; Row i.known; Row i.first; Row i.last] in let fives = [List; List; List; List; List] in
  of_grids_def i.monthly five; of_grids_def i.daily (of_grids i.monthly five); grid_shapes_def fives; grid_shapes_def (grid_shapes fives);
  shapes_def [Row i.first; Row i.last]; shapes_def [Row i.last]; shapes_def [];
  let _l = four (four (four (four (four (four (four (four (four (pieces i))))))))) in ()

let (shapes_of_archive @ total) (a : Archive.archive) : {u : unit | shapes (archive_pieces a) === archive_shapes ()} =
  archive_pieces_def a; archive_shapes_def (); shapes_def []; let _l = four (four (four (four (archive_pieces a)))) in ()

let (run_is_read @ total) (w : words) (i : {i : input | stand w 0 (pieces i) (Iarray.length w)}) (f : {f : file | is_file w f}) : {u : unit | match f with Run j -> pieces j === pieces i | _ -> false} =
  shapes_of i; stands w 0 (pieces i) (Iarray.length w); pieces_def i; stand_def w 0 (pieces i) (Iarray.length w); is_file_def w f;
  match f with
  | Run j -> shapes_of j; only w 0 (pieces j) (pieces i) (Iarray.length w)
  | Of_archive a -> archive_pieces_def a; stand_def w 0 (archive_pieces a) (Iarray.length w)
  | Unread -> ()

let (archive_is_read @ total) (w : words) (a : {a : Archive.archive | stand w 0 (archive_pieces a) (Iarray.length w)}) (f : {f : file | is_file w f}) : {u : unit | match f with Of_archive b -> b === a | _ -> false} =
  shapes_of_archive a; stands w 0 (archive_pieces a) (Iarray.length w); archive_pieces_def a; stand_def w 0 (archive_pieces a) (Iarray.length w); is_file_def w f;
  match f with
  | Of_archive b -> shapes_of_archive b; archive_pieces_def b; only w 0 (archive_pieces b) (archive_pieces a) (Iarray.length w)
  | Run j -> pieces_def j; stand_def w 0 (pieces j) (Iarray.length w)
  | Unread -> ()

(* The pieces say all of the input. *)
let (only_input @ total) (i : input) (j : {j : input | pieces j === pieces i}) : {u : unit | i === j} =
  pieces_def i; pieces_def j; of_lists_def i; of_lists_def j;
  let a = [Row i.covered; Row i.yield; Row i.known; Row i.first; Row i.last] in let b = [Row j.covered; Row j.yield; Row j.known; Row j.first; Row j.last] in
  of_grids_def i.monthly a; of_grids_def i.daily (of_grids i.monthly a); of_grids_def j.monthly b; of_grids_def j.daily (of_grids j.monthly b)

(* {1 The order once more}  Where each number and list of an input is. The numbers have the places 1 to 16,
   and each list begins where the one before it ends. *)

let[@def] grids_at (w : words @ immutable total) (k : int) (g : grids) (e : int) =
  let at = k + 1 in let values = row_end w at in let centre = list_end most (row_end w) w values in let touched = list_end most (row_end w) w centre in let share = list_end most (row_end w) w touched in
  item w k = g.size && row_is w at g.at && list_is (row_is w) (row_end w) w values g.values && list_is (row_is w) (row_end w) w centre g.centre
  && list_is (row_is w) (row_end w) w touched g.touched && list_is (row_is w) (row_end w) w share g.share && list_end most (row_end w) w share = e

let[@def] numbers_at (w : words @ immutable total) (i : input) =
  item w 1 = i.year && item w 2 = i.month && item w 3 = i.day && item w 4 = i.days && item w 5 = i.cells && item w 6 = i.sheds && item w 7 = i.need && item w 8 = i.start
  && item w 9 = i.strict && item w 10 = i.gaps && item w 11 = i.low && item w 12 = i.gap && item w 13 = i.weight && item w 14 = i.each && item w 15 = i.part && item w 16 = i.n

let (four_numbers @ total) (w : words) (k : {k : int | 0 <= k && k <= 1_000}) (l : piece list) (e : {e : int | stand w k l e}) :
    {u : unit | match l with One a :: One b :: One c :: One d :: later -> item w k = a && item w (k + 1) = b && item w (k + 2) = c && item w (k + 3) = d && stand w (k + 4) later e | _ -> true} =
  match l with
  | One a :: One b :: One c :: One d :: later -> stand_def w k l e; stand_def w (k + 1) (One b :: One c :: One d :: later) e; stand_def w (k + 2) (One c :: One d :: later) e; stand_def w (k + 3) (One d :: later) e
  | _ -> ()

let (grids_stand @ total) (w : words) (k : int) (g : grids) (later : piece list) (e : {e : int | stand w k (of_grids g later) e}) :
    {k' : int | grids_at w k g k' && stand w k' later e} =
  let l5 = Rows g.share :: later in let l4 = Rows g.touched :: l5 in let l3 = Rows g.centre :: l4 in let l2 = Rows g.values :: l3 in let l1 = Row g.at :: l2 in
  of_grids_def g later;
  let at = k + 1 in let values = row_end w at in let centre = list_end most (row_end w) w values in let touched = list_end most (row_end w) w centre in let share = list_end most (row_end w) w touched in
  let k' = list_end most (row_end w) w share in
  stand_def w k (One g.size :: l1) e; stand_def w at l1 e; stand_def w values l2 e; stand_def w centre l3 e; stand_def w touched l4 e; stand_def w share l5 e; grids_at_def w k g k'; k'

(* The places after the numbers: of [hours], [rates], [id], [cell], the two kinds of grids, [covered],
   [yield], [known], [first] and [last], after which the words end. *)
let[@def] lists_at (w : words @ immutable total) (i : input) (daily : int) (monthly : int) (covered : int) =
  let rates = row_end w 17 in let id = list_end most (row_end w) w rates in let cell = row_end w id in
  let yield = row_end w covered in let known = row_end w yield in let first = row_end w known in let last = row_end w first in
  row_is w 17 i.hours && list_is (row_is w) (row_end w) w rates i.rates && row_is w id i.id && row_is w cell i.cell && daily = row_end w cell
  && grids_at w daily i.daily monthly && grids_at w monthly i.monthly covered
  && row_is w covered i.covered && row_is w yield i.yield && row_is w known i.known && row_is w first i.first && row_is w last i.last && row_end w last = Iarray.length w

type starts = { daily_at : int; monthly_at : int; covered_at : int }

let (order @ total) (w : words) (i : {i : input | is_file w (Run i)}) : {s : starts | item w 0 = 1 && numbers_at w i && lists_at w i s.daily_at s.monthly_at s.covered_at} =
  is_file_def w (Run i); let e = Iarray.length w in
  let l = pieces i in pieces_def i;
  let a = four l in let b = four a in let c = four b in
  four_numbers w 0 l e; four_numbers w 4 a e; four_numbers w 8 b e; four_numbers w 12 c e;
  let five = [Row i.covered; Row i.yield; Row i.known; Row i.first; Row i.last] in
  let monthly = of_grids i.monthly five in let daily = of_grids i.daily monthly in
  let l0 = of_lists i in of_lists_def i;
  let rates = row_end w 17 in let id = list_end most (row_end w) w rates in let cell = row_end w id in let from = row_end w cell in
  stand_def w 16 (One i.n :: l0) e; stand_def w 17 l0 e; stand_def w rates (Rows i.rates :: Row i.id :: Row i.cell :: daily) e; stand_def w id (Row i.id :: Row i.cell :: daily) e; stand_def w cell (Row i.cell :: daily) e;
  let second = grids_stand w from i.daily monthly e in let covered = grids_stand w second i.monthly five e in
  let yield = row_end w covered in let known = row_end w yield in let first = row_end w known in let last = row_end w first in
  stand_def w covered five e; stand_def w yield [Row i.yield; Row i.known; Row i.first; Row i.last] e; stand_def w known [Row i.known; Row i.first; Row i.last] e;
  stand_def w first [Row i.first; Row i.last] e; stand_def w last [Row i.last] e; stand_def w (row_end w last) [] e;
  numbers_at_def w i; lists_at_def w i from second covered; { daily_at = from; monthly_at = second; covered_at = covered }

let[@def] archive_at (w : words @ immutable total) (a : Archive.archive) =
  let want = row_end w 13 in let rain = row_end w want in
  item w 0 = 2 && item w 1 = a.strict && item w 2 = a.marked && item w 3 = a.west && item w 4 = a.north && item w 5 = a.dx && item w 6 = a.dy && item w 7 = a.nx && item w 8 = a.ny
  && item w 9 = a.area_west && item w 10 = a.area_south && item w 11 = a.area_east && item w 12 = a.area_north
  && row_is w 13 a.have && row_is w want a.want && list_is (row_is w) (row_end w) w rain a.rain && list_end most (row_end w) w rain = Iarray.length w

let (archive_order @ total) (w : words) (a : {a : Archive.archive | is_file w (Of_archive a)}) : {u : unit | archive_at w a} =
  is_file_def w (Of_archive a); archive_pieces_def a; let e = Iarray.length w in
  let l = archive_pieces a in let b = four l in let c = four b in
  four_numbers w 0 l e; four_numbers w 4 b e; four_numbers w 8 c e;
  let want = row_end w 13 in let rain = row_end w want in
  stand_def w 12 [One a.area_north; Row a.have; Row a.want; Rows a.rain] e; stand_def w 13 [Row a.have; Row a.want; Rows a.rain] e; stand_def w want [Row a.want; Rows a.rain] e; stand_def w rain [Rows a.rain] e;
  stand_def w (list_end most (row_end w) w rain) [] e; archive_at_def w a
