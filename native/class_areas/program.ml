(* The whole program: from the characters of the header and the rows of the maps to the characters of the answer. *)
open Values
open Borrow_iarray
open Area_spec
open Tables
open Format

(* {1 The header} *)

let[@def] rec as_numbers (l : words) (wrong : bool) : Digits.numbers = match l with [] -> if wrong then Digits.Wrong else Digits.End | v :: later -> Digits.Number (v, as_numbers later wrong)

let[@def] rec forward (back : int list) (l : words) : words = match back with [] -> l | v :: before -> forward before (v :: l)

let rec (forward_is @ total) (back : int list) (l : words) (wrong : bool) : {u : unit | as_numbers (forward back l) wrong === Digits.onto back (as_numbers l wrong)} =
  forward_def back l; Digits.onto_def back (as_numbers l wrong);
  match back with [] -> () | v :: before -> as_numbers_def (v :: l) wrong; forward_is before (v :: l) wrong

(* A text that holds anything but whole numbers, or numbers that describe no table and grid, gives nothing. *)
let[@def] is_header (text : Digits.text) (l : words) (wrong : bool) (j : reading) : bool @ ghost = ghost_ (
  as_numbers l wrong === Digits.numbers Digits.Between text && (if wrong then j === Unread else j === read_job l))

type header = { job : reading; numbers : words @@ ghost; wrong : bool }

let (header @ total) (text : Digits.text) : {h : header | is_header text h.numbers h.wrong h.job} =
  let s = Digits.scan text in
  let l = forward s.back [] in
  ghost_ (forward_is s.back [] s.wrong; as_numbers_def [] s.wrong; Digits.ending_def s.wrong);
  let job = if s.wrong then Unread else read_job l in
  ghost_ (is_header_def text l s.wrong job);
  { job; numbers = ghost_ l; wrong = s.wrong }

(* {1 An array cut into pieces of one size} *)

(* The pieces from the [j]th on begin at [k]. *)
let[@def] rec cuts : ('a : immutable_data). 'a iarray @ immutable total -> int -> 'a iarray iarray @ immutable total -> int -> int -> bool @ ghost = fun p size g j k -> ghost_ (
  if 0 <= j && j < Iarray.length g then Vox_iarray.at g j === Some (Vox_iarray.slice p k (k + size)) && cuts p size g (j + 1) (k + size) else true)
[@@decreases let j : int = j in let n : int = Iarray.length g in if 0 <= j && j < n then n - j else 0]

type size = {n : int | 0 <= n && n <= 1_000_000_000}

module Room = struct
  open Bigint
  (* [n] pieces of [size] from [k] on end at [e]. *)
  let[@def] ends (n : int) (size : int) (k : int) (e : int) = of_int k + of_int n * of_int size = of_int e

  let (one @ total) (n : {n : int | Stdlib.( < ) 0 n}) (size : size) (k : {k : int | Stdlib.( <= ) 0 k}) (e : {e : int | ends n size k e && Stdlib.( <= ) e 2_000_000_000_000_000_000}) :
      {u : unit | ends (Stdlib.( - ) n 1) size (Stdlib.( + ) k size) e && Stdlib.( <= ) k e && Stdlib.( <= ) (Stdlib.( + ) k size) e && Stdlib.( <= ) 0 (Stdlib.( + ) k size)} =
    let s : int = size in
    ends_def n s k e; ends_def (Stdlib.( - ) n 1) s (Stdlib.( + ) k s) e;
    (() : {u : unit | (of_int n - of_int 1) * of_int s >= of_int 0 && of_int n * of_int s = (of_int n - of_int 1) * of_int s + of_int s})
end

let rec (keep_cuts @ total) : ('a : immutable_data). (p : 'a iarray) @ immutable total -> (size : int) -> (g : 'a iarray iarray) @ immutable total -> (j : {j : int | 0 <= j}) -> (k : {k : int | cuts p size g j k}) ->
    (i : {i : int | i < j}) -> (v : 'a iarray) @ immutable total -> {u : unit | cuts p size (Vox_iarray.updated g i v) j k} =
  fun p size g j k i v ->
  cuts_def p size g j k; cuts_def p size (Vox_iarray.updated g i v) j k; Vox_iarray.updated_length g i v;
  if j < Iarray.length g then begin Vox_iarray.updated_read g i v j; keep_cuts p size g (j + 1) (k + size) i v end else ()
[@@decreases let j : int = j in let n : int = Iarray.length g in if j < n then n - j else 0]

let rec (cut_from @ total) : ('a : immutable_data). (p : {p : 'a iarray | Iarray.length p <= 2_000_000_000_000_000_000}) @ immutable total -> (size : size) -> (n : {n : int | 0 <= n}) ->
    (j : {j : int | 0 <= j && j <= n}) -> (k : {k : int | 0 <= k && Room.ends (n - j) size k (Iarray.length p)}) ->
    (a : {a : 'a iarray Owned_array.t | Iarray.length (Owned_array.contents a) = n}) @ unique ->
    {r : 'a iarray Owned_array.t | Iarray.length (Owned_array.contents r) = n && cuts p size (Owned_array.contents r) j k} @ unique =
  fun p size n j k a ->
  if j = n then begin ghost_ (cuts_def p size (Owned_array.contents (borrow_ a)) j k); a end
  else begin
    ghost_ (Room.one (n - j) size k (Iarray.length p));
    let v = Vox_iarray.slice p k (k + size) in
    let r = cut_from p size n (j + 1) (k + size) a in
    let before = ghost_ (Owned_array.contents (borrow_ r)) in
    ghost_ (keep_cuts p size before (j + 1) (k + size) j v; Vox_iarray.updated_read before j v j; Vox_iarray.updated_length before j v; cuts_def p size (Vox_iarray.updated before j v) j k);
    Owned_array.set r j v
  end
[@@decreases let j : int = j in let n : int = n in n - j]

(* [pool] gives the array for the pieces. *)
let (cut @ total) : ('a : immutable_data). (p : {p : 'a iarray | Iarray.length p <= 2_000_000_000_000_000_000}) @ immutable total -> (size : size) ->
    (pool : {g : 'a iarray iarray | Room.ends (Iarray.length g) size 0 (Iarray.length p)}) @ immutable total ->
    {g : 'a iarray iarray | Iarray.length g = Iarray.length pool && cuts p size g 0 0} =
  fun p size pool -> Owned_array.into_iarray (cut_from p size (Iarray.length pool) 0 0 (Owned_array.of_iarray pool))

(* {1 The input that a header and the rows stand for}

   The rows of the ids come first, and then those of each map. *)

let[@def] rec holds_list (a : int iarray) (i : int) (l : int list) = match l with [] -> i = Iarray.length a | v :: later -> 0 <= i && i < Iarray.length a && item a i = v && holds_list a (i + 1) later

let[@def] table_of (f : form) (fill : int list) (figures : figure list) : bool @ ghost = ghost_ (
  match f with Any_table (l, g) -> fill === l && figures === g | Entry c -> choice_ok c && fill === fill_of c && figures === figures_of c)

let[@def] form_ok (f : form) = match f with Any_table _ -> true | Entry c -> choice_ok c

let[@def] rec is_long (l : int list) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && is_long later (n - 1)

(* A header with an entry and a grid within the ranges of section 2, and one area for each row. *)
let[@def] header_ok (j : job) =
  form_ok j.form && 1 <= j.w && j.w <= 1_000_000 && 1 <= j.h && j.h <= 1_000_000 && 1 <= j.d && j.d <= 1_000_000 && 1 <= j.k && j.k <= 20 && is_long j.areas j.h

(* The number of rows fits too. The length of each row is a matter of [accepted]. *)
let[@def] shape_ok (j : job) (rows : grid) = header_ok j && Room.ends (j.k + 1) j.h 0 (Iarray.length rows)

let[@def] is_input (j : job) (rows : grid) (x : input) : bool @ ghost = ghost_ (
  x.sheds = j.w && x.rows = j.h && x.cols = j.d && holds_list x.ground 0 j.areas && table_of j.form x.fill x.figures
  && Iarray.length x.maps = j.k && x.ids === Vox_iarray.slice rows 0 j.h && cuts rows j.h x.maps 0 j.h)

type result = { sheet : sheet option; input : input option @@ ghost }

let[@def] is_result (j : job) (rows : grid) (sheet : sheet option) (input : input option) : bool @ ghost = ghost_ (
  match input with
  | None -> sheet === None && not (shape_ok j rows)
  | Some x -> shape_ok j rows && is_input j rows x && is_answer x sheet)

(* {1 The answer to a header and rows} *)

let rec (keep_list @ total) (a : int iarray) (i : int) (l : {l : int list | holds_list a i l}) (k : {k : int | 0 <= k && k < i}) (v : int) : {u : unit | holds_list (Vox_iarray.updated a k v) i l} =
  let b = Vox_iarray.updated a k v in
  holds_list_def a i l; holds_list_def b i l; Vox_iarray.updated_length a k v;
  match l with [] -> () | _ :: later -> Vox_iarray.updated_read a k v i; Vox_iarray.at_get a i; Vox_iarray.at_get b i; item_def a i; item_def b i; keep_list a (i + 1) later k v

let rec (of_list @ total) (n : int) (i : {i : int | 0 <= i && i <= n}) (l : {l : int list | is_long l (n - i)}) (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n} @ unique) :
    {r : int Owned_array.t | Iarray.length (Owned_array.contents r) = n && holds_list (Owned_array.contents r) i l} @ unique =
  ghost_ (is_long_def l (n - i));
  match l with
  | [] -> ghost_ (holds_list_def (Owned_array.contents (borrow_ a)) i l); a
  | v :: later ->
    let r = of_list n (i + 1) later a in
    let before = ghost_ (Owned_array.contents (borrow_ r)) in
    ghost_ (keep_list before (i + 1) later i v; Vox_iarray.updated_read before i v i; Vox_iarray.updated_length before i v; Vox_iarray.at_get (Vox_iarray.updated before i v) i;
      item_def (Vox_iarray.updated before i v) i; holds_list_def (Vox_iarray.updated before i v) i l);
    Owned_array.set r i v

let no_grid : grid = [: :]
let pool : grid iarray = [: no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid; no_grid :]

(* {2 Arrays that are asked for} *)

(* How many places the calculation needs: for the areas of the rows, the sums, the numbers of a text and its rows. *)
type sizes = { of_ground : {n : int | 0 <= n}; of_sums : {n : int | 0 <= n}; of_words : {n : int | 0 <= n}; of_rows : {n : int | 0 <= n} }

type space = { ground_room : int iarray; sums_room : int iarray; words_room : int iarray; rows_room : grid }

let[@def] has (z : sizes) (s : space) : bool @ ghost = ghost_ (
  Iarray.length s.ground_room = z.of_ground && Iarray.length s.sums_room = z.of_sums && Iarray.length s.words_room = z.of_words && Iarray.length s.rows_room = z.of_rows)

(* The only step of the program that is not total: it stops when there is no memory. It is given nothing but the sizes. *)
let space (z : sizes) : {s : space | has z s} =
  let empty : int iarray = [: :] in
  let s = { ground_room = Fill.blank z.of_ground 0; sums_room = Fill.blank z.of_sums 0; words_room = Fill.blank z.of_words 0; rows_room = Fill.blank z.of_rows empty } in
  ghost_ (has_def z s); s

(* {2 Rows} *)

module Amount = struct
  open Bigint
  (* The rows of the ids and of all maps, and the numbers in them. *)
  let[@def] rows (j : job) = (of_int j.k + of_int 1) * of_int j.h
  let[@def] numbers (j : job) = rows j * of_int j.d

  let (range @ total) (j : {j : job | header_ok j}) : {u : unit | of_int 1 <= rows j && rows j <= 21_000_000Z && of_int 1 <= numbers j && numbers j <= 21_000_000_000_000Z} =
    header_ok_def j; rows_def j; numbers_def j;
    let k : int = j.k in let h : int = j.h in let d : int = j.d in let r = ghost_ (rows j) in
    (() : {u : unit | of_int h <= (of_int k + of_int 1) * of_int h && (of_int k + of_int 1) * of_int h <= of_int 21 * of_int h});
    (() : {u : unit | r <= r * of_int d && r * of_int d <= r * of_int 1_000_000})
end

let[@def] enough (j : job) (z : sizes) : bool @ ghost = ghost_ (not (header_ok j) || (z.of_ground = j.h && z.of_sums = 4 * j.w))

let (rows_sizes @ total) (j : job) : {z : sizes | enough j z} =
  let ok = header_ok j in
  ghost_ (header_ok_def j);
  let z = if ok then { of_ground = j.h; of_sums = 4 * j.w; of_words = 0; of_rows = 0 } else { of_ground = 0; of_sums = 0; of_words = 0; of_rows = 0 } in
  ghost_ (enough_def j z); z

let (run_in @ total) (j : job) (rows : grid) (z : {z : sizes | enough j z}) (space : {s : space | has z s}) : {r : result | is_result j rows r.sheet r.input} =
  ghost_ (has_def z space; enough_def j z);
  if shape_ok j rows then begin
    let h = j.h in let k = j.k in
    ghost_ (let e = Iarray.length rows in let n = k + 1 in shape_ok_def j rows; header_ok_def j; form_ok_def j.form; Room.ends_def n h 0 e; Amount.range j; Amount.rows_def j; Room.one n h 0 e);
    let ids = Vox_iarray.slice rows 0 h in
    let maps = Owned_array.into_iarray (cut_from rows h k 0 h (Owned_array.of_iarray (Vox_iarray.sub pool 0 k))) in
    let ground = Owned_array.into_iarray (of_list h 0 j.areas (Owned_array.of_iarray space.ground_room)) in
    let fill = (match j.form with Any_table (l, _) -> l | Entry c -> fill_of c) in
    let figures = (match j.form with Any_table (_, l) -> l | Entry c -> figures_of c) in
    let x = { sheds = j.w; rows = h; cols = j.d; ground; ids; maps; fill; figures } in
    let sheet = Area_sheet.answer x space.sums_room in
    ghost_ (table_of_def j.form fill figures; is_input_def j rows x; is_result_def j rows sheet (Some x));
    { sheet; input = ghost_ (Some x) }
  end else begin
    ghost_ (is_result_def j rows None None);
    { sheet = None; input = ghost_ None }
  end

(* {1 A file of 32-bit numbers} *)

(* What to take from a file of so many bytes: rows of a length, or nothing when the file is not as long as the header says. *)
type plan = No_rows | Rows of int * int

let[@def] is_plan (j : job) (bytes : int) (p : plan) =
  if header_ok j && Bigint.of_int bytes = Bigint.mul 4Z (Amount.numbers j)
  then (match p with Rows (n, d) -> Bigint.of_int n = Amount.rows j && d = j.d | No_rows -> false)
  else (match p with No_rows -> true | Rows _ -> false)

let (plan @ total) (j : job) (bytes : int) : {p : plan | is_plan j bytes p} =
  let p = if header_ok j && Bigint.equal (Bigint.of_int bytes) (Bigint.mul 4Z (Amount.numbers j)) then begin
    ghost_ (Amount.range j);
    match Bigint.to_int_opt (Amount.rows j) with Some n -> Rows (n, j.d) | None -> No_rows
  end else No_rows in
  ghost_ (is_plan_def j bytes p); p

(* {1 Rows from a text}  All numbers one after another, [d] for each row. *)

let[@def] rec amount_of (l : Digits.numbers) : Bigint.t = match l with Digits.End | Digits.Wrong -> 0Z | Digits.Number (_, later) -> Bigint.add 1Z (amount_of later)
let[@def] rec ends_wrong (l : Digits.numbers) = match l with Digits.End -> false | Digits.Wrong -> true | Digits.Number (_, later) -> ends_wrong later

let[@def] text_ok (j : job) (l : Digits.numbers) = header_ok j && not (ends_wrong l) && amount_of l = Amount.numbers j

let[@def] is_text_result (j : job) (text : Digits.text) (sheet : sheet option) (input : input option) (words : int iarray) (rows : grid) : bool @ ghost = ghost_ (
  let l = Digits.numbers Digits.Between text in
  if text_ok j l then Digits.are_in words false 0 l && Iarray.length rows <= 21_000_000 && Bigint.of_int (Iarray.length rows) = Amount.rows j
    && Bigint.of_int (Iarray.length words) = Amount.numbers j && cuts words j.d rows 0 0 && is_result j rows sheet input
  else sheet === None && input === None)

let rec (onto_says @ total) (back : int list) (l : Digits.numbers) :
    {u : unit | amount_of (Digits.onto back l) = Bigint.add (Digits.many back) (amount_of l) && ends_wrong (Digits.onto back l) = ends_wrong l} =
  Digits.onto_def back l; Digits.many_def back;
  match back with [] -> () | v :: before -> amount_of_def (Digits.Number (v, l)); ends_wrong_def (Digits.Number (v, l)); onto_says before (Digits.Number (v, l))

type scanned = { seen : Digits.seen; fits : bool; sizes : sizes }

let[@def] is_scanned (j : job) (text : Digits.text) (s : scanned) : bool @ ghost = ghost_ (
  let l = Digits.numbers Digits.Between text in
  Digits.onto s.seen.back (Digits.ending s.seen.wrong) === l && s.seen.count = Digits.many s.seen.back
  && s.fits = text_ok j l && enough j s.sizes
  && (not s.fits || (not s.seen.wrong && Bigint.of_int s.sizes.of_words = s.seen.count && Bigint.of_int s.sizes.of_rows = Amount.rows j && Bigint.of_int s.sizes.of_words = Amount.numbers j)))

let (scan @ total) (j : job) (text : Digits.text) : {s : scanned | is_scanned j text s} =
  let seen = Digits.scan text in
  ghost_ (onto_says seen.back (Digits.ending seen.wrong); Digits.ending_def seen.wrong; amount_of_def Digits.End; amount_of_def Digits.Wrong; ends_wrong_def Digits.End; ends_wrong_def Digits.Wrong;
    text_ok_def j (Digits.numbers Digits.Between text));
  let z = rows_sizes j in
  let fits = header_ok j && not seen.wrong && Bigint.equal seen.count (Amount.numbers j) in
  let sizes = if fits then begin
    ghost_ (Amount.range j);
    match Bigint.to_int_opt seen.count, Bigint.to_int_opt (Amount.rows j) with
    | Some n, Some m -> { of_ground = z.of_ground; of_sums = z.of_sums; of_words = n; of_rows = m }
    | _ -> z
  end else z in
  let s = { seen; fits; sizes } in
  ghost_ (enough_def j z; enough_def j sizes; is_scanned_def j text s); s

type text_result = { found : result; words : int iarray @@ ghost; all_rows : grid @@ ghost }

let (text_in @ total) (j : job) (text : Digits.text) (s : {s : scanned | is_scanned j text s}) (space : {a : space | has s.sizes a}) :
    {r : text_result | is_text_result j text r.found.sheet r.found.input r.words r.all_rows} =
  ghost_ (is_scanned_def j text s; has_def s.sizes space; text_ok_def j (Digits.numbers Digits.Between text));
  if s.fits then begin
    let words = Digits.words text s.seen space.words_room in
    let d = j.d in
    ghost_ (header_ok_def j; Amount.range j; Amount.numbers_def j; let m = Iarray.length space.rows_room in let n = Iarray.length words in Room.ends_def m d 0 n);
    let rows = cut words d space.rows_room in
    let found = run_in j rows s.sizes space in
    ghost_ (is_text_result_def j text found.sheet found.input words rows);
    { found; words = ghost_ words; all_rows = ghost_ rows }
  end else begin
    ghost_ (is_text_result_def j text None None [: :] no_grid);
    { found = { sheet = None; input = ghost_ None }; words = ghost_ [: :]; all_rows = ghost_ no_grid }
  end

(* {1 The two programs}  Each is [space] with a total step before it and one after it. *)

let run (j : job) (rows : grid) : {r : result | is_result j rows r.sheet r.input} =
  let z = rows_sizes j in run_in j rows z (space z)

let run_text (j : job) (text : Digits.text) : {r : text_result | is_text_result j text r.found.sheet r.found.input r.words r.all_rows} =
  let s = scan j text in text_in j text s (space s.sizes)

(* {1 The characters of the answer} *)

(* The area, what is open, the area below and the share of each figure. *)
let[@def] rec four_each (l : column list) (k : int) : int list =
  match l with [] -> [] | o :: later -> item o.area (k - 1) :: item o.opened (k - 1) :: item o.under (k - 1) :: item o.share (k - 1) :: four_each later k

(* The line of a watershed: its number, its area, and four numbers for each figure. *)
let[@def] line (s : sheet) (k : int) : int list = k :: item s.whole (k - 1) :: four_each s.columns k

(* Numbers with a blank between two of them, and a line end. *)
let[@def] rec spelled (l : int list) : Digits.text =
  match l with [] -> [10] | v :: later -> Digits.written (Bigint.of_int v) (match later with [] -> [10] | _ -> 32 :: spelled later)

let rec (four_of @ total) (l : column list) (k : int) : {n : int list | n === four_each l k} =
  ghost_ (four_each_def l k);
  match l with [] -> [] | o :: later -> let rest = four_of later k in get o.area (k - 1) :: get o.opened (k - 1) :: get o.under (k - 1) :: get o.share (k - 1) :: rest

let rec (spell @ total) (l : int list) : {t : Digits.text | t === spelled l} =
  ghost_ (spelled_def l);
  match l with [] -> [10] | v :: later -> (match later with [] -> Digits.write (Bigint.of_int v) [10] | _ -> let rest = spell later in Digits.write (Bigint.of_int v) (32 :: rest))

let (print @ total) (s : sheet) (k : int) : {t : Digits.text | t === spelled (line s k)} =
  ghost_ (line_def s k); let rest = four_of s.columns k in spell (k :: get s.whole (k - 1) :: rest)

(* {2 One piece after another}  [Lines (s, k)] has the lines from the watershed [k] on still to come. *)

type output = Refused | Lines of sheet * int | Done

let[@def] rec app (t : Digits.text) (rest : Digits.text) : Digits.text = match t with [] -> rest | c :: later -> c :: app later rest

let[@def] rec lines_from (s : sheet) (k : int) (w : int) : Digits.text = if k <= w then app (spelled (line s k)) (if k < w then lines_from s (k + 1) w else []) else []
[@@decreases let k : int = k in let w : int = w in if k <= w then Bigint.add (Bigint.sub (Bigint.of_int w) (Bigint.of_int k)) 1Z else 0Z]

(* All the characters that are still to come. *)
let[@def] text_of (o : output) : Digits.text =
  match o with Done -> [] | Refused -> [114; 101; 102; 117; 115; 101; 100; 10] | Lines (s, k) -> lines_from s k (Iarray.length s.whole)

type piece = End | Piece of Digits.text * output

let[@def] is_piece (o : output) (p : piece) : bool @ ghost = ghost_ (match p with End -> text_of o === [] | Piece (t, later) -> text_of o === app t (text_of later))

(* How many pieces are still to come. *)
let[@def] left (o : output) : Bigint.t =
  match o with
  | Done -> 0Z
  | Refused -> 1Z
  | Lines (s, k) -> let n = Iarray.length s.whole in if k <= n then Bigint.add 1Z (Bigint.sub (Bigint.of_int n) (Bigint.of_int k)) else 0Z

(* Behind each piece there are fewer to come, and never fewer than none: so the output ends. *)
let[@def] comes_nearer (o : output) (p : piece) = match p with End -> true | Piece (_, later) -> Bigint.( <= ) 0Z (left later) && Bigint.( < ) (left later) (left o)

let (next @ total) (o : output) : {p : piece | is_piece o p && comes_nearer o p} =
  ghost_ (text_of_def o; text_of_def Done);
  let p = (match o with
    | Done -> End
    | Refused -> Piece ([114; 101; 102; 117; 115; 101; 100; 10], Done)
    | Lines (s, k) ->
      ghost_ (lines_from_def s k (Iarray.length s.whole); text_of_def (Lines (s, k + 1)));
      if k < Iarray.length s.whole then Piece (print s k, Lines (s, k + 1)) else if k = Iarray.length s.whole then Piece (print s k, Done) else End) in
  ghost_ (is_piece_def o p; match o with Refused -> app_def [114; 101; 102; 117; 115; 101; 100; 10] []; app_def [101; 102; 117; 115; 101; 100; 10] []; app_def [102; 117; 115; 101; 100; 10] [];
      app_def [117; 115; 101; 100; 10] []; app_def [115; 101; 100; 10] []; app_def [101; 100; 10] []; app_def [100; 10] []; app_def [10] []; app_def [] [] | _ -> ());
  ghost_ (comes_nearer_def o p; left_def o; left_def Done; match p with Piece (_, later) -> left_def later | End -> ());
  p

let[@def] answer_of (sheet : sheet option) = match sheet with None -> Refused | Some s -> Lines (s, 1)
