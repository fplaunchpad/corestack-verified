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

(* The number of maps, the size of the grid and the number of rows fit together. Each row has its length checked later. *)
let[@def] shape_ok (j : job) (rows : grid) = 1 <= j.k && j.k <= 20 && 1 <= j.h && j.h <= 1_000_000 && Room.ends (j.k + 1) j.h 0 (Iarray.length rows)

let[@def] is_input (j : job) (rows : grid) (x : input) : bool @ ghost = ghost_ (
  x.sheds = j.w && x.rows = j.h && x.cols = j.d && holds_list x.ground 0 j.areas && table_of j.form x.fill x.figures
  && Iarray.length x.maps = j.k && x.ids === Vox_iarray.slice rows 0 j.h && cuts rows j.h x.maps 0 j.h)

type result = { sheet : sheet option; input : input option @@ ghost }

let[@def] is_result (j : job) (rows : grid) (sheet : sheet option) (input : input option) : bool @ ghost = ghost_ (
  match input with
  | None -> sheet === None && not (form_ok j.form && shape_ok j rows)
  | Some x -> form_ok j.form && shape_ok j rows && is_input j rows x && is_answer x sheet)

(* {1 The answer to a header and rows} *)

let[@def] rec is_long (l : int list) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && is_long later (n - 1)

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

(* [ground] and [sums] give arrays of the right length. *)
let (run_in @ total) (j : job) (rows : {g : grid | Iarray.length g <= 2_000_000_000_000_000_000}) (ground : {a : int iarray | is_long j.areas (Iarray.length a)})
    (sums : {a : int iarray | j.w < 1 || 1_000_000 < j.w || Iarray.length a = 4 * j.w}) : {r : result | is_result j rows r.sheet r.input} =
  if form_ok j.form && shape_ok j rows then begin
    let h = j.h in let k = j.k in
    ghost_ (let e = Iarray.length rows in let n = k + 1 in shape_ok_def j rows; form_ok_def j.form; Room.ends_def n h 0 e; Room.one n h 0 e);
    let ids = Vox_iarray.slice rows 0 h in
    let maps = Owned_array.into_iarray (cut_from rows h k 0 h (Owned_array.of_iarray (Vox_iarray.sub pool 0 j.k))) in
    let ground = Owned_array.into_iarray (of_list (Iarray.length ground) 0 j.areas (Owned_array.of_iarray ground)) in
    let fill = (match j.form with Any_table (l, _) -> l | Entry c -> fill_of c) in
    let figures = (match j.form with Any_table (_, l) -> l | Entry c -> figures_of c) in
    let x = { sheds = j.w; rows = j.h; cols = j.d; ground; ids; maps; fill; figures } in
    let sheet = Area_sheet.answer x sums in
    ghost_ (table_of_def j.form fill figures; is_input_def j rows x; is_result_def j rows sheet (Some x);
      (() : {u : unit | table_of j.form fill figures});
      (() : {u : unit | holds_list ground 0 j.areas});
      (() : {u : unit | cuts rows h maps 0 h});
      (() : {u : unit | is_input j rows x});
      (() : {u : unit | is_answer x sheet}));
    { sheet; input = ghost_ (Some x) }
  end else begin
    ghost_ (is_result_def j rows None None);
    { sheet = None; input = ghost_ None }
  end

(* {1 Rows from a text}  All numbers one after another, [d] for each row. *)

type text_result = { found : result; not_number : bool; words : int iarray @@ ghost; all_rows : grid @@ ghost }

let[@def] is_text_result (j : job) (text : Digits.text) (wrong : bool) (sheet : sheet option) (input : input option) (words : int iarray) (rows : grid) : bool @ ghost = ghost_ (
  Digits.are_in words wrong 0 (Digits.numbers Digits.Between text)
  && (if not wrong && 1 <= j.d && j.d <= 1_000_000 && Bigint.modulo (Bigint.of_int (Iarray.length words)) (Bigint.of_int j.d) = 0Z
      then Room.ends (Iarray.length rows) j.d 0 (Iarray.length words) && cuts words j.d rows 0 0 && is_result j rows sheet input
      else sheet === None))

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

(* {1 With arrays from the system}  Not proved to return: [Fill.blank] stops the program when there is no memory. *)

(* The length of a list, or -1 for one that is too long to have an [int]. *)
let rec (length_of @ total) (l : int list) : {n : int | n = -1 || (0 <= n && is_long l n)} =
  match l with
  | [] -> ghost_ (is_long_def l 0); 0
  | _ :: later -> let n = length_of later in if 0 <= n && n < 4_611_686_018_427_387_903 then begin ghost_ (is_long_def l (n + 1)); n + 1 end else -1

let run (j : job) (rows : grid) : {r : result | is_result j rows r.sheet r.input} =
  let n = length_of j.areas in
  if n < 0 || 2_000_000_000_000_000_000 < Iarray.length rows then raise Out_of_memory
  else run_in j rows (Fill.blank n 0) (Fill.blank (if 1 <= j.w && j.w <= 1_000_000 then 4 * j.w else 0) 0)

let run_text (j : job) (text : Digits.text) : {r : text_result | is_text_result j text r.not_number r.found.sheet r.found.input r.words r.all_rows} =
  let s = Digits.scan text in
  match Bigint.to_int_opt s.count with
  | Some n when 0 <= n && n <= 1_000_000_000_000_000_000 ->
    let words = Digits.words text s (Fill.blank n 0) in
    let d = j.d in
    if not s.wrong && 1 <= d && d <= 1_000_000 && Bigint.equal (Bigint.modulo (Bigint.of_int n) (Bigint.of_int d)) 0Z then begin
      let m = Int.Refined.div n d in
      ghost_ (Room.ends_def m d 0 n);
      let empty : int iarray = [: :] in
      let rows = cut words d (Fill.blank m empty) in
      let found = run j rows in
      ghost_ (is_text_result_def j text s.wrong found.sheet found.input words rows);
      { found; not_number = s.wrong; words = ghost_ words; all_rows = ghost_ rows }
    end else begin
      ghost_ (is_text_result_def j text s.wrong None None words no_grid);
      { found = { sheet = None; input = ghost_ None }; not_number = s.wrong; words = ghost_ words; all_rows = ghost_ no_grid }
    end
  | _ -> raise Out_of_memory
