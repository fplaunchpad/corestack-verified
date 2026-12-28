(* What the program itself returns, in the words of [plain.ml], [refusal.ml], [characters.ml] and [header_words.ml]. *)
open Values
open Borrow_iarray
open Area_spec
open Tables
open Format
open Program

(* {1 Which row is which} *)

let rec (piece_at @ total) : ('a : immutable_data). (p : 'a iarray) @ immutable total -> (size : size) -> (g : 'a iarray iarray) @ immutable total -> (i : {i : int | 0 <= i}) ->
    (j : {j : int | i <= j && j < Iarray.length g && j <= 21_000_000}) -> (k : {k : int | cuts p size g i k && 0 <= k && k <= 2_000_000_000_000_000_000}) ->
    (e : {e : int | Room.ends (j - i) size k e && 0 <= e && e <= 1_000_000_000_000_000_000}) -> {u : unit | Vox_iarray.at g j === Some (Vox_iarray.slice p e (e + size))} =
  fun p size g i j k e ->
  cuts_def p size g i k; Room.ends_def (j - i) size k e;
  if i = j then () else begin Room.one (j - i) size k e; piece_at p size g (i + 1) j (k + size) e end
[@@decreases let j : int = j in let i : int = i in j - i]

(* Row [r] of the ids is row [r] of all, and row [r] of map [m] is row [(m + 1) * h + r]. *)
let (rows_say @ total) (j : job) (rows : {g : grid | Iarray.length g <= 1_000_000_000_000_000_000 && shape_ok j g}) (x : {x : input | is_input j rows x}) (m : {m : int | 0 <= m && m < j.k}) (r : {r : int | 0 <= r && r < j.h})
    (e : {e : int | Bigint.of_int e = Bigint.add (Bigint.mul (Bigint.of_int (m + 1)) (Bigint.of_int j.h)) (Bigint.of_int r)}) :
    {u : unit | Iarray.length x.ids = j.h && Vox_iarray.at x.ids r === Vox_iarray.at rows r
      && (match Vox_iarray.at x.maps m with Some g -> Iarray.length g = j.h && Vox_iarray.at g r === Vox_iarray.at rows e | None -> false)} =
  let h = j.h in let k = j.k in let n = Iarray.length rows in let start = e - r in
  shape_ok_def j rows; header_ok_def j; is_input_def j rows x; Room.ends_def (k + 1) h 0 n; Room.ends_def m h h start;
  Room.one (k + 1) h 0 n;
  (() : {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.of_int (m + 2)) (Bigint.of_int h)) (Bigint.mul (Bigint.of_int (k + 1)) (Bigint.of_int h))});
  (() : {u : unit | 0 <= start && start + h <= n});
  piece_at rows h x.maps 0 m h start;
  Vox_iarray.slice_length rows 0 h; Vox_iarray.slice_read rows 0 h r; Vox_iarray.slice_length rows start (start + h); Vox_iarray.slice_read rows start (start + h) r

(* {1 The answer} *)

(* The arguments of an entry that are refused. *)
let[@def] bad_choice (c : choice) = match c with Ever_cropped y | Intensity (y, _) -> y < 2017 || y > 2036 | Ever_classes (n, _) -> n < 1 || n > 20 | _ -> false

(* A header that no pixels can go with. *)
let[@def] bad_header (j : job) =
  (match j.form with Entry c -> bad_choice c | Any_table _ -> false) || j.k <= 0 || j.k > 20 || j.w <= 0 || j.w > 1_000_000 || j.h <= 0 || j.h > 1_000_000 || j.d <= 0 || j.d > 1_000_000
  || not (Refusal.size_of j.areas = Bigint.of_int j.h)

let[@def] bad_shape (j : job) (rows : grid) =
  bad_header j || not (Bigint.mul (Bigint.of_int j.h) (Bigint.add (Bigint.of_int j.k) 1Z) = Bigint.of_int (Iarray.length rows))

let rec (long_is @ total) (l : int list) (n : {n : int | 0 <= n}) : {u : unit | is_long l n = (Refusal.size_of l = Bigint.of_int n)} =
  is_long_def l n; Refusal.size_of_def l; match l with [] -> () | _ :: later -> Refusal.counts_up later; if 0 < n then long_is later (n - 1) else ()

let (header_is @ total) (j : job) : {u : unit | header_ok j = not (bad_header j)} =
  header_ok_def j; bad_header_def j; form_ok_def j.form; (if 0 <= j.h then long_is j.areas j.h else ());
  match j.form with Entry c -> bad_choice_def c; choice_ok_def c | Any_table _ -> ()

let (shape_is @ total) (j : job) (rows : grid) : {u : unit | shape_ok j rows = not (bad_shape j rows)} =
  let h = j.h in let k = j.k in header_is j; bad_shape_def j rows; shape_ok_def j rows; bad_header_def j; header_ok_def j; if header_ok j then (let n = k + 1 in Room.ends_def n h 0 (Iarray.length rows)) else ()

(* {2 What goes from the header into the input} *)

(* The numbers of an array from place [i] on. *)
let[@def] rec listed (a : int iarray) (i : int) : int list =
  if 0 <= i && i < Iarray.length a then (match Vox_iarray.at a i with Some v -> v | None -> 0) :: listed a (i + 1) else []
[@@decreases let i : int = i in let n : int = Iarray.length a in if 0 <= i && i < n then n - i else 0]

(* The areas of the rows are all those of the header in their order, and so are the fills and the figures of a table.
   The table of an entry is that of [tables.ml] for its arguments. *)
let[@def] goes_in (j : job) (x : input @ immutable total) : bool @ ghost = ghost_ (
  x.sheds = j.w && x.rows = j.h && x.cols = j.d && Iarray.length x.maps = j.k && listed x.ground 0 === j.areas
  && (match j.form with Any_table (fill, figures) -> x.fill === fill && x.figures === figures | Entry c -> x.fill === fill_of c && x.figures === figures_of c))

let rec (listed_is @ total) (a : int iarray) (i : {i : int | 0 <= i}) (l : {l : int list | holds_list a i l}) : {u : unit | listed a i === l} =
  holds_list_def a i l; listed_def a i; Values.item_def a i; match l with [] -> () | _ :: later -> Vox_iarray.at_get a i; listed_is a (i + 1) later

let (header_goes_in @ total) (j : job) (rows : grid) (x : {x : input | is_input j rows x}) : {u : unit | goes_in j x} =
  is_input_def j rows x; table_of_def j.form x.fill x.figures; listed_is x.ground 0 j.areas; goes_in_def j x

(* Nothing comes only when the header does not fit the rows, or when a number is out of its range. Else there is
   a result for each watershed, and for the watershed [k] it is what the rule says, and what the entry says. *)
let[@def] told (j : job) (rows : grid) (r : result) (why : Refusal.wrong option) (k : int) (look : Refusal.wrong) : bool @ ghost = ghost_ (
  match r.sheet, r.input with
  | None, None -> bad_shape j rows
  | None, Some x -> not (bad_shape j rows) && is_input j rows x && goes_in j x && (match why with Some w -> Refusal.is_wrong x w | None -> false)
  | Some _, None -> false
  | Some s, Some x ->
    not (bad_shape j rows) && is_input j rows x && goes_in j x && not (Refusal.is_wrong x look) && Iarray.length s.whole = j.w
    && (k < 1 || j.w < k || (Plain.whole_tells x k s.whole && Plain.rule_tells_all x k x.figures s.columns
        && (match j.form with Entry c -> Plain.tell_all x k (Plain.lines c) s.columns | Any_table _ -> true))))

let (tell @ total) (j : job) (rows : grid) (r : {r : result | is_result j rows r.sheet r.input}) (k : int) (look : Refusal.wrong) :
    {why : Refusal.wrong option | told j rows r why k look} @ ghost = ghost_ (
  is_result_def j rows r.sheet r.input; shape_is j rows;
  let why = (match r.sheet, r.input with
    | None, Some x -> is_answer_def x r.sheet; Some (Refusal.what_is_wrong x)
    | _ -> None) in
  told_def j rows r why k look; (match r.input with Some x -> header_goes_in j rows x | None -> ());
  (match r.sheet, r.input with
    | Some s, Some x ->
      is_answer_def x r.sheet; accepted_def x; table_ok_def x; is_sheet_def x s; is_input_def j rows x; Refusal.nothing_wrong x look;
      if 1 <= k && k <= j.w then begin
        Says.whole_says x s k; Says.figures_say x 200 x.figures s.columns k;
        table_of_def j.form x.fill x.figures;
        match j.form with
        | Entry c -> Entries.entry_ok_def x c; Entries.entry_tells x c s.columns k
        | Any_table _ -> ()
      end else ()
    | _ -> ());
  why)

type told_result = { found : result; why : Refusal.wrong option @@ ghost }

(* The program for rows, with all of this for its own result, any watershed and any place to look for something wrong. *)
let run_told (j : job) (rows : grid) (k : int) (look : Refusal.wrong) :
    {t : told_result | is_result j rows t.found.sheet t.found.input && told j rows t.found t.why k look} =
  let r = run j rows in
  { found = r; why = tell j rows r k look }

(* {1 A text of pixels} *)

open Characters

(* The number at place [i] of a list, from 0 on. *)
let[@def] rec nth (l : int list) (i : int) : int option = match l with [] -> None | v :: later -> if i = 0 then Some v else nth later (i - 1)

let rec (said_sums @ total) (l : Digits.text list) :
    {u : unit | ends_wrong (said l) = some_bad l && (some_bad l || amount_of (said l) = Refusal.size_of (values l))} =
  let s = said l in
  said_def l; some_bad_def l; values_def l; ends_wrong_def s; amount_of_def s; Refusal.size_of_def (values l);
  match l with [] -> () | w :: later -> number_def []; said_sums later

let rec (said_places @ total) (l : Digits.text list) (a : int iarray) (from : int) (i : {i : int | from <= i && Digits.are_in a false from (said l) && i < Iarray.length a}) : {u : unit | nth (values l) (i - from) === Some (item a i)} =
  said_def l; values_def l; Digits.are_in_def a false from (said l); number_def [];
  match l with
  | [] -> ()
  | w :: later ->
    match w with
    | [] -> said_places later a from i
    | _ -> (match number w with None -> () | Some _ -> nth_def (values l) (i - from); if i = from then () else said_places later a (from + 1) i)

let (text_is @ total) (t : Digits.text) : {u : unit | Digits.numbers Digits.Between t === said (cut t)} = said_is Digits.Between t

(* The text is refused before the pixels are looked at when the header is bad, when one of its words is no number, or
   when it does not have a number for each pixel of the ids and of each map. All numbers are counted together. *)
let[@def] bad_text (j : job) (text : Digits.text) =
  bad_header j || some_bad (cut text)
  || not (Refusal.size_of (values (cut text)) = Bigint.mul (Bigint.of_int j.d) (Bigint.mul (Bigint.of_int j.h) (Bigint.add 1Z (Bigint.of_int j.k))))

let (text_ok_is @ total) (j : job) (text : Digits.text) : {u : unit | text_ok j (Digits.numbers Digits.Between text) = not (bad_text j text)} =
  text_is text; said_sums (cut text); text_ok_def j (said (cut text)); bad_text_def j text; header_is j; Amount.numbers_def j; Amount.rows_def j

let[@def] text_told (j : job) (text : Digits.text) (r : text_result) (why : Refusal.wrong option) (k : int) (look : Refusal.wrong) : bool @ ghost = ghost_ (
  if bad_text j text then r.found.sheet === None && r.found.input === None else not (bad_shape j r.all_rows) && told j r.all_rows r.found why k look)

let (tell_text @ total) (j : job) (text : Digits.text) (r : {r : text_result | is_text_result j text r.found.sheet r.found.input r.words r.all_rows}) (k : int) (look : Refusal.wrong) :
    {why : Refusal.wrong option | text_told j text r why k look} @ ghost = ghost_ (
  let l = Digits.numbers Digits.Between text in
  is_text_result_def j text r.found.sheet r.found.input r.words r.all_rows; text_ok_is j text; text_ok_def j l;
  if text_ok j l then begin
    let why = tell j r.all_rows r.found k look in
    let h = j.h in let n = j.k + 1 in
    shape_is j r.all_rows; shape_ok_def j r.all_rows; header_ok_def j; Amount.rows_def j; Room.ends_def n h 0 (Iarray.length r.all_rows);
    text_told_def j text r why k look; why
  end else begin text_told_def j text r None k look; None end)

(* Row [r] has the numbers [r * d] to [r * d + d - 1] of the text. *)
let (number_says @ total) (j : job) (text : Digits.text) (r : {r : text_result | is_text_result j text r.found.sheet r.found.input r.words r.all_rows && not (bad_text j text)})
    (row : {i : int | 0 <= i && i < Iarray.length r.all_rows}) (c : {c : int | 0 <= c && c < j.d}) (e : {e : int | Bigint.of_int e = Bigint.add (Bigint.mul (Bigint.of_int row) (Bigint.of_int j.d)) (Bigint.of_int c)}) :
    {u : unit | match Vox_iarray.at r.all_rows row with Some a -> Iarray.length a = j.d && Vox_iarray.at a c === nth (values (cut text)) e | None -> false} =
  ghost_ (let d = j.d in let n = Iarray.length r.words in let start = e - c in let rows = r.all_rows in let m = Iarray.length rows in
  is_text_result_def j text r.found.sheet r.found.input r.words r.all_rows; text_ok_is j text; text_ok_def j (Digits.numbers Digits.Between text); header_ok_def j; Amount.range j; Amount.numbers_def j; Amount.rows_def j;
  (() : {u : unit | Bigint.of_int n = Bigint.mul (Bigint.of_int m) (Bigint.of_int d)});
  (() : {u : unit | Bigint.( <= ) 0Z (Bigint.mul (Bigint.of_int row) (Bigint.of_int d)) && Bigint.( <= ) (Bigint.mul (Bigint.of_int (row + 1)) (Bigint.of_int d)) (Bigint.mul (Bigint.of_int m) (Bigint.of_int d))});
  (() : {u : unit | 0 <= start && start + d <= n});
  Room.ends_def row d 0 start; piece_at r.words d rows 0 row 0 start;
  Vox_iarray.slice_length r.words start (start + d); Vox_iarray.slice_read r.words start (start + d) c;
  text_is text; said_places (cut text) r.words 0 e; item_def r.words e; Vox_iarray.at_get r.words e)

(* A number within the 63 bits of [int] is read as itself, and any other as the end of [int] on its side. *)
let (beyond @ total) (negative : bool) (size : Bigint.t) :
    {u : unit | let v = if negative then Bigint.neg size else size in let read = Digits.Size.nearest negative size in
      if Bigint.( >= ) v 4_611_686_018_427_387_904Z then read = 4_611_686_018_427_387_903
      else if Bigint.( < ) v (-4_611_686_018_427_387_904Z) then read = -4_611_686_018_427_387_904
      else Bigint.of_int read = v} = Digits.Size.nearest_def negative size

type told_text = { text_found : text_result; reason : Refusal.wrong option @@ ghost }

(* The program for a text, with all of this for its own result. *)
let run_text_told (j : job) (text : Digits.text) (k : int) (look : Refusal.wrong) :
    {t : told_text | is_text_result j text t.text_found.found.sheet t.text_found.found.input t.text_found.words t.text_found.all_rows && text_told j text t.text_found t.reason k look} =
  let r = run_text j text in
  { text_found = r; reason = tell_text j text r k look }

(* {1 A text of a header} *)

let rec (all_numbers @ total) (l : Digits.text list) (n : words) (wrong : bool) (same : {u : unit | as_numbers n wrong === said l}) : {u : unit | wrong = some_bad l && (wrong || n === values l)} =
  said_def l; some_bad_def l; values_def l; as_numbers_def n wrong; number_def [];
  match l with
  | [] -> ()
  | w :: later -> (match w with [] -> all_numbers later n wrong () | _ -> (match n with [] -> () | _ :: rest -> (match number w with None -> () | Some _ -> all_numbers later rest wrong ())))

(* A header with a word that is no number gives nothing. Any other gives the table and grid whose numbers it has, and
   nothing only when it has the numbers of none, such as [i]. *)
let (header_told @ total) (text : Digits.text) (h : {h : header | is_header text h.numbers h.wrong h.job}) (i : {i : job | Format_laws.fine_form i.form}) :
    {u : unit | (match h.job with Read j -> not (some_bad (cut text)) && values (cut text) === Header_words.header_words j | Unread -> true)
      && (some_bad (cut text) || not (values (cut text) === Header_words.header_words i) || h.job === Read i)} =
  ghost_ (is_header_def text h.numbers h.wrong h.job; text_is text; all_numbers (cut text) h.numbers h.wrong ();
  Format_laws.job_was h.numbers; Format_laws.job_back i; Header_words.job_is i; match h.job with Read j -> Header_words.job_is j | Unread -> ())

(* {1 A file of 32-bit numbers} *)

(* Its rows are taken only when it has four bytes for each number, and no byte more or less. *)
let (plan_told @ total) (j : job) (bytes : int) (p : {p : plan | is_plan j bytes p}) :
    {u : unit | let pixels = Bigint.mul (Bigint.of_int j.h) (Bigint.of_int j.d) in let maps = Bigint.of_int j.k in
      let right = Bigint.add (Bigint.mul 4Z pixels) (Bigint.mul 4Z (Bigint.mul maps pixels)) in
      match p with
      | No_rows -> bad_header j || not (Bigint.of_int bytes = right)
      | Rows (n, d) -> not (bad_header j) && Bigint.of_int bytes = right && d = j.d && Bigint.of_int n = Bigint.add (Bigint.of_int j.h) (Bigint.mul maps (Bigint.of_int j.h))} =
  is_plan_def j bytes p; header_is j; Amount.numbers_def j; Amount.rows_def j

(* {1 The characters of the answer} *)

let[@def] rec figure_at (l : column list) (i : int) : column option = match l with [] -> None | o :: later -> if i = 0 then Some o else figure_at later (i - 1)

let rec (four_at @ total) (l : column list) (k : int) (i : {i : int | 0 <= i && i <= 1_000}) :
    {u : unit | match figure_at l i with
      | None -> nth (four_each l k) (4 * i) === None
      | Some o -> nth (four_each l k) (4 * i) === Some (Values.item o.area (k - 1)) && nth (four_each l k) (4 * i + 1) === Some (Values.item o.opened (k - 1))
        && nth (four_each l k) (4 * i + 2) === Some (Values.item o.under (k - 1)) && nth (four_each l k) (4 * i + 3) === Some (Values.item o.share (k - 1))} =
  let f = four_each l k in
  figure_at_def l i; four_each_def l k; nth_def f (4 * i);
  match l with
  | [] -> ()
  | o :: later ->
    let rest = four_each later k in
    let d = Values.item o.share (k - 1) :: rest in let c = Values.item o.under (k - 1) :: d in let b = Values.item o.opened (k - 1) :: c in
    nth_def f (4 * i + 0); nth_def b (4 * i + -1); nth_def c (4 * i + -2); nth_def d (4 * i + -3);
    nth_def f (4 * i + 1); nth_def b (4 * i + 0); nth_def c (4 * i + -1); nth_def d (4 * i + -2);
    nth_def f (4 * i + 2); nth_def b (4 * i + 1); nth_def c (4 * i + 0); nth_def d (4 * i + -1);
    nth_def f (4 * i + 3); nth_def b (4 * i + 2); nth_def c (4 * i + 1); nth_def d (4 * i + 0);
    if i = 0 then () else four_at later k (i - 1)
[@@decreases let i : int = i in i]

(* A line has the watershed, its area, and then the area, what is open, the area below and the share of figure [i]. *)
let (line_says @ total) (s : sheet) (k : int) (i : {i : int | 0 <= i && i < 1_000}) :
    {u : unit | nth (line s k) 0 === Some k && nth (line s k) 1 === Some (Values.item s.whole (k - 1))
      && (match figure_at s.columns i with
          | None -> true
          | Some o -> nth (line s k) (4 * i + 2) === Some (Values.item o.area (k - 1)) && nth (line s k) (4 * i + 3) === Some (Values.item o.opened (k - 1))
            && nth (line s k) (4 * i + 4) === Some (Values.item o.under (k - 1)) && nth (line s k) (4 * i + 5) === Some (Values.item o.share (k - 1)))} =
  let l = line s k in let after = four_each s.columns k in let b = Values.item s.whole (k - 1) :: after in
  line_def s k; nth_def l 0; nth_def l 1; nth_def b 0;
  nth_def l (4 * i + 2); nth_def b (4 * i + 1); nth_def l (4 * i + 3); nth_def b (4 * i + 2); nth_def l (4 * i + 4); nth_def b (4 * i + 3); nth_def l (4 * i + 5); nth_def b (4 * i + 4);
  four_at s.columns k i

let rec (app_twice @ total) (a : Digits.text) (b : Digits.text) (c : Digits.text) : {u : unit | app (app a b) c === app a (app b c)} =
  app_def a b; app_def (app a b) c; app_def a (app b c); match a with [] -> () | _ :: later -> app_twice later b c

let rec (digits_then @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : Digits.text) : {u : unit | Digits.digits v rest === app (Digits.digits v []) rest} =
  let last = Bigint.modulo v 10Z in let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  Digits.digits_def v rest; Digits.digits_def v []; app_def [c] rest; app_def [] rest;
  if Bigint.( < ) v 10Z then () else begin let u = Bigint.div v 10Z in digits_then u (c :: rest); digits_then u [c]; app_twice (Digits.digits u []) [c] rest end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

(* The characters of one number. *)
let[@def] shown (v : int) : Digits.text = Digits.written (Bigint.of_int v) []

let (written_then @ total) (v : int) (rest : Digits.text) : {u : unit | Digits.written (Bigint.of_int v) rest === app (shown v) rest} =
  let b = Bigint.of_int v in
  shown_def v; Digits.written_def b rest; Digits.written_def b [];
  if v < 0 then begin digits_then (Bigint.neg b) rest; app_def (45 :: Digits.digits (Bigint.neg b) []) rest end else digits_then b rest

(* One blank (32) before each number but the first, and nothing else between them. *)
let[@def] rec with_blanks (l : int list) : Digits.text = match l with [] -> [] | v :: later -> 32 :: app (shown v) (with_blanks later)

(* Behind the numbers there is one line feed (10). *)
let[@def] shown_line (l : int list) : Digits.text = match l with [] -> [10] | v :: later -> app (shown v) (app (with_blanks later) [10])

let rec (spelled_is @ total) (l : int list) : {u : unit | spelled l === shown_line l} =
  spelled_def l; shown_line_def l;
  match l with
  | [] -> ()
  | v :: later ->
    with_blanks_def later;
    match later with
    | [] -> written_then v [10]; app_def [] [10]
    | w :: rest ->
      spelled_is later; shown_line_def later; written_then v (32 :: spelled later);
      app_def (32 :: app (shown w) (with_blanks rest)) [10]; app_twice (shown w) (with_blanks rest) [10]

(* What is still to come: the line of the watershed [k] and then those after it. At the start that is all lines from
   the first watershed on, or the word refused and a line feed; behind the last line there is nothing. *)
let (output_says @ total) (sheet : sheet option) (k : int) :
    {u : unit | match sheet with
      | None -> text_of (answer_of sheet) === [114; 101; 102; 117; 115; 101; 100; 10]
      | Some s ->
        let last = Iarray.length s.whole in
        text_of (answer_of sheet) === text_of (Lines (s, 1))
        && (k < 1 || last < k || text_of (Lines (s, k)) === app (shown_line (line s k)) (if k = last then [] else text_of (Lines (s, k + 1))))} =
  answer_of_def sheet; text_of_def Refused;
  match sheet with
  | None -> ()
  | Some s ->
    let last = Iarray.length s.whole in
    if k < 1 || last < k then () else begin text_of_def (Lines (s, k)); lines_from_def s k last; spelled_is (line s k); if k < last then text_of_def (Lines (s, k + 1)) else () end

(* {1 The steps end}  Only a total step can be called in a total function. These two call every step but [space]. *)

let (steps_of_rows @ total) (header_text : Digits.text) (j : job) (bytes : int) (rows : grid) (o : output) (space : {s : space | has (rows_sizes j) s}) : header * plan * output * piece =
  header header_text, plan j bytes, answer_of (run_in j rows (rows_sizes j) space).sheet, next o

let (steps_of_text @ total) (j : job) (text : Digits.text) (s : {s : scanned | is_scanned j text s}) (space : {a : space | has s.sizes a}) : scanned * output =
  scan j text, answer_of (text_in j text s space).found.sheet
