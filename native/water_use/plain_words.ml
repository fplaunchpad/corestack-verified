(* Which number of the text is which input, a second time: by walking over the lengths. [Format] asks where a row
   ends and gets -1 when it does not. Here it is said when all of it is there, and then where each number stands. *)
open Values
open Spelled
open Water_spec
open Format
open Program
open Plain_input

(* {1 Where things begin} *)

(* Row [r] of the rows that begin at [k]. Each has its length and then its numbers. *)
let[@def] rec row_begins (w : words @ immutable total) (k : int) (r : int) =
  if r <= 0 then k else row_begins w k (r - 1) + 1 + item w (row_begins w k (r - 1))
[@@decreases let r : int = r in if 0 < r then r else 0]

(* The first [r] rows are there: no length is below 0, and none leads beyond the last number. *)
let[@def] rec rows_there (w : words @ immutable total) (k : int) (r : int) =
  if r <= 0 then 0 <= k && k <= Iarray.length w
  else rows_there w k (r - 1) && row_begins w k (r - 1) < Iarray.length w && 0 <= item w (row_begins w k (r - 1))
    && item w (row_begins w k (r - 1)) < Iarray.length w - row_begins w k (r - 1)
[@@decreases let r : int = r in if 0 < r then r else 0]

(* A year is 8 rows and the class. *)
let[@def] year_there (w : words @ immutable total) (k : int) = rows_there w k 8 && row_begins w k 8 < Iarray.length w

let[@def] rec year_begins (w : words @ immutable total) (k : int) (j : int) = if j <= 0 then k else year_begins w (row_begins w k 8 + 1) (j - 1)
[@@decreases let j : int = j in if 0 < j then j else 0]

let[@def] rec years_there (w : words @ immutable total) (k : int) (n : int) =
  if n <= 0 then 0 <= k && k <= Iarray.length w else year_there w k && years_there w (row_begins w k 8 + 1) (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A pixel: 9 numbers, the season with its length, the number of years, and the years. *)
let[@def] years_word (w : words @ immutable total) (k : int) = k + 10 + item w (k + 9)

let[@def] pixel_there (w : words @ immutable total) (k : int) =
  0 <= k && k < Iarray.length w && 10 < Iarray.length w - k && 0 <= item w (k + 9) && item w (k + 9) < Iarray.length w - k - 10
  && 0 <= item w (years_word w k) && years_there w (years_word w k + 1) (item w (years_word w k))

let[@def] pixel_after (w : words @ immutable total) (k : int) = year_begins w (years_word w k + 1) (item w (years_word w k))

(* The place after [n] pixels. *)
let[@def] rec pixel_begins (w : words @ immutable total) (k : int) (n : int) = if n <= 0 then k else pixel_begins w (pixel_after w k) (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 These are the places of [Format]} *)

type at = {k : int | 0 <= k}

(* The end of the rows of a year, one after another. *)
let[@def] rec chain (w : words @ immutable total) (k : int) (r : int) = if r <= 0 then k else row_end w (chain w k (r - 1))
[@@decreases let r : int = r in if 0 < r then r else 0]

let rec (chain_says @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) (r : {r : int | 0 <= r}) :
    {u : unit | chain w k r = (if rows_there w k r then row_begins w k r else -1) && (not (rows_there w k r) || (k <= row_begins w k r && row_begins w k r <= Iarray.length w))} =
  ghost_ (chain_def w k r; rows_there_def w k r; row_begins_def w k r;
    if 0 < r then begin chain_says w k (r - 1); row_ends_at w (chain w k (r - 1)) end; ())
[@@decreases let r : int = r in r]

let (year_ends @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) :
    {u : unit | year_end w k = (if year_there w k then row_begins w k 8 + 1 else -1) && (not (year_there w k) || k <= row_begins w k 8)} =
  ghost_ (year_end_def w k; year_there_def w k; chain_says w k 8;
    let c (r : {r : int | 1 <= r && r <= 8}) : {u : unit | chain w k r = row_end w (chain w k (r - 1))} = chain_def w k r in
    chain_def w k 0; c 1; c 2; c 3; c 4; c 5; c 6; c 7; c 8)

let rec (years_ends @ total) (w : words) (n : {n : int | 0 <= n}) (k : {k : int | 0 <= k && k <= Iarray.length w}) :
    {u : unit | years_end w n k = (if years_there w k n then year_begins w k n else -1) && (not (years_there w k n) || (k <= year_begins w k n && year_begins w k n <= Iarray.length w))} =
  ghost_ (years_end_def w n k; years_there_def w k n; year_begins_def w k n; year_ends w k;
    if 0 < n && year_there w k then begin year_there_def w k; years_ends w (n - 1) (row_begins w k 8 + 1) end; ())
[@@decreases let n : int = n in n]

(* A pixel is read when all of it is there, and only then. *)
let (pixel_ends @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) :
    {u : unit | input_end w k = (if pixel_there w k then pixel_after w k else -1) && (not (pixel_there w k) || (k < pixel_after w k && pixel_after w k <= Iarray.length w))} =
  ghost_ (input_end_def w k; pixel_there_def w k; pixel_after_def w k; years_word_def w k; row_ends_at w (k + 9);
    if 10 < Iarray.length w - k && 0 <= item w (k + 9) && item w (k + 9) < Iarray.length w - k - 10 then begin
      let s = k + 10 + item w (k + 9) in if 0 <= item w s then years_ends w (item w s) (s + 1) end; ())

(* {1 What stands there} *)

(* Number [m] of row [r], its length, and the class, of a year that begins at [k]. *)
let[@def] year_stands (w : words @ immutable total) (k : int) (y : year) (r : int) (m : int) =
  let p = row_begins w k r in
  item w p = Iarray.length (row_of_year y r) && (m < 0 || Iarray.length (row_of_year y r) <= m || item w (p + 1 + m) = item (row_of_year y r) m)
  && item w (row_begins w k 8) = y.kind

let (year_stands_law @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w && year_there w k}) (y : {y : year | spells_year w k y}) (r : rownum) (m : int) : {u : unit | year_stands w k y r m} =
  ghost_ (spells_year_def w k y; year_stands_def w k y r m; year_there_def w k; row_of_year_def y r;
    let rec (below @ total) (r : {r : int | 0 <= r && r <= 8}) (n : {n : int | r <= n && n <= 8 && rows_there w k n}) : {u : unit | rows_there w k r} =
      rows_there_def w k n; if r = n then () else below r (n - 1)
    [@@decreases let n : int = n in n] in
    let c (r : {r : int | 0 <= r && r <= 8}) : {u : unit | chain w k r = row_begins w k r && 0 <= chain w k r && (r = 0 || chain w k r = row_end w (chain w k (r - 1)))} =
      below r 8; chain_def w k r; chain_says w k r in
    chain_def w k 0; c 0; c 1; c 2; c 3; c 4; c 5; c 6; c 7; c 8;
    let p = row_begins w k r in let a = row_of_year y r in
    c (r + 1);
    let _ : {u : unit | row_is w p a && 0 <= row_end w p} = () in
    row_is_def w p a;
    if 0 <= m && m < Iarray.length a then row_at w p a m; ())

(* Year [j] is spelled where it begins, and there are as many as the word before the first says. *)
let rec (years_stand @ total) (w : words) (n : {n : int | 0 <= n}) (k : {k : int | 0 <= k && k <= Iarray.length w && years_there w k n}) (l : {l : year list | spell_years w n k l}) (j : {j : int | 0 <= j}) :
    {u : unit | match nth_year l j with
      | Some y -> j < n && spells_year w (year_begins w k j) y && year_there w (year_begins w k j) && 0 <= year_begins w k j && year_begins w k j <= Iarray.length w
      | None -> n <= j} =
  ghost_ (spell_years_def w n k l; nth_year_def l j; year_begins_def w k j; years_there_def w k n; year_ends w k;
    match l with [] -> () | _ :: later -> if j = 0 then () else begin year_there_def w k; years_stand w (n - 1) (row_begins w k 8 + 1) later (j - 1) end)
[@@decreases let n : int = n in n]

let[@def] rec nth_number (l : int list) (j : int) : int option = match l with [] -> None | m :: later -> if j = 0 then Some m else nth_number later (j - 1)

let rec (season_stands @ total) (w : words) (k : int) (e : {e : int | k <= e && e <= Iarray.length w && 0 <= k}) (l : {l : int list | are_words w k e l}) (j : {j : int | 0 <= j && j <= 1_000_000_000_000_000}) :
    {u : unit | match nth_number l j with Some m -> j < e - k && m = item w (k + j) | None -> e - k <= j} =
  ghost_ (are_words_def w k e l; nth_number_def l j;
    match l with [] -> () | _ :: later -> if j = 0 then () else season_stands w (k + 1) e later (j - 1))

(* The input that is read from the words at [k]: the nine numbers in this order, number [j] of the season,
   and of year [n] number [m] of row [r]. *)
let[@def] input_stands (w : words @ immutable total) (k : int) (i : input) (j : int) (n : int) (r : int) (m : int) =
  let a = i.given in let q = years_word w k in
  i.first = item w k && a.again = item w (k + 1) && a.plain = item w (k + 2) && a.months = item w (k + 3) && a.least = item w (k + 4)
  && a.limit = item w (k + 5) && a.dry = item w (k + 6) && a.need = item w (k + 7) && a.blank = item w (k + 8)
  && (match nth_number a.season j with Some c -> j < item w (k + 9) && c = item w (k + 10 + j) | None -> item w (k + 9) <= j)
  && (match nth_year i.years n with Some y -> n < item w q && year_stands w (year_begins w (q + 1) n) y r m | None -> item w q <= n)

type count = {n : int | 0 <= n && n <= 1_000_000_000_000_000}

let (input_law @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w && pixel_there w k}) (i : {i : input | is_input w k i}) (j : count) (n : count) (r : rownum) (m : int) :
    {u : unit | input_stands w k i j n r m} =
  ghost_ (is_input_def w k i; input_stands_def w k i j n r m; pixel_there_def w k; years_word_def w k; row_ends_at w (k + 9);
    let q = years_word w k in
    season_stands w (k + 10) q i.given.season j; years_stand w (item w q) (q + 1) i.years n;
    match nth_year i.years n with Some y -> year_stands_law w (year_begins w (q + 1) n) y r m; () | None -> ())

(* {1 All pixels} *)

let[@def] rec nth_case (l : case list) (c : int) : case option = match l with [] -> None | x :: later -> if c = 0 then Some x else nth_case later (c - 1)

let[@def] none (x : case option) = match x with None -> true | Some _ -> false

(* The pixels that begin at [k]. Number [c] begins where the ones before it end. The first that has no answer would
   begin at [stop]. *)
let[@def] case_stands (w : words @ immutable total) (k : int) (cases : case list) (stop : int) (c : int) =
  match nth_case cases c with
  | Some x -> let p = pixel_begins w k c in 0 <= p && p < stop && pixel_there w p && is_input w p x.input && is_answer x.input x.answer
  | None -> (0 < c && none (nth_case cases (c - 1))) || pixel_begins w k c = stop

(* And there the text ends, or the words are no pixel. *)
let[@def] stops_right (w : words @ immutable total) (stop : int) = stop = Iarray.length w || (0 <= stop && stop < Iarray.length w && not (pixel_there w stop))

let rec (cases_law @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) (cases : case list) (stop : {s : int | outcome w k cases s}) (c : count) :
    {u : unit | case_stands w k cases stop c && stops_right w stop && k <= stop && (match cases with [] -> true | _ -> k < stop)} =
  ghost_ (outcome_def w k cases stop; case_stands_def w k cases stop c; nth_case_def cases c; nth_case_def cases (c - 1); pixel_begins_def w k c; stops_right_def w stop;
    match cases with
    | [] -> none_def (nth_case cases (c - 1)); if k < Iarray.length w then pixel_ends w k; ()
    | x :: later -> 
      none_def (nth_case cases (c - 1)); pixel_ends w k; cases_law w x.next later stop (if c = 0 then 0 else c - 1); case_stands_def w x.next later stop (c - 1);
      nth_case_def later (c - 2))
