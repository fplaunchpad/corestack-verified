(* The whole program, from the characters that are read to the names and numbers that are written. *)
open Values
open Spelled
open Water_spec
open Format

(* {1 The contract} *)

(* What was found for one pixel. The words of the next begin at [next]. *)
type case = { input : input; answer : answer option; next : int }

(* The words from place [k] on are these inputs, one after another, each with its right answer. At [stop]
   the words end, or the ones from there on are no input. *)
let[@def] rec outcome (w : words @ immutable total) (k : int) (cases : case list) (stop : int) =
  match cases with
  | [] -> stop = k && 0 <= k && k <= Iarray.length w && (k = Iarray.length w || input_end w k = -1)
  | c :: later -> is_input w k c.input && input_end w k = c.next && k < c.next && is_answer c.input c.answer && outcome w c.next later stop

let[@def] rec pages (n : int) (cases : case list) : line list list =
  match cases with [] -> [] | c :: later -> lines n c.input.first c.answer :: pages (n + 1) later

(* [pages] is what is written. [wrong] says that the words end at something that is no number, and [whole]
   that every pixel of the text has its page. [message] goes to
   standard error, and [code] is the exit code. [cases] is there for the proof alone. *)
type result = { words : words; wrong : bool; pages : line list list; stop : int; whole : bool; message : line list; code : int; cases : case list @@ ghost }

let[@def] is_result (text : Digits.text) (words : words @ immutable total) (wrong : bool) (stop : int) (whole : bool) (cases : case list) =
  Digits.are_in words wrong 0 (Digits.numbers Digits.Between text) && outcome words 0 cases stop && whole = (not wrong && stop = Iarray.length words)

(* {1 Reading a pixel} *)

type place = {k : int | 0 <= k}

let (after_row @ total) (w : words) (k : int) : {e : int | e = row_end w k && e <= Iarray.length w && (e = -1 || (0 <= k && k < e))} =
  ghost_ (row_ends_at w k); row_end w k

let rec (read_words @ total) (w : words) (k : place) (e : {e : int | k <= e && e <= Iarray.length w}) : {l : int list | are_words w k e l} =
  if k = e then begin ghost_ (are_words_def w k e []); [] end
  else begin
    let l = get w k :: read_words w (k + 1) e in
    ghost_ (are_words_def w k e l);
    l
  end
[@@decreases let k : int = k in let e : int = e in e - k]

type read_year = No_year | Year of year * int

let (read_year @ total) (w : words) (k : place) :
    {r : read_year | match r with No_year -> year_end w k = -1 | Year (y, e) -> spells_year w k y && year_end w k = e && k < e && e <= Iarray.length w} =
  ghost_ (year_end_def w k);
  let k1 = after_row w k in let k2 = after_row w k1 in let k3 = after_row w k2 in let k4 = after_row w k3 in
  let k5 = after_row w k4 in let k6 = after_row w k5 in let k7 = after_row w k6 in let k8 = after_row w k7 in
  if 0 <= k8 && k8 < Iarray.length w then begin
    let y = { aet = read_row w k; pet = read_row w k1; ndvi = read_row w k2; sun = read_row w k3; warm = read_row w k4; cold = read_row w k5;
      damp = read_row w k6; press = read_row w k7; kind = get w k8 } in
    ghost_ (spells_year_def w k y);
    Year (y, k8 + 1)
  end else No_year

type read_years = No_years | Years of year list * int

let rec (read_years @ total) (w : words) (n : {n : int | 0 <= n}) (k : {k : int | 0 <= k && k <= Iarray.length w}) :
    {r : read_years | match r with No_years -> years_end w n k = -1 | Years (l, e) -> spell_years w n k l && years_end w n k = e && k <= e && e <= Iarray.length w} =
  ghost_ (years_end_def w n k);
  if n = 0 then begin ghost_ (spell_years_def w n k []); Years ([], k) end
  else
    match read_year w k with
    | No_year -> No_years
    | Year (y, e) ->
      match read_years w (n - 1) e with
      | No_years -> No_years
      | Years (l, stop) -> let l = y :: l in ghost_ (spell_years_def w n k l); Years (l, stop)
[@@decreases let n : int = n in n]

type read = Nothing | Read of input * int

let (read @ total) (w : words) (k : place) :
    {r : read | match r with Nothing -> input_end w k = -1 | Read (i, e) -> is_input w k i && input_end w k = e && k < e && e <= Iarray.length w} =
  ghost_ (input_end_def w k);
  if k < Iarray.length w && 9 < Iarray.length w - k then begin
    let s = after_row w (k + 9) in
    if 0 <= s && s < Iarray.length w && 0 <= get w s then begin
      let n = get w s in
      ghost_ (row_ends_at w (k + 9));
      match read_years w n (s + 1) with
      | No_years -> Nothing
      | Years (years, e) ->
        let given = { again = get w (k + 1); plain = get w (k + 2); months = get w (k + 3); least = get w (k + 4); limit = get w (k + 5); dry = get w (k + 6);
          need = get w (k + 7); blank = get w (k + 8); season = read_words w (k + 10) s } in
        let i = { first = get w k; given; years } in
        ghost_ (is_input_def w k i);
        Read (i, e)
    end else Nothing
  end else Nothing

(* {1 All of them} *)

type out = { all : line list list; at : int; of_cases : case list @@ ghost }

let rec (answer @ total) (t : Vapour.table) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) (n : int) :
    {o : out | outcome w k o.of_cases o.at && o.all === pages n o.of_cases} =
  if k = Iarray.length w then begin ghost_ (outcome_def w k [] k; pages_def n []); { all = []; at = k; of_cases = ghost_ [] } end
  else
    match read w k with
    | Nothing -> ghost_ (outcome_def w k [] k; pages_def n []); { all = []; at = k; of_cases = ghost_ [] }
    | Read (input, next) ->
      let answer_here = Water.pixel t input in
      let page = lines n input.first answer_here in
      let later = answer t w next (n + 1) in
      let case = ghost_ { input; answer = answer_here; next } in
      ghost_ (outcome_def w k (case :: later.of_cases) later.at; pages_def n (case :: later.of_cases));
      { all = page :: later.all; at = later.at; of_cases = ghost_ (case :: later.of_cases) }
[@@decreases let k : int = k in let n : int = Iarray.length w in if k <= n then n - k else 0]

(* It ends for every text, without an exception. [space] and [room] give arrays of the right length. *)
let (run_in @ total) (text : Digits.text @ ghost)
    (s : {s : Digits.seen | Digits.onto s.back (Digits.ending s.wrong) === Digits.numbers Digits.Between text && s.count = Digits.many s.back})
    (space : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) (room : {a : int iarray | Iarray.length a = 160_001}) :
    {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === pages 1 r.cases && r.message === notice r.whole r.stop (Iarray.length r.words)
      && r.code = (if r.whole then 0 else 2)} =
  let words = Digits.words text s space in
  let o = answer (Vapour.table room) words 0 1 in
  let whole = not s.wrong && o.at = Iarray.length words in
  let r = { words; wrong = s.wrong; pages = o.all; stop = o.at; whole; message = notice whole o.at (Iarray.length words); code = (if whole then 0 else 2); cases = ghost_ o.of_cases } in
  ghost_ (is_result_def text words r.wrong r.stop r.whole r.cases);
  r

(* How many numbers an array has to hold. There is no such length only when they are more than any [int]. *)
let (length @ total) (s : Digits.seen) : {n : int option | match n with Some n -> Bigint.of_int n = s.count | None -> Bigint.( < ) (Bigint.of_int 4_611_686_018_427_387_903) s.count || Bigint.( < ) s.count 0Z} =
  match Bigint.to_int_opt s.count with Some n -> Some n | None -> None

(* The characters of a line after its name. *)
let rec (show @ total) (l : int list) : {t : Digits.text | t === tail l} =
  ghost_ (tail_def l);
  match l with [] -> [10] | v :: later -> 32 :: Digits.write (Bigint.of_int v) (show later)

(* Not proved to end: [Fill.blank] stops when there is no memory for the array, and so does this for a text with more
   numbers than any array has places. *)
let run (text : Digits.text) : {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === pages 1 r.cases && r.message === notice r.whole r.stop (Iarray.length r.words)
      && r.code = (if r.whole then 0 else 2)} =
  let s = Digits.scan text in
  ghost_ (Digits.positive s.back);
  match length s with
  | Some n -> run_in text s (Fill.blank n 0) (Fill.blank 160_001 0)
  | None -> raise Out_of_memory
