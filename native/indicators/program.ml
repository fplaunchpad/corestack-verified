(* The whole program, from the characters that are read to the names and numbers that are written. *)
open Spelled
open Report_spec
open Plain_report
open Format

(* {1 The contract} *)

(* What was found for one watershed. [places] is what [Plain_report.says] asks for, and the words of
   the next watershed begin at [next]. *)
type case = { input : input; report : report option; places : places; next : int }

(* The answer is right in the words of [plain_report.ml]. *)
let[@def] answers (c : case) =
  match c.report with None -> not (accepted c.input) | Some r -> accepted c.input && says c.input r c.places

(* The words from place [k] on are these inputs, one after another, each with its right answer. At
   [stop] the words end, or the ones from there on are no input. *)
let[@def] rec outcome (w : words @ immutable total) (k : int) (cases : case list) (stop : int) =
  match cases with
  | [] -> stop = k && (k = Iarray.length w || start w k 13 = -1)
  | c :: later -> stand w k (pieces c.input) c.next && answers c && outcome w c.next later stop

(* The lines of the watersheds from number [n] on. *)
let[@def] rec pages (n : int) (cases : case list) : line list list =
  match cases with [] -> [] | c :: later -> lines n c.report :: pages (n + 1) later

let[@def] all_pages (cases : case list) = pages 1 cases

(* [pages] is what is written. [wrong] says that the words end at something that is no number, and [whole]
   that every watershed of the text has its page. [cases] is there for the proof alone. *)
type result = { words : int iarray; wrong : bool; pages : line list list; stop : int; whole : bool; cases : case list @@ ghost }

(* The words are the numbers of the text, up to its end or to what is no number, and the cases are what they say. *)
let[@def] is_result (text : Digits.text) (words : words @ immutable total) (wrong : bool) (stop : int) (whole : bool) (cases : case list) =
  Digits.are_in words wrong 0 (Digits.numbers Digits.Between text) && outcome words 0 cases stop && whole = (not wrong && stop = Iarray.length words)

(* {1 One watershed} *)

type room = int iarray iarray

type read = Nothing | Read of input * int

let (read @ total) (w : words) (room : {p : room | Iarray.length w <= Iarray.length p}) (k : {k : int | 0 <= k}) :
    {r : read | match r with Nothing -> start w k 13 = -1 | Read (i, next) -> is_input w k i && start w k 13 = next && 0 <= next} =
  ghost_ (Format_facts.all_starts w k; next_def w k 12);
  let row (k : int) : {e : int | e = row_end w k} =
    ghost_ (row_ends_at w k);
    if there w k then begin let n = Values.get w k in if 0 <= n && n < Iarray.length w - k then k + 1 + n else -1 end else -1 in
  let s0 = if k <= Iarray.length w && 12 <= Iarray.length w - k then k + 12 else -1 in
  let s1 = row s0 in let s2 = row s1 in let s3 = row s2 in let s4 = row s3 in let s5 = row s4 in let s6 = row s5 in let s7 = row s6 in let s8 = row s7 in
  let s9 = list_end 1_000_000_000_000_000 (row_end w) w s8 in
  let s10 = row s9 in let s11 = row s10 in let s12 = row s11 in let next = row s12 in
  if next < 0 then begin ghost_ (Format_facts.start_place w k 13); Nothing end
  else begin
    ghost_ (Format_facts.inside w k);
    let get (j : int) : {v : int | v = Values.item w (k + j)} = Values.get w (k + j) in
    let i = {
      n = get 0; k = get 1; least = get 2; drop = get 3; crit = get 4; level = get 5; weeks = get 6; sure = get 7; peak = get 8; by = get 9; dates = get 10; farmland = get 11;
      rain = read_row w s0; kharif = read_row w s1; runoff = read_row w s2; storage = read_row w s3; intensity = read_row w s4;
      one = read_row w s5; two = read_row w s6; three = read_row w s7;
      labels = read_list 1_000_000_000_000_000 (row_is w) (row_end w) (fun k -> read_row w k) w room s8;
      spell = read_row w s9; onset = read_row w s10; ndvi = read_row w s11; season = read_row w s12 } in
    ghost_ (is_input_def w k i);
    Read (i, next)
  end

(* {1 All of them} *)

type out = { all : line list list; at : int; of_cases : case list @@ ghost }

let rec (answer @ total) (w : words) (room : {p : room | Iarray.length w <= Iarray.length p}) (k : {k : int | 0 <= k && k <= Iarray.length w}) (n : int) :
    {o : out | outcome w k o.of_cases o.at && o.all === pages n o.of_cases} =
  if k = Iarray.length w then begin ghost_ (outcome_def w k [] k; pages_def n []); { all = []; at = k; of_cases = ghost_ [] } end
  else
    match read w room k with
    | Nothing -> ghost_ (outcome_def w k [] k; pages_def n []); { all = []; at = k; of_cases = ghost_ [] }
    | Read (input, next) ->
      let report = Report.report input in
      ghost_ (Format_facts.start_place w k 13);
      let page = lines n report in
      let later = answer w room next (n + 1) in
      let case = ghost_ { input; report; places = Plain_whole.report_says input report; next } in
      ghost_ (Format_facts.same_place w k input next; answers_def case; outcome_def w k (case :: later.of_cases) later.at; pages_def n (case :: later.of_cases));
      { all = page :: later.all; at = later.at; of_cases = ghost_ (case :: later.of_cases) }
[@@decreases let k : int = k in let n : int = Iarray.length w in if k <= n then n - k else 0]

(* It ends for every text, and does not raise. [space] and [room] give arrays of the right length. *)
let (run_in @ total) (text : Digits.text @ ghost)
    (s : {s : Digits.seen | Digits.onto s.back (Digits.ending s.wrong) === Digits.numbers Digits.Between text && s.count = Digits.many s.back})
    (space : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) (room : {p : room | Iarray.length space <= Iarray.length p}) :
    {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === all_pages r.cases} =
  let words = Digits.words text s space in
  let o = answer words room 0 1 in
  let r = { words; wrong = s.wrong; pages = o.all; stop = o.at; whole = not s.wrong && o.at = Iarray.length words; cases = ghost_ o.of_cases } in
  ghost_ (all_pages_def r.cases; is_result_def text words r.wrong r.stop r.whole r.cases);
  r

(* Not proved to end: [Fill.blank] stops the program when there is no memory. *)
let run (text : Digits.text) : {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === all_pages r.cases} =
  let s = Digits.scan text in
  match Bigint.to_int_opt s.count with
  | Some n when 0 <= n ->
    let empty : int iarray = [: :] in
    run_in text s (Fill.blank n 0) (Fill.blank n empty)
  | _ -> raise Out_of_memory
