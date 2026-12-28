(* The whole program, from the words of the input to the lines of the output. *)
open Values
open Borrow_iarray
open Rule
open Answer

(* {1 Lines}  A name, a number and values. The number is that of a cell or period from 1, of a day from 0,
   or the year in which a hydrological year begins. Values are in the order of the watersheds, and for
   [cell_rain] in that of the days. *)

type line = { name : string; number : int; values : column }

let nothing : {c : column | Iarray.length c = 0} = [: :]
let (nothing_says @ total) () : {u : unit | Iarray.length nothing = 0} = ()

let[@def] column_of (a : rows) (k : int) : column = match Vox_iarray.at a k with Some r -> r | None -> nothing

(* A line for each of the first [n] rows, and then [later]. *)
let[@def] rec row_lines (name : string) (from : int) (a : rows) (n : int) (later : line list) : line list =
  if n <= 0 then later else row_lines name from a (n - 1) ({ name; number = from + (n - 1); values = column_of a (n - 1) } :: later)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec day_lines (days : day iarray) (n : int) (later : line list) : line list =
  if n <= 0 then later
  else day_lines days (n - 1) (match Vox_iarray.at days (n - 1) with
    | Some v -> { name = "day_rain"; number = n - 1; values = v.rain } :: { name = "day_runoff"; number = n - 1; values = v.runoff } :: later
    | None -> later)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec year_lines (from : int) (years : year iarray) (n : int) (later : line list) : line list =
  if n <= 0 then later
  else year_lines from years (n - 1) (match Vox_iarray.at years (n - 1) with
    | Some r ->
      let number = from + (n - 1) in
      { name = "year_rain"; number; values = r.p } :: { name = "year_runoff"; number; values = r.q } :: { name = "year_et"; number; values = r.e }
      :: { name = "year_change"; number; values = r.change } :: { name = "well_depth"; number; values = r.depth } :: later
    | None -> later)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] lines (i : input) (a : answer) : line list =
  match a with
  | Refused -> [{ name = "refused_input"; number = 0; values = nothing }]
  | Bad_row b -> [{ name = "refused_runoff_of_day"; number = b.on; values = nothing }]
  | Too_much t -> [{ name = (if t.rain then "refused_rain_of_year" else "refused_runoff_of_year"); number = i.year + t.y; values = nothing }; { name = "of_watershed"; number = t.w + 1; values = nothing }]
  | Cut_off c -> [{ name = "runoff_file_ends_at_day"; number = c.at; values = nothing }]
  | Figures f ->
    row_lines "cell_rain" 1 f.rain (Iarray.length f.rain) (day_lines f.days (Iarray.length f.days) (year_lines i.year f.years (Iarray.length f.years)
      (row_lines "net_change" i.year f.net (Iarray.length f.net) (row_lines "period_et" 1 f.periods (Iarray.length f.periods) []))))

let[@def] archive_line (v : Archive.verdict) : line =
  let name = match v with
    | Archive.Refused -> "refused_archive" | Archive.Days -> "archive_days" | Archive.Dry -> "archive_dry" | Archive.Gap -> "archive_gap" | Archive.Area -> "archive_area" | Archive.Usable -> "archive_usable" in
  { name; number = 0; values = nothing }

(* {1 The contract} *)

type extra = { of_input : input; row : column @@ ghost }

type outcome = No_input | For_run of input * answer | Too_long of extra | For_archive of Archive.archive * Archive.verdict

(* [w] are the words, and [gives d r] says that [r] was read for day [d]. After the last day there must be nothing. *)
let[@def] is_outcome (gives : reader @ total stateless) (w : Spelled.words) (o : outcome) : bool @ ghost = ghost_ (
  match o with
  | No_input -> Format.is_file w Format.Unread
  | For_run (i, a) -> Format.is_file w (Format.Run i) && is_answer gives i a && (match a with Figures _ -> gives i.days None | _ -> true)
  | Too_long x -> Format.is_file w (Format.Run x.of_input) && Accept.accepted x.of_input && gives x.of_input.days (Some x.row)
  | For_archive (a, v) -> Format.is_file w (Format.Of_archive a) && v === Archive.verdict a)

let[@def] page (o : outcome) : line list =
  match o with
  | No_input -> [{ name = "no_input"; number = 0; values = nothing }]
  | For_run (i, a) -> lines i a
  | Too_long x -> [{ name = "runoff_file_goes_on_after_day"; number = x.of_input.days; values = nothing }]
  | For_archive (_, v) -> [archive_line v]

(* {1 The code}  [next n d] reads [n] numbers for day [d]. It is not proved to return, for the reasons in [program.ml]. *)

let run (gives : reader @ total stateless ghost) (w : Spelled.words) (next : (n : int) -> (d : int) -> {r : column option | gives d r}) : {o : outcome | is_outcome gives w o} =
  let none : column = [: :] in
  let file = Format.read w (Fill.blank (Iarray.length w) none) in
  match file with
  | Format.Unread -> ghost_ (is_outcome_def gives w No_input); No_input
  | Format.Of_archive a -> let v = Archive.check a in ghost_ (is_outcome_def gives w (For_archive (a, v))); For_archive (a, v)
  | Format.Run i ->
    let a = Program.run gives i (fun d -> next (Iarray.length i.id) d) in
    ghost_ (is_answer_def gives i a);
    match a with
    | Figures f ->
      (match next 1 i.days with
       | None -> ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a)
       | Some row -> let x = { of_input = i; row = ghost_ row } in ghost_ (is_outcome_def gives w (Too_long x)); Too_long x)
    | _ -> ghost_ (is_outcome_def gives w (For_run (i, a))); For_run (i, a)

(* For a runner, which cannot say what it gives. [run] holds for every [gives] that is true of the reader. *)
let[@def] any (_d : int) (_r : column option) : bool @ ghost = ghost_ true

let run_on (w : Spelled.words) (next : int -> int -> column option) : {o : outcome | is_outcome any w o} =
  run any w (fun n d -> let r = next n d in ghost_ (any_def d r); r)
