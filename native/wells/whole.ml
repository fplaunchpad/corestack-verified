(* The answer of the program in other words: its statuses, and which line has which figure.

   [told.ml] says what the figures are, for an input and the figures that the program returned for it. *)
open Values
open Borrow_iarray
open Rule
open Answer
open Output

(* {1 What is accepted}  For every kind of answer the reason, and for figures that there is none. *)

type place = { k : int; c : int; l : int }

let[@def] fine_runoff (row : column) (x : int) = match Vox_iarray.at row x with None -> true | Some v -> v = -2_147_483_648 || not (v < 0 || 10_000_000 < v)

(* [r] is the place that is the reason, and [k], [c], [l] are any others. *)
let[@def] status_says (gives : reader @ total stateless) (i : input) (a : answer) (r : place) (k : int) (c : int) (l : int) : bool @ ghost = ghost_ (
  match a with
  | Refused -> not (Refused.fine i r.k r.c r.l)
  | Bad_row b -> Refused.fine i k c l && 0 <= b.on && b.on < i.days && gives b.on (Some b.read) && Iarray.length b.read = Iarray.length i.id && not (fine_runoff b.read r.k)
  | Too_much t -> Refused.fine i k c l && Iarray.length t.of_days = i.days
  | Cut_off c' -> Refused.fine i k c l && 0 <= c'.at && c'.at < i.days && gives c'.at c'.given && (match c'.given with None -> true | Some row -> Iarray.length row <> Iarray.length i.id)
  | Figures f -> Refused.fine i k c l && Iarray.length f.days = i.days && (match Vox_iarray.at f.days k with None -> true | Some v -> gives k (Some v.row) && fine_runoff v.row c))

let (status_told @ total) (gives : reader @ total stateless) (i : input) (a : {a : answer | is_answer gives i a}) (k : int) (c : int) (l : int) : {r : place | status_says gives i a r k c l} @ ghost = ghost_ (
  is_answer_def gives i a; pixels_def i;
  let p = Refused.accepted_says i k c l in
  match a with
  | Refused -> let r = { k = p.Refused.k; c = p.Refused.c; l = p.Refused.l } in status_says_def gives i a r k c l; r
  | Bad_row b -> let j = Refused.row_says i b.read 0 in fine_runoff_def b.read j; let r = { k = j; c = 0; l = 0 } in status_says_def gives i a r k c l; r
  | Too_much _ | Cut_off _ -> let r = { k = 0; c = 0; l = 0 } in status_says_def gives i a r k c l; r
  | Figures f ->
    let r = { k = 0; c = 0; l = 0 } in
    are_figures_def gives i f; status_says_def gives i a r k c l; Vox_iarray.at_outside f.days k;
    (if 0 <= k && k < i.days then begin let v = Told.day_at gives i f.days i.days k in is_day_def gives i k v; Accept.row_accepted_def i v.row; let _j = Refused.row_says i v.row c in fine_runoff_def v.row c end else ()); r)

(* {1 Lines} *)

let[@def] rec has (l : line list) (x : line) : bool @ ghost = ghost_ (match l with [] -> false | y :: later -> y === x || has later x)
let[@def] rec count (l : line list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (count later)

type size = {n : int | 0 <= n}

let rec (row_lines_say @ total) (name : string) (from : int) (a : rows) (n : size) (later : line list) (x : line) (k : int) :
    {u : unit | (let l = row_lines name from a n later in (not (has later x) || has l x) && count l = Bigint.add (Bigint.of_int n) (count later)
      && (not (0 <= k && k < n) || has l { name; number = from + k; values = column_of a k }))} =
  row_lines_def name from a n later;
  if 0 < n then begin
    let y = { name; number = from + (n - 1); values = column_of a (n - 1) } in
    has_def (y :: later) x; has_def (y :: later) y; count_def (y :: later);
    row_lines_say name from a (n - 1) (y :: later) x k; row_lines_say name from a (n - 1) (y :: later) y k end else ()
[@@decreases let n : int = n in n]

let rec (day_lines_say @ total) (days : day iarray) (n : {n : int | 0 <= n && n <= Iarray.length days}) (later : line list) (x : line) (k : int) :
    {u : unit | (let l = day_lines days n later in (not (has later x) || has l x) && count l = Bigint.add (Bigint.mul 2Z (Bigint.of_int n)) (count later)
      && (match Vox_iarray.at days k with Some v -> not (k < n) || (has l { name = "day_rain"; number = k; values = v.rain } && has l { name = "day_runoff"; number = k; values = v.runoff }) | None -> true))} =
  day_lines_def days n later; Vox_iarray.at_outside days k;
  if 0 < n then begin
    Vox_iarray.at_get days (n - 1); let v = Iarray.Refined.get days (n - 1) in
    let a = { name = "day_rain"; number = n - 1; values = v.rain } in let b = { name = "day_runoff"; number = n - 1; values = v.runoff } in
    let l = b :: later in let m = a :: l in
    has_def l x; has_def m x; has_def l b; has_def m b; has_def m a; count_def l; count_def m;
    day_lines_say days (n - 1) m x k; day_lines_say days (n - 1) m a k; day_lines_say days (n - 1) m b k end else ()
[@@decreases let n : int = n in n]

let[@def] five (l : line list) (number : int) (r : year) : bool @ ghost = ghost_ (
  has l { name = "year_rain"; number; values = r.p } && has l { name = "year_runoff"; number; values = r.q } && has l { name = "year_et"; number; values = r.e }
  && has l { name = "year_change"; number; values = r.change } && has l { name = "well_depth"; number; values = r.depth })

let rec (year_lines_say @ total) (from : int) (years : year iarray) (n : {n : int | 0 <= n && n <= Iarray.length years}) (later : line list) (x : line) (k : int) :
    {u : unit | (let l = year_lines from years n later in (not (has later x) || has l x) && count l = Bigint.add (Bigint.mul 5Z (Bigint.of_int n)) (count later)
      && (match Vox_iarray.at years k with Some r -> not (k < n) || five l (from + k) r | None -> true))} =
  year_lines_def from years n later; Vox_iarray.at_outside years k;
  if 0 < n then begin
    Vox_iarray.at_get years (n - 1); let r = Iarray.Refined.get years (n - 1) in let number = from + (n - 1) in
    let a = { name = "year_rain"; number; values = r.p } in let b = { name = "year_runoff"; number; values = r.q } in let c = { name = "year_et"; number; values = r.e } in
    let d = { name = "year_change"; number; values = r.change } in let e = { name = "well_depth"; number; values = r.depth } in
    let l1 = e :: later in let l2 = d :: l1 in let l3 = c :: l2 in let l4 = b :: l3 in let l5 = a :: l4 in
    let (in_five @ total) (y : line) : {u : unit | has l5 y = (a === y || b === y || c === y || d === y || e === y || has later y)} = has_def l1 y; has_def l2 y; has_def l3 y; has_def l4 y; has_def l5 y in
    in_five x; in_five a; in_five b; in_five c; in_five d; in_five e; count_def l1; count_def l2; count_def l3; count_def l4; count_def l5;
    five_def (year_lines from years n later) (from + k) r;
    year_lines_say from years (n - 1) l5 x k; year_lines_say from years (n - 1) l5 a k; year_lines_say from years (n - 1) l5 b k; year_lines_say from years (n - 1) l5 c k;
    year_lines_say from years (n - 1) l5 d k; year_lines_say from years (n - 1) l5 e k end else ()
[@@decreases let n : int = n in n]

(* Every figure has its line, and there are as many lines as figures of all kinds together, so that there
   is no other line. [k] is any row of a table, day, or year. *)
let[@def] page_says (i : input) (f : figures) (l : line list) (k : int) : bool @ ghost = ghost_ (
  count l = Bigint.of_int (i.cells + 2 * i.days + 5 * years i + Iarray.length f.net + Iarray.length i.first)
  && (match Vox_iarray.at f.rain k with Some values -> has l { name = "cell_rain"; number = 1 + k; values } | None -> true)
  && (match Vox_iarray.at f.days k with Some v -> has l { name = "day_rain"; number = k; values = v.rain } && has l { name = "day_runoff"; number = k; values = v.runoff } | None -> true)
  && (match Vox_iarray.at f.years k with Some r -> five l (i.year + k) r | None -> true)
  && (match Vox_iarray.at f.net k with Some values -> has l { name = "net_change"; number = i.year + k; values } | None -> true)
  && (match Vox_iarray.at f.periods k with Some values -> has l { name = "period_et"; number = 1 + k; values } | None -> true))

let (page_told @ total) (gives : reader @ total stateless) (i : {i : input | Accept.accepted i}) (f : {f : figures | are_figures gives i f}) (k : int) : {u : unit | page_says i f (lines i (Figures f)) k} =
  Program.basics i; are_figures_def gives i f; lines_def i (Figures f); page_says_def i f (lines i (Figures f)) k; nets_def i;
  let l0 : line list = [] in
  let l1 = row_lines "period_et" 1 f.periods (Iarray.length f.periods) l0 in
  let l2 = row_lines "net_change" i.year f.net (Iarray.length f.net) l1 in
  let l3 = year_lines i.year f.years (Iarray.length f.years) l2 in
  let l4 = day_lines f.days (Iarray.length f.days) l3 in
  let (rest @ total) (x : line) : {u : unit | (not (has l1 x) || has l2 x) && (not (has l2 x) || has l3 x) && (not (has l3 x) || has l4 x) && (not (has l4 x) || has (lines i (Figures f)) x)} =
    row_lines_say "net_change" i.year f.net (Iarray.length f.net) l1 x k; year_lines_say i.year f.years (Iarray.length f.years) l2 x k; day_lines_say f.days (Iarray.length f.days) l3 x k;
    row_lines_say "cell_rain" 1 f.rain (Iarray.length f.rain) l4 x k in
  column_of_def f.rain k; column_of_def f.net k; column_of_def f.periods k; count_def l0;
  Vox_iarray.at_outside f.rain k; Vox_iarray.at_outside f.days k; Vox_iarray.at_outside f.years k; Vox_iarray.at_outside f.net k; Vox_iarray.at_outside f.periods k;
  row_lines_say "period_et" 1 f.periods (Iarray.length f.periods) l0 { name = "period_et"; number = 1 + k; values = column_of f.periods k } k;
  let x = { name = ""; number = 0; values = nothing } in
  row_lines_say "net_change" i.year f.net (Iarray.length f.net) l1 x k; year_lines_say i.year f.years (Iarray.length f.years) l2 x k; day_lines_say f.days (Iarray.length f.days) l3 x k;
  row_lines_say "cell_rain" 1 f.rain (Iarray.length f.rain) l4 x k;
  rest { name = "period_et"; number = 1 + k; values = column_of f.periods k }; rest { name = "net_change"; number = i.year + k; values = column_of f.net k }; rest { name = "cell_rain"; number = 1 + k; values = column_of f.rain k };
  if 0 <= k && k < Iarray.length f.years then begin
    Vox_iarray.at_get f.years k; let r = Iarray.Refined.get f.years k in let number = i.year + k in
    five_def l3 number r; five_def (lines i (Figures f)) number r;
    rest { name = "year_rain"; number; values = r.p }; rest { name = "year_runoff"; number; values = r.q }; rest { name = "year_et"; number; values = r.e };
    rest { name = "year_change"; number; values = r.change }; rest { name = "well_depth"; number; values = r.depth } end else ();
  if 0 <= k && k < Iarray.length f.days then begin
    Vox_iarray.at_get f.days k; let v = Iarray.Refined.get f.days k in
    rest { name = "day_rain"; number = k; values = v.rain }; rest { name = "day_runoff"; number = k; values = v.runoff } end else ()

(* {1 From the words to the answer}  When the words hold an input, the answer is for this input and no other,
   and when they hold an archive, it is the verdict on this archive. *)

let (answer_is_for @ total) (gives : reader @ total stateless) (w : Spelled.words) (o : {o : outcome | is_outcome gives w o}) (i : {i : input | Format.stand w 0 (Format.pieces i) (Iarray.length w)}) :
    {u : unit | match o with For_run (j, a) -> j === i && is_answer gives i a | Too_long x -> x.of_input === i | _ -> false} =
  is_outcome_def gives w o;
  (match o with
   | No_input -> Format.run_is_read w i Format.Unread
   | For_run (j, _) -> Format.run_is_read w i (Format.Run j); Format.only_input i j
   | Too_long x -> Format.run_is_read w i (Format.Run x.of_input); Format.only_input i x.of_input
   | For_archive (a, _) -> Format.run_is_read w i (Format.Of_archive a))

let (verdict_is_for @ total) (gives : reader @ total stateless) (w : Spelled.words) (o : {o : outcome | is_outcome gives w o}) (a : {a : Archive.archive | Format.stand w 0 (Format.archive_pieces a) (Iarray.length w)}) (k : int) (c : int) :
    {r : Archive.reason | match o with For_archive (b, v) -> b === a && Archive.says a v r k c | _ -> false} =
  is_outcome_def gives w o;
  (match o with
   | No_input -> Format.archive_is_read w a Format.Unread
   | For_run (j, _) -> Format.archive_is_read w a (Format.Run j)
   | Too_long x -> Format.archive_is_read w a (Format.Run x.of_input)
   | For_archive (b, _) -> Format.archive_is_read w a (Format.Of_archive b));
  Archive.reasons a k c

(* The lines of the refusals, and of the two faults of the runoff file. They have no values. *)
let[@def] is_line (l : line list) (name : string) (number : int) : bool @ ghost = ghost_ (match l with [x] -> x.name === name && x.number = number && Iarray.length x.values = 0 | _ -> false)
let[@def] are_lines (l : line list) (name : string) (number : int) (second : string) (next : int) : bool @ ghost = ghost_ (
  match l with x :: later -> is_line [x] name number && is_line later second next | [] -> false)

let (names @ total) (a : Archive.archive) :
    {u : unit | is_line (page (For_archive (a, Archive.Refused))) "refused_archive" 0 && is_line (page (For_archive (a, Archive.Days))) "archive_days" 0
      && is_line (page (For_archive (a, Archive.Dry))) "archive_dry" 0 && is_line (page (For_archive (a, Archive.Gap))) "archive_gap" 0
      && is_line (page (For_archive (a, Archive.Area))) "archive_area" 0 && is_line (page (For_archive (a, Archive.Usable))) "archive_usable" 0} =
  let (one @ total) (v : Archive.verdict) : {u : unit | page (For_archive (a, v)) === [archive_line v]} = page_def (For_archive (a, v)) in
  nothing_says (); one Archive.Refused; one Archive.Days; one Archive.Dry; one Archive.Gap; one Archive.Area; one Archive.Usable;
  archive_line_def Archive.Refused; archive_line_def Archive.Days; archive_line_def Archive.Dry; archive_line_def Archive.Gap; archive_line_def Archive.Area; archive_line_def Archive.Usable;
  is_line_def (page (For_archive (a, Archive.Refused))) "refused_archive" 0; is_line_def (page (For_archive (a, Archive.Days))) "archive_days" 0; is_line_def (page (For_archive (a, Archive.Dry))) "archive_dry" 0;
  is_line_def (page (For_archive (a, Archive.Gap))) "archive_gap" 0; is_line_def (page (For_archive (a, Archive.Area))) "archive_area" 0; is_line_def (page (For_archive (a, Archive.Usable))) "archive_usable" 0

let (refusals @ total) (i : input) (b : bad_row) (t : too_much) (c : cut) (x : extra) :
    {u : unit | is_line (page (For_run (i, Refused))) "refused_input" 0 && is_line (page (For_run (i, Bad_row b))) "refused_runoff_of_day" b.on
      && (if t.rain then are_lines (page (For_run (i, Too_much t))) "refused_rain_of_year" (i.year + t.y) "of_watershed" (t.w + 1)
          else are_lines (page (For_run (i, Too_much t))) "refused_runoff_of_year" (i.year + t.y) "of_watershed" (t.w + 1))
      && is_line (page (For_run (i, Cut_off c))) "runoff_file_ends_at_day" c.at && is_line (page (Too_long x)) "runoff_file_goes_on_after_day" x.of_input.days && is_line (page No_input) "no_input" 0} =
  nothing_says (); page_def (For_run (i, Refused)); page_def (For_run (i, Bad_row b)); page_def (For_run (i, Too_much t)); page_def (For_run (i, Cut_off c)); page_def (Too_long x); page_def No_input;
  lines_def i Refused; lines_def i (Bad_row b); lines_def i (Too_much t); lines_def i (Cut_off c);
  is_line_def (page (For_run (i, Refused))) "refused_input" 0; is_line_def (page (For_run (i, Bad_row b))) "refused_runoff_of_day" b.on;
  is_line_def (page (For_run (i, Cut_off c))) "runoff_file_ends_at_day" c.at; is_line_def (page (Too_long x)) "runoff_file_goes_on_after_day" x.of_input.days; is_line_def (page No_input) "no_input" 0;
  let l = page (For_run (i, Too_much t)) in let name = if t.rain then "refused_rain_of_year" else "refused_runoff_of_year" in
  are_lines_def l name (i.year + t.y) "of_watershed" (t.w + 1);
  match l with x :: later -> is_line_def [x] name (i.year + t.y); is_line_def later "of_watershed" (t.w + 1) | [] -> ()
