(* The answer of the program in other words: its statuses, and which line has which figure.

   [told.ml] says what the figures are, for an input and the figures that the program returned for it. *)
open Values
open Borrow_iarray
open Rule
open Answer
open Output

(* {1 What is accepted}  For every kind of answer the reason, and for figures that there is none. *)

type place = { k : int; c : int; l : int }

let rec (are_longer @ total) (gives : reader @ total stateless) (i : input) (days : day iarray) (n : {n : int | 0 <= n && are_days gives i days n}) : {u : unit | n <= Iarray.length days} =
  are_days_def gives i days n; Vox_iarray.at_outside days (n - 1); if n = 0 then () else are_longer gives i days (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] fine_runoff (row : column) (x : int) = match Vox_iarray.at row x with None -> true | Some v -> v = -2_147_483_648 || not (v < 0 || 10_000_000 < v)

(* Day [d], one of the first [n], has a row in which number [x] is fine. *)
let[@def] fine_day (gives : reader @ total stateless) (i : input) (days : day iarray) (n : int) (d : int) (x : int) : bool @ ghost = ghost_ (
  not (0 <= d && d < n) || (match Vox_iarray.at days d with None -> false | Some v -> gives d v.row && Iarray.length v.row = Iarray.length i.id && fine_runoff v.row x))

(* The file has the id [x] of the input at place [x]. *)
let[@def] id_there (file : column) (i : input) (x : int) = x < Iarray.length file && item file x = item i.id x
let[@def] ids_there (file : column) (i : input) (x : int) = not (0 <= x && x < Iarray.length i.id) || id_there file i x

(* [r] is the place that is the reason, and [k], [c], [l] are any others. The refusals come in this order: the
   input, the ids, then day by day a number out of range or the end of the file, then what follows the last
   day, and last the limit. Each of them says that those before it do not hold. *)
let[@def] status_says (file : column) (i : input) (a : answer) (r : place) (k : int) (c : int) (l : int) : bool @ ghost = ghost_ (
  let n = Bigint.of_int (Iarray.length i.id) in let size = Bigint.of_int (Iarray.length file) in
  let from (d : int) = Bigint.mul n (Bigint.of_int (d + 1)) in
  match a with
  | Refused -> not (Refused.fine i r.k r.c r.l)
  | Other_pixels x -> Refused.fine i k c l && 0 <= x && x < Iarray.length i.id && not (id_there file i x) && (not (0 <= k && k < x) || id_there file i k)
  | Bad_row b ->
    Refused.fine i k c l && ids_there file i k && 0 <= b.on && b.on < i.days && fine_day ((in_file file) i) i b.before b.on k c
    && ((in_file file) i) b.on b.read && Iarray.length b.read = Iarray.length i.id && 0 <= r.k && r.k < Iarray.length i.id && not (fine_runoff b.read r.k)
  | Cut_off c' ->
    Refused.fine i k c l && ids_there file i k && 0 <= c'.at && c'.at < i.days && fine_day ((in_file file) i) i c'.whole c'.at k c
    && Bigint.( <= ) (from c'.at) size && Bigint.( < ) size (from (c'.at + 1))
  | Goes_on g -> Refused.fine i k c l && ids_there file i k && fine_day ((in_file file) i) i g.all i.days k c && Bigint.( < ) (from i.days) size
  | Too_much t -> Refused.fine i k c l && ids_there file i k && fine_day ((in_file file) i) i t.of_days i.days k c && Iarray.length t.of_days = i.days && size = from i.days
  | Figures f -> Refused.fine i k c l && ids_there file i k && fine_day ((in_file file) i) i f.days i.days k c && Iarray.length f.days = i.days && size = from i.days)

let (days_fine @ total) (gives : reader @ total stateless) (i : {i : input | Accept.accepted i}) (days : day iarray) (n : {n : int | n <= Iarray.length days && are_days gives i days n}) (d : int) (x : int) : {u : unit | fine_day gives i days n d x} @ ghost = ghost_ (
  fine_day_def gives i days n d x; pixels_def i;
  if 0 <= d && d < n then begin let v = Told.day_at gives i days n d in is_day_def gives i d v; Accept.row_accepted_def i v.row; let _j = Refused.row_says i v.row x in fine_runoff_def v.row x end else ())

let (ids_say @ total) (file : column) (i : input) (n : {n : int | 0 <= n && n <= Iarray.length i.id && same_ids file i n}) (x : int) : {u : unit | not (0 <= x && x < n) || id_there file i x} =
  same_ids_def file i n; id_there_def file i x;
  if 0 <= x && x < n then begin Fill.every_at (Stream.is_id file) i.id x 0 n; Stream.is_id_def file x (Iarray.Refined.get i.id x); item_def i.id x end else ()

(* The days before [d] are whole, so the file does not end before day [d]. *)
let (reached @ total) (file : column) (i : {i : input | Accept.accepted i && same_ids file i (pixels i)}) (days : day iarray) (d : {d : int | 0 <= d && d <= i.days && d <= Iarray.length days && are_days ((in_file file) i) i days d}) :
    {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.of_int (Iarray.length i.id)) (Bigint.of_int (d + 1))) (Bigint.of_int (Iarray.length file))} @ ghost = ghost_ (
  Program.basics i; pixels_def i; let n = Iarray.length i.id in
  if n = 0 then ()
  else if d = 0 then begin ids_say file i n (n - 1); id_there_def file i (n - 1) end
  else begin
    let gives = (in_file file) i in let v = Told.day_at gives i days d (d - 1) in
    is_day_def gives i (d - 1) v; in_file_def file i (d - 1) v.row; Accept.row_accepted_def i v.row; let _from = Stream.row_told file n (d - 1) v.row 0 in () end)

let (status_told @ total) (file : column) (i : input) (a : {a : answer | is_answer file i a}) (k : int) (c : int) (l : int) : {r : place | status_says file i a r k c l} @ ghost = ghost_ (
  is_answer_def file i a; pixels_def i;
  let gives = (in_file file) i in let n = Iarray.length i.id in
  let p = Refused.accepted_says i k c l in let none = { k = 0; c = 0; l = 0 } in
  ids_there_def file i k; id_there_def file i k;
  match a with
  | Refused -> let r = { k = p.Refused.k; c = p.Refused.c; l = p.Refused.l } in status_says_def file i a r k c l; r
  | Other_pixels x -> ids_say file i x k; id_there_def file i x; Stream.is_id_def file x (item i.id x); status_says_def file i a none k c l; none
  | Bad_row b ->
    let j = Refused.row_says i b.read 0 in fine_runoff_def b.read j; Vox_iarray.at_outside b.read j; let r = { k = j; c = 0; l = 0 } in
    ids_say file i n k; are_longer gives i b.before b.on; days_fine gives i b.before b.on k c; status_says_def file i a r k c l; r
  | Cut_off c' ->
    Program.basics i; are_longer gives i c'.whole c'.at; ids_say file i n k; days_fine gives i c'.whole c'.at k c; reached file i c'.whole c'.at; in_file_def file i c'.at c'.given; let _from = Stream.row_told file n c'.at c'.given 0 in
    status_says_def file i a none k c l; none
  | Goes_on g -> Program.basics i; ids_say file i n k; days_fine gives i g.all i.days k c; Stream.as_product n i.days; status_says_def file i a none k c l; none
  | Too_much t -> Program.basics i; ids_say file i n k; days_fine gives i t.of_days i.days k c; Stream.as_product n i.days; status_says_def file i a none k c l; none
  | Figures f -> Program.basics i; ids_say file i n k; are_figures_def gives i f; days_fine gives i f.days i.days k c; Stream.as_product n i.days; status_says_def file i a none k c l; none)

(* What a row of the file is, in one number of it. *)
let (runoff_told @ total) (file : column) (i : {i : input | Accept.accepted i}) (d : {d : int | 0 <= d && d < i.days}) (row : {r : column | ((in_file file) i) d r && Iarray.length r = Iarray.length i.id}) (x : {x : int | 0 <= x && x < Iarray.length i.id}) :
    {at : int | Bigint.of_int at = Bigint.add (Bigint.mul (Bigint.of_int (Iarray.length i.id)) (Bigint.of_int (d + 1))) (Bigint.of_int x) && at < Iarray.length file && item row x = item file at} @ ghost = ghost_ (
  Program.basics i; pixels_def i; in_file_def file i d row; let from = Stream.row_told file (Iarray.length i.id) d row x in from + x)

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

let (page_told @ total) (gives : reader @ total stateless) (i : {i : input | Accept.accepted i}) (f : {f : figures | are_figures gives i f}) (k : int) : {u : unit | page_says i f (page (For_run (i, Figures f))) k} =
  page_def (For_run (i, Figures f));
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

let (answer_is_for @ total) (file : column) (w : Spelled.words) (o : {o : outcome | is_outcome file w o}) (i : {i : input | Format.stand w 0 (Format.pieces i) (Iarray.length w)}) :
    {u : unit | match o with For_run (j, a) -> j === i && is_answer file i a | _ -> false} =
  is_outcome_def file w o;
  (match o with
   | No_input -> Format.run_is_read w i Format.Unread
   | For_run (j, _) -> Format.run_is_read w i (Format.Run j); Format.only_input i j
   | For_archive (a, _) -> Format.run_is_read w i (Format.Of_archive a))

let (verdict_is_for @ total) (file : column) (w : Spelled.words) (o : {o : outcome | is_outcome file w o}) (a : {a : Archive.archive | Format.stand w 0 (Format.archive_pieces a) (Iarray.length w)}) (k : int) (c : int) :
    {r : Archive.reason | match o with For_archive (b, v) -> b === a && Archive.says a v r k c | _ -> false} =
  is_outcome_def file w o;
  (match o with
   | No_input -> Format.archive_is_read w a Format.Unread
   | For_run (j, _) -> Format.archive_is_read w a (Format.Run j)
   | For_archive (b, _) -> Format.archive_is_read w a (Format.Of_archive b));
  Archive.reasons a k c

(* The other way round: with [no_input] the words are no input and no archive. *)
let (no_input_told @ total) (file : column) (w : {w : Spelled.words | is_outcome file w No_input}) (i : input) (a : Archive.archive) :
    {u : unit | not (Format.stand w 0 (Format.pieces i) (Iarray.length w)) && not (Format.stand w 0 (Format.archive_pieces a) (Iarray.length w))} =
  is_outcome_def file w No_input;
  (if Format.stand w 0 (Format.pieces i) (Iarray.length w) then Format.run_is_read w i Format.Unread else ());
  if Format.stand w 0 (Format.archive_pieces a) (Iarray.length w) then Format.archive_is_read w a Format.Unread else ()

(* A line is read as its number and its values. *)
let (line_told @ total) (l : line) : {u : unit | Text.seen Text.Between (after_name l) === Text.Value (l.number, Text.all_of l.values 0)} = after_name_def l; Text.line_seen l.number l.values

(* The lines of the refusals, and of the three faults of the runoff file. They have no values. *)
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

let (refusals @ total) (i : input) (b : bad_row) (t : too_much) (x : int) (c : cut) (g : long) :
    {u : unit | is_line (page (For_run (i, Refused))) "refused_input" 0 && is_line (page (For_run (i, Bad_row b))) "refused_runoff_of_day" b.on
      && (if t.rain then are_lines (page (For_run (i, Too_much t))) "refused_rain_of_year" (i.year + t.y) "of_watershed" (t.w + 1)
          else are_lines (page (For_run (i, Too_much t))) "refused_runoff_of_year" (i.year + t.y) "of_watershed" (t.w + 1))
      && is_line (page (For_run (i, Other_pixels x))) "runoff_file_of_other_pixels" (x + 1)
      && is_line (page (For_run (i, Cut_off c))) "runoff_file_ends_at_day" c.at && is_line (page (For_run (i, Goes_on g))) "runoff_file_goes_on_after_day" i.days && is_line (page No_input) "no_input" 0} =
  nothing_says (); page_def (For_run (i, Refused)); page_def (For_run (i, Bad_row b)); page_def (For_run (i, Too_much t)); page_def (For_run (i, Other_pixels x)); page_def (For_run (i, Cut_off c)); page_def (For_run (i, Goes_on g)); page_def No_input;
  lines_def i Refused; lines_def i (Bad_row b); lines_def i (Too_much t); lines_def i (Other_pixels x); lines_def i (Cut_off c); lines_def i (Goes_on g);
  is_line_def (page (For_run (i, Refused))) "refused_input" 0; is_line_def (page (For_run (i, Bad_row b))) "refused_runoff_of_day" b.on; is_line_def (page (For_run (i, Other_pixels x))) "runoff_file_of_other_pixels" (x + 1);
  is_line_def (page (For_run (i, Cut_off c))) "runoff_file_ends_at_day" c.at; is_line_def (page (For_run (i, Goes_on g))) "runoff_file_goes_on_after_day" i.days; is_line_def (page No_input) "no_input" 0;
  let l = page (For_run (i, Too_much t)) in let name = if t.rain then "refused_rain_of_year" else "refused_runoff_of_year" in
  are_lines_def l name (i.year + t.y) "of_watershed" (t.w + 1);
  match l with x :: later -> is_line_def [x] name (i.year + t.y); is_line_def later "of_watershed" (t.w + 1) | [] -> ()
