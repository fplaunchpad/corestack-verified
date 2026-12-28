(* What the program itself returns, in the words of plain.ml, plain_years.ml and plain_input.ml. Each law here runs
   [Program.run_in] and uses nothing of its result but the type. *)
open Values
open Spelled
open Water_spec
open Format
open Program
open Plain
open Plain_years
open Plain_input
open Plain_words
open Plain_lines

(* {1 One pixel} *)

let[@def] year_says (a : arguments) (year : int) (y : year) (r : year_result) (k : int) (j : int) =
  total_says year a.months y.aet r.aet_total && total_says year a.months y.pet r.pet_total
  && Iarray.length r.g14 = 14 && Iarray.length r.gpp12 = 12 && Iarray.length r.mai12 = 12 && Iarray.length r.rwdi12 = 12 && Iarray.length r.wue12 = 12
  && growth_says a.plain y j (item r.g14 j) && gpp_says a.again r.g14 r.gpp12 k && mai_says a.again y k r.mai12
  && rwdi_says (item r.mai12 k) (item r.rwdi12 k) && wue_says a.again y r.gpp12 r.wue12 k
  && mean_says a.least r.gpp12 r.gpp_mean && mean_says a.least r.mai12 r.mai_mean && mean_says a.least r.rwdi12 r.rwdi_mean && mean_says a.least r.wue12 r.wue_mean

let (year_says_law @ total) (a : Water.arguments_ok) (year : {y : int | 0 <= y && y <= 10_000}) (y : good_year) (r : {r : year_result | is_year a year y r}) (k : month) (j : Water.place14) :
    {u : unit | year_says a year y r k j} =
  ghost_ (arguments_good_def a; is_year_def a year y r; year_says_def a year y r k j; year_good_def y;
    let p = a.plain in let again = a.again in
    row_of_def ((gpp again) r.g14) r.gpp12; row_of_def ((mai again) y) r.mai12; row_of_def ((rwdi again) y) r.rwdi12; row_of_def (((wue again) y) r.g14) r.wue12;
    total_law year a.months y.aet; total_law year a.months y.pet;
    growth_law p y r.g14 j; gpp_law p again y r.g14 r.gpp12 k; mai_law again y r.mai12 k; rwdi_law again y r.mai12 r.rwdi12 k; wue_law p again y r.g14 r.gpp12 r.wue12 k;
    mean_law a.least r.gpp12 r.gpp_mean (fun k -> gpp_law p again y r.g14 r.gpp12 k);
    mean_law a.least r.mai12 r.mai_mean (fun k -> Water.row_at ((mai again) y) r.mai12 k; Water.mai_range again y k);
    mean_law a.least r.rwdi12 r.rwdi_mean (fun k -> rwdi_law again y r.mai12 r.rwdi12 k; rwdi_says_def (item r.mai12 k) (item r.rwdi12 k));
    mean_law a.least r.wue12 r.wue_mean (fun k -> Water.row_at (((wue again) y) r.g14) r.wue12 k; wue_range p again y r.g14 r.gpp12 k))

(* Year number [j] of the answer belongs to year number [j] of the input, and to the calendar year [first] + [j]. *)
let rec (nth_law @ total) (a : arguments) (year : int) (l : {l : year list | years_good l}) (r : {r : year_result list | are_years a year l r}) (j : {j : int | 0 <= j && j <= 1000}) :
    {u : unit | match nth_year l j, nth_result r j with
      | Some y, Some s -> year_good y && is_year a (year + j) y s
      | None, None -> true
      | _ -> false} =
  ghost_ (are_years_def a year l r; years_good_def l; nth_year_def l j; nth_result_def r j;
    match l, r with
    | _ :: later, _ :: rest -> if j = 0 then () else nth_law a (year + 1) later rest (j - 1)
    | _ -> ())

(* All of it for an answer: [n] is a year, [k] and [j] a month among the 12 and the 14, and [f] any flaw. *)
let[@def] answer_says (i : input) (r : answer option) (n : int) (k : int) (j : int) (f : flaw) =
  match r with
  | None -> true
  | Some r ->
    not (is_flaw i f) && drought_says i.given r
    && (match nth_year i.years n, nth_result r.all n with
        | Some y, Some s -> year_says i.given (i.first + n) y s k j
        | None, None -> true
        | _ -> false)

type number = {n : int | 0 <= n && n <= 1000}

let (answer_law @ total) (t : Vapour.table) (i : input) (r : {r : answer option | is_answer i r}) (n : number) (k : month) (j : Water.place14) (f : flaw) : {u : unit | answer_says i r n k j f} =
  ghost_ (is_answer_def i r; answer_says_def i r n k j f; valid_def i;
    match r with
    | None -> ()
    | Some r -> no_flaw i f; drought_law t i r; nth_law i.given i.first i.years r.all n;
      (match nth_year i.years n, nth_result r.all n with
       | Some y, Some s -> year_says_law i.given (i.first + n) y s k j; ()
       | _ -> ()); ())

(* {1 One month alone}  For what [Water.pixel] returns, which is what the program writes. *)

let rec (nth_own @ total) (t : Vapour.table) (plain : int) (l : year list) (r : {r : year_result list | Water.all_own t plain l r}) (j : {j : int | 0 <= j && j <= 1000}) :
    {u : unit | match nth_year l j, nth_result r j with Some y, Some s -> Water.are_own t plain y s.g14 14 | None, None -> true | _ -> false} =
  ghost_ (Water.all_own_def t plain l r; nth_year_def l j; nth_result_def r j;
    match l, r with _ :: later, _ :: rest -> if j = 0 then () else nth_own t plain later rest (j - 1) | _ -> ())

let[@def] same_there (r : year_result option) (s : year_result option) (k : int) = match r, s with Some r, Some s -> same_results r s k | _ -> false

(* Two pixels with the same arguments and [again] = 0. Where year [m] of one and year [n] of the other have the same
   values in month [k] and the same NDVI in the months beside it, the five results of the month are the same. *)
let (month_alone @ total) (t : Vapour.table) (i : {i : input | valid i && i.given.again = 0}) (j : {j : input | valid j && j.given === i.given}) (m : number) (n : number)
    (k : {k : month | match nth_year i.years m, nth_year j.years n with Some y, Some z -> same_month y z k | _ -> false}) :
    {u : unit | match Water.pixel t i, Water.pixel t j with
      | Some p, Some q -> same_there (nth_result p.all m) (nth_result q.all n) k
      | _ -> false} =
  ghost_ (let p = Water.pixel t i in let q = Water.pixel t j in
    is_answer_def i p; is_answer_def j q; valid_def i; valid_def j; let a = i.given in
    match p, q with
    | Some p, Some q ->
      nth_law a i.first i.years p.all m; nth_law a j.first j.years q.all n; nth_own t a.plain i.years p.all m; nth_own t a.plain j.years q.all n;
      same_there_def (nth_result p.all m) (nth_result q.all n) k;
      (match nth_year i.years m, nth_year j.years n, nth_result p.all m, nth_result q.all n with
       | Some y, Some z, Some r, Some s -> local_law t a (i.first + m) y r (j.first + n) z s k; ()
       | _ -> ()); ()
    | _ -> ())

(* {1 The program} *)

let rec (case_law @ total) (w : words) (k : int) (cases : case list) (stop : {s : int | outcome w k cases s}) (number : int) (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {u : unit | match nth_case cases c, nth_page (pages number cases) c with
      | Some x, Some p -> is_answer x.input x.answer && p === lines (number + c) x.input.first x.answer
      | None, None -> true
      | _ -> false} =
  ghost_ (outcome_def w k cases stop; nth_case_def cases c; pages_def number cases; nth_page_def (pages number cases) c;
    match cases with
    | [] -> ()
    | x :: later -> if c = 0 then () else case_law w x.next later stop (number + 1) (c - 1))

(* The whole of it for what [Program.run_in] returns:
   - the numbers of the text are [words], number [e] by number [e], and [wrong] when they end at something else;
   - pixel [c] stands where it has to, and its input is the numbers there: number [e] of the season, and of year [n]
     number [e] of row [b];
   - its answer is right in the words of plain.ml: month [k] and [j] of year [n], the drought, and no flaw [f];
   - its page is [p], whose number [q] of line [m] of year [n] is that figure under that name;
   - it goes on to the end of the text, or to words that are no pixel, and [whole] and the exit code say which. *)
let[@def] page_right (i : input) (a : answer option) (p : line list) (c : int) (n : int) (k : int) (j : int) (m : int) (q : int) (f : flaw) =
  ghost_ (answer_says i a n k j f && page_says p (1 + c) i.first a n m q)

let (run_says @ total) (text : Digits.text @ ghost)
    (s : {s : Digits.seen | Digits.onto s.back (Digits.ending s.wrong) === Digits.numbers Digits.Between text && s.count = Digits.many s.back})
    (space : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) (room : {a : int iarray | Iarray.length a = 160_001})
    (c : few) (n : number) (k : month) (j : Water.place14) (f : flaw) (m : twelve) (q : few) (b : rownum) (e : few) :
    {r : result |
      (let all = Digits.numbers Between text in
        ends_wrong all = r.wrong && (match number_at all e with Some v -> e < Iarray.length r.words && item r.words e = v | None -> Iarray.length r.words <= e))
      && case_stands r.words 0 r.cases r.stop c && stops_right r.words r.stop
      && r.whole = (r.stop = Iarray.length r.words && not r.wrong) && r.code = (if r.whole then 0 else 2)
      && message_says r.message r.whole r.stop (Iarray.length r.words) q
      && (match nth_case r.cases c, nth_page r.pages c with
          | Some x, Some p -> input_stands r.words (pixel_begins r.words 0 c) x.input e n b e && page_right x.input x.answer p c n k j m q f
          | None, None -> true
          | _ -> false)} =
  let r = Program.run_in text s space room in
  ghost_ (is_result_def text r.words r.wrong r.stop r.whole r.cases; case_law r.words 0 r.cases r.stop 1 c;
    array_law r.words r.wrong 0 (Digits.numbers Between text) e; cases_law r.words 0 r.cases r.stop c; case_stands_def r.words 0 r.cases r.stop c; stops_right_def r.words r.stop; message_law r.whole r.stop (Iarray.length r.words) q;
    let t = Vapour.table room in
    match nth_case r.cases c, nth_page r.pages c with
    | Some x, Some p ->
      input_law r.words (pixel_begins r.words 0 c) x.input e n b e; answer_law t x.input x.answer n k j f; page_law (1 + c) x.input.first x.answer n m q;
      page_right_def x.input x.answer p c n k j m q f
    | _ -> ());
  r

(* Text that spells pixels is answered to its end: when all [n] of them are there and nothing is behind them, no
   number is wrong and the exit code is 0. *)
let rec (all_there_law @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) (cases : case list) (stop : {s : int | outcome w k cases s})
    (n : {n : int | 0 <= n && pixel_begins w k n = Iarray.length w})
    (there_ : ((m : {m : int | 0 <= m && m < n}) -> {u : unit | pixel_there w (pixel_begins w k m)}) @ total) : {u : unit | stop = Iarray.length w} =
  ghost_ (outcome_def w k cases stop; pixel_begins_def w k n; pixel_ends w k; pixel_there_def w k;
    if n = 0 then ()
    else begin
      there_ 0; pixel_begins_def w k 0;
      match cases with
      | [] -> ()
      | x :: later -> all_there_law w x.next later stop (n - 1) (fun m -> there_ (m + 1); pixel_begins_def w k (m + 1))
    end)
[@@decreases let n : int = n in n]

type 'a because = { result : result; it : 'a option @@ ghost }

(* And a page that says "refused" has something in its input that is the reason. *)
let (run_refused @ total) (text : Digits.text @ ghost)
    (s : {s : Digits.seen | Digits.onto s.back (Digits.ending s.wrong) === Digits.numbers Digits.Between text && s.count = Digits.many s.back})
    (space : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) (room : {a : int iarray | Iarray.length a = 160_001})
    (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {b : flaw because | match nth_case b.result.cases c with
      | Some { input; answer = None; _ } -> (match b.it with Some f -> is_flaw input f | None -> false)
      | _ -> true} =
  let result = Program.run_in text s space room in
  { result; it = ghost_ (is_result_def text result.words result.wrong result.stop result.whole result.cases; case_law result.words 0 result.cases result.stop 1 c;
    match nth_case result.cases c with
    | Some x -> is_answer_def x.input x.answer; (match x.answer with None -> Some (flaw_of x.input) | Some _ -> None)
    | None -> None) }

(* {1 What run.ml calls} *)

(* The characters that are written for a line are read back as its numbers, and are one line. *)
let (show_says @ total) (l : int list) : {t : Digits.text | Digits.numbers Between t === listed l && one_line t} =
  let t = Program.show l in ghost_ (tail_law l; tail_one_line l); t

(* When [Program.run] returns, it is what [run_in] promises, for the text that it was given. *)
let run_is (text : Digits.text) :
    {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === pages 1 r.cases && r.message === notice r.whole r.stop (Iarray.length r.words)
      && r.code = (if r.whole then 0 else 2)} = Program.run text
