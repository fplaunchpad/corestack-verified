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

(* {1 Which number is which}  In words from place [k] on that spell a year whose rows have the right lengths,
   each row begins with its length, and the class is number 116. *)

let[@def] begins (r : int) = if r < 2 then 13 * r else 26 + 15 * (r - 2)

type offset = {m : int | 0 <= m && m < 14}

let[@def] year_stands (w : words @ immutable total) (k : int) (y : year) (r : int) (m : int) =
  year_end w k = k + 117 && item w (k + 116) = y.kind
  && item w (k + begins r) = wide r && (wide r <= m || item w (k + begins r + 1 + m) = item (row_of_year y r) m)

let (row_stands @ total) (w : words) (k : int) (n : {n : int | n = 12 || n = 14}) (a : {a : row | row_is w k a && Iarray.length a = n && 0 <= row_end w k}) (m : offset) :
    {u : unit | row_end w k = k + 1 + n && item w k = n && 0 <= k && k < Iarray.length w && (n <= m || item w (k + 1 + m) = item a m)} =
  ghost_ (row_is_def w k a; row_ends_at w k; if m < n then row_at w k a m else ())

type lengths_right = {y : year | Iarray.length y.aet = 12 && Iarray.length y.pet = 12 && Iarray.length y.ndvi = 14 && Iarray.length y.sun = 14 && Iarray.length y.warm = 14
  && Iarray.length y.cold = 14 && Iarray.length y.damp = 14 && Iarray.length y.press = 14}

let (year_stands_law @ total) (w : words) (k : int) (y : {y : lengths_right | spells_year w k y && 0 <= year_end w k}) (r : rownum) (m : offset) : {u : unit | year_stands w k y r m} =
  ghost_ (spells_year_def w k y; year_end_def w k; year_stands_def w k y r m; begins_def r; wide_def r; row_of_year_def y r;
    let k1 = row_end w k in let k2 = row_end w k1 in let k3 = row_end w k2 in let k4 = row_end w k3 in
    let k5 = row_end w k4 in let k6 = row_end w k5 in let k7 = row_end w k6 in
    row_ends_at w k; row_ends_at w k1; row_ends_at w k2; row_ends_at w k3; row_ends_at w k4; row_ends_at w k5; row_ends_at w k6; row_ends_at w k7;
    row_stands w k 12 y.aet m; row_stands w k1 12 y.pet m; row_stands w k2 14 y.ndvi m; row_stands w k3 14 y.sun m;
    row_stands w k4 14 y.warm m; row_stands w k5 14 y.cold m; row_stands w k6 14 y.damp m; row_stands w k7 14 y.press m)

(* The other way round: words with these lengths in these places are a year, and are not refused by the reader. *)
let (year_is_read @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w && 117 <= Iarray.length w - k})
    (right : ((r : rownum) -> {u : unit | item w (k + begins r) = wide r}) @ total) : {u : unit | year_end w k = k + 117} =
  ghost_ (year_end_def w k;
    let s (r : rownum) (at : {a : int | a = k + begins r}) : {u : unit | row_end w at = at + 1 + (if r < 2 then 12 else 14)} = right r; begins_def r; wide_def r; row_ends_at w at in
    begins_def 0; begins_def 1; begins_def 2; begins_def 3; begins_def 4; begins_def 5; begins_def 6; begins_def 7;
    s 0 k; s 1 (k + 13); s 2 (k + 26); s 3 (k + 41); s 4 (k + 56); s 5 (k + 71); s 6 (k + 86); s 7 (k + 101))

(* The years one after another: number [j] begins 117 [j] places after the first. *)
let rec (years_are_read @ total) (w : words) (n : {n : int | 0 <= n && n <= 1_000_000_000}) (k : {k : int | 0 <= k && k <= Iarray.length w && 117 * n <= Iarray.length w - k})
    (right : ((j : {j : int | 0 <= j && j < n}) -> (r : rownum) -> {u : unit | item w (k + 117 * j + begins r) = wide r}) @ total) : {u : unit | years_end w n k = k + 117 * n} =
  ghost_ (years_end_def w n k;
    if n = 0 then () else begin
      year_is_read w k (fun r -> right 0 r);
      let next = k + 117 in
      years_are_read w (n - 1) next (fun j r -> right (j + 1) r) end)
[@@decreases let n : int = n in n]

(* So a pixel with [c] numbers in its season and [n] years takes 11 + c + 117 n numbers and is not refused by the reader. *)
let (pixel_is_read @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) (c : {c : int | 0 <= c && c <= 1_000_000_000}) (n : {n : int | 0 <= n && n <= 1_000_000_000 && 11 + c + 117 * n <= Iarray.length w - k
      && item w (k + 9) = c && item w (k + 10 + c) = n})
    (right : ((j : {j : int | 0 <= j && j < n}) -> (r : rownum) -> {u : unit | item w (k + 11 + c + 117 * j + begins r) = wide r}) @ total) :
    {u : unit | input_end w k = k + 11 + c + 117 * n} =
  ghost_ (input_end_def w k; row_ends_at w (k + 9); let first = k + 11 + c in years_are_read w n first (fun j r -> right j r))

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

let[@def] rec nth_case (l : case list) (c : int) : case option = match l with [] -> None | x :: later -> if c = 0 then Some x else nth_case later (c - 1)
let[@def] rec nth_page (l : line list list) (c : int) : line list option = match l with [] -> None | x :: later -> if c = 0 then Some x else nth_page later (c - 1)

let rec (case_law @ total) (w : words) (k : int) (cases : case list) (stop : {s : int | outcome w k cases s}) (number : int) (c : {c : int | 0 <= c && c <= 1_000_000_000}) :
    {u : unit | match nth_case cases c, nth_page (pages number cases) c with
      | Some x, Some p -> is_answer x.input x.answer && p === lines (number + c) x.input.first x.answer
      | None, None -> true
      | _ -> false} =
  ghost_ (outcome_def w k cases stop; nth_case_def cases c; pages_def number cases; nth_page_def (pages number cases) c;
    match cases with
    | [] -> ()
    | x :: later -> if c = 0 then () else case_law w x.next later stop (number + 1) (c - 1))

(* Page [c] of what is written has the lines of an answer that is right in all these words. *)
let (run_says @ total) (text : Digits.text @ ghost)
    (s : {s : Digits.seen | Digits.onto s.back (Digits.ending s.wrong) === Digits.numbers Digits.Between text && s.count = Digits.many s.back})
    (space : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) (room : {a : int iarray | Iarray.length a = 160_001})
    (c : {c : int | 0 <= c && c <= 1_000_000_000}) (n : number) (k : month) (j : Water.place14) (f : flaw) :
    {r : result | match nth_case r.cases c, nth_page r.pages c with
      | Some x, Some p -> answer_says x.input x.answer n k j f && p === lines (1 + c) x.input.first x.answer
      | None, None -> true
      | _ -> false} =
  let r = Program.run_in text s space room in
  ghost_ (is_result_def text r.words r.wrong r.stop r.whole r.cases; case_law r.words 0 r.cases r.stop 1 c;
    let t = Vapour.table room in
    match nth_case r.cases c with Some x -> answer_law t x.input x.answer n k j f | None -> ());
  r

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

(* {1 The lines, written out}  For an answer with one year. *)

let (row12 @ total) (a : row) : {u : unit | places a 12 0 === [item a 0; item a 1; item a 2; item a 3; item a 4; item a 5; item a 6; item a 7; item a 8; item a 9; item a 10; item a 11]} =
  ghost_ (places_def a 12 0; places_def a 12 1; places_def a 12 2; places_def a 12 3; places_def a 12 4; places_def a 12 5; places_def a 12 6; places_def a 12 7; places_def a 12 8;
    places_def a 12 9; places_def a 12 10; places_def a 12 11; places_def a 12 12)

let (written_out @ total) (n : int) (first : int) (r : year_result) (period : int) (intensity : int) :
    {u : unit | lines n first (Some { all = [r]; return_period = period; drought_intensity = intensity }) === [
        { name = "pixel"; numbers = [n] }; { name = "return_period"; numbers = [period] }; { name = "intensity"; numbers = [intensity] };
        { name = "year"; numbers = [first] }; { name = "aet"; numbers = [r.aet_total] }; { name = "pet"; numbers = [r.pet_total] };
        { name = "g"; numbers = places r.g14 14 0 }; { name = "gpp"; numbers = places r.gpp12 12 0 }; { name = "mai"; numbers = places r.mai12 12 0 };
        { name = "rwdi"; numbers = places r.rwdi12 12 0 }; { name = "wue"; numbers = places r.wue12 12 0 };
        { name = "gpp_mean"; numbers = [r.gpp_mean] }; { name = "mai_mean"; numbers = [r.mai_mean] }; { name = "rwdi_mean"; numbers = [r.rwdi_mean] }; { name = "wue_mean"; numbers = [r.wue_mean] } ]
      && lines n first None === [{ name = "pixel"; numbers = [n] }; { name = "refused"; numbers = [] }]} =
  ghost_ (lines_def n first (Some { all = [r]; return_period = period; drought_intensity = intensity }); lines_def n first None; year_lines_def first [r]; year_lines_def (first + 1) [])
