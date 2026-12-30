(* From any right answer back to the input: it is 0 and what figure_plain.ml says of the figures, and each figure is what [fits] says of the rows and names of its watershed. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Figure_plain
open Place_laws
open Stand_laws
open Refuse_laws
open Reduce_laws
open Kind_laws
open Engine_laws

(* {1 The columns of a figure in a question} *)

let rec (years_even @ total) (h : here) (last : t) (k : word list) (x : {x : cell list list | from_year h 1Z last k x}) : {u : unit | each_has last x} =
  from_year_def h 1Z last k x; each_has_def last x; match k, x with _ :: k, r :: more -> Fit_laws.count_is_many r; years_even h last k more | _ -> ()
let (figure_even @ total) (k : question) (h : {h : here | is_watershed k h}) (p : t) (f : {f : wanted | is_wanted_at k.l p f && not (Lines_plain.bad_wanted k.l p) && Plain.number_at k.l p <> 8Z}) :
    {u : unit | is_even (own_in k h) f && number f.kind = Plain.number_at k.l p && 0Z <= number f.gaps && number f.gaps <= 1Z} =
  let own = own_in k h in let l = k.l in let kind = Plain.number_at l p in is_question_def k; let x = { h; p; f; q = k.q } in is_figure_here_def x; is_even_def own f; is_wanted_at_def l p f; Lines_plain.bad_wanted_def l p; argument_is l p 1Z 8Z; argument_is l (p + 1Z) 0Z 1Z;
  if kind = 5Z || kind = 6Z then begin
    first_column x; let c = f.columns in let i = p + 4Z in let one = Plain.number_at l i in Fit_laws.columns_are c; Fit_laws.row_in_is h.rows_ one; Fit_laws.rows_in_is h.rows_ c; has_a_year l one; row_is_here h one; let row = row_in h.rows_ one in Fit_laws.count_is_many row; words_def c;
    if kind = 5Z then begin let last = Lines_plain.years_in l one in first_year h last i c; years_even h last c (rows_at h.rows_ c) end else many_def row end
  else ()

(* {1 A watershed further on} *)

let rec (here_at @ total) (k : question) (x : {x : left | is_left k x}) (i : {i : t | 0Z <= i && x.w_ + i <= Plain.number_at k.l 2Z}) : {u : unit | is_watershed k { l = k.l; w = x.w_ + i; rows_ = rows_of_it i x.columns; names_ = names_of_it i x.names }} =
  left_step k x; if i = 0Z then begin Figure_laws.rows_first x.columns; Figure_laws.names_first x.names end else begin here_at k (later_of x) (i - 1Z); Figure_laws.rows_go_on i x.columns; Figure_laws.names_go_on i x.names end
[@@decreases if i <= 0Z then 0Z else i]
let rec (entries_agree @ total) (x : entry list) (i : t) : {u : unit | entry_number x i === entry_at x i} = entry_number_def x i; entry_at_def x i; match x with [] -> () | _ :: more -> entries_agree more (i - 1Z)
let rec (wanted_agree @ total) (f : wanted list) (i : t) : {u : unit | wanted_number i f === wanted_in f i} = wanted_number_def i f; wanted_in_def f i; match f with [] -> () | _ :: more -> wanted_agree more (i - 1Z)

(* {1 A question that is not refused} *)

let[@def] is_answered (l : word list) (a : t option list) : bool = Rule_plain.is_engine l && Rule_plain.right l a && Plain.gives a 0Z 0Z
let[@def transparent] question_of (l : word list) (x : asked) : question = { l; lists = x.q.lists_; wanted = x.q.wanted_; q = { unrated = x.unrated_; crit = x.crit_; values = x.q.values_ }; unknown = x.unknown }
let[@def transparent] start_of (x : asked) : left = { w_ = 1Z; columns = x.q.columns_; names = x.q.names_ }

let[@def transparent] counts_of (l : word list) : counts = { some_c = Plain.number_at l 6Z; some_n = Plain.number_at l 7Z; some_v = Plain.number_at l 8Z; some_f = Plain.number_at l 9Z; some_p = Plain.number_at l 10Z }

(* An answered line asks one thing, and the answer is 0 and the answer of the definition. *)
let (asked_is @ total) (l : word list) (a : {a : t option list | is_answered l a}) (x : {x : asked | is_asked l x}) :
    {u : unit | a === Some 0Z :: engine_answer x.unknown x.q.table (engine_figures x.w x.unrated_ x.crit_ x.q) && 0Z <= x.unknown && x.unknown <= 1Z && right_arguments (counts_of l) x.q && 11Z <= Plain.amount l && 0Z <= x.w && x.w <= 100_000Z
      && x.w = Plain.number_at l 2Z && x.unknown = Plain.number_at l 3Z && x.unrated_ = Plain.number_at l 4Z && x.crit_ = Plain.number_at l 5Z && engine_of x.w (counts_of l) (rest_at l 11Z) === Some x.q} =
  is_answered_def l a; is_asked_def l x; Rule_laws.reply_is_right l; let r = Question_spec.reply l in Rule_laws.one_answer l a r; Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z; refuse_def 2Z; refuse_def 11Z; refuse_def 12Z; refuse_def 13Z; Question_spec.reply_def l; engine_reply_def l; Rule_plain.is_engine_def l; Rule_laws.first_words l; amount_up l;
  rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; word_is l 2Z; word_is l 3Z; word_is l 4Z; word_is l 5Z; header l (rest_at l 3Z); step l 3Z; step l 4Z; step l 5Z;
  match l with
  | _ :: _ :: w :: rest ->
    is_from_to_def 0Z w 100_000Z; number_def w;
    (match rest with
     | unknown :: unrated :: crit :: _ -> is_from_to_def 0Z unknown 1Z; number_def unknown; number_def unrated; number_def crit
     | _ -> ())
  | _ -> ()
let (question_is @ total) (l : word list) (a : {a : t option list | is_answered l a}) (x : {x : asked | is_asked l x}) : {u : unit | is_question (question_of l x) && is_left (question_of l x) (start_of x) && are_figures l x.q.wanted_} =
  asked_is l a x; is_answered_def l a; Rule_plain.right_def l a; Rule_plain.engine_right_def l a; let why (w : t) : {u : unit | w = 0Z || not (Plain.alone a w)} = Plain.alone_def a w; Plain.gives_def a 0Z w; Plain.gives_def a 0Z 0Z in why 2Z; why 11Z; why 12Z; why 13Z;
  Plain.settled_def (Lines_plain.can_be_read l) (Lines_plain.engine_argument l) (Lines_plain.engine_size l) (Lines_plain.engine_range l) (Patterns_plain.engine_says l a) a; Lines_plain.can_be_read_def l; Lines_plain.parts_stand_def l;
  Lines_plain.is_length_def l 6Z; Lines_plain.is_length_def l 7Z; Lines_plain.is_length_def l 8Z; Lines_plain.is_length_def l 9Z; Lines_plain.is_length_def l 10Z; lengths_right_def l; engine_read l; counts_in_def l;
  let q = x.q in arguments_are l q; sizes_are l q; ranges_are l q; places_ahead l; Lines_plain.engine_argument_def l; Lines_plain.engine_size_def l; Lines_plain.engine_range_def l; is_read_as_def l q; is_question_def (question_of l x); is_left_def (question_of l x) (start_of x);
  if x.w = 0Z then () else begin Lines_plain.all_names_there_def l; named_first l (Lines_plain.names_at l) q.names_ end
(* An answered line asks something. *)
let (asks_one @ total) (l : word list) (a : {a : t option list | is_answered l a}) : {x : asked | is_asked l x} = ghost_ (
  is_answered_def l a; Rule_laws.reply_is_right l; let r = Question_spec.reply l in Rule_laws.one_answer l a r; Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z; refuse_def 2Z; refuse_def 11Z; refuse_def 12Z; refuse_def 13Z; Question_spec.reply_def l; engine_reply_def l; match l with
  | _ :: _ :: w :: rest ->
    number_def w; is_from_to_def 0Z w 100_000Z;
    (match rest with unknown :: unrated :: crit :: _ -> is_from_to_def 0Z unknown 1Z; is_from_to_def 0Z unrated 1Z; is_from_to_def 0Z crit 1_000_000_000Z | _ -> ())
  | _ -> ());
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some unknown) :: Word (Some unrated) :: Word (Some crit) :: Word (Some some_c) :: Word (Some some_n) :: Word (Some some_v) :: Word (Some some_f) :: Word (Some some_p) :: rest ->
    (match engine_of w { some_c; some_n; some_v; some_f; some_p } rest with
     | Some q -> let x = { w; unknown; unrated_ = unrated; crit_ = crit; q } in ghost_ (is_asked_def l x); x
     | None -> { w; unknown; unrated_ = unrated; crit_ = crit; q = { columns_ = []; names_ = []; lists_ = No_lists; values_ = []; wanted_ = []; table = [] } })
  | _ -> { w = 0Z; unknown = 0Z; unrated_ = 0Z; crit_ = 0Z; q = { columns_ = []; names_ = []; lists_ = No_lists; values_ = []; wanted_ = []; table = [] } }
(* The answer is 0 and what is said of the figures. *)
let (answer_from @ total) (l : word list) (a : {a : t option list | is_answered l a}) (x : {x : asked | is_asked l x}) : {u : unit | a === Some 0Z :: said_in_all x.unknown x.q.table (engine_figures x.w x.unrated_ x.crit_ x.q)} =
  asked_is l a x; Figure_laws.answer_told x.unknown x.w x.unrated_ x.crit_ (counts_of l) x.q
let (is_read_figures @ total) (l : word list) (w : {w : wanted list | are_figures l w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) (q : given) (own : own) :
    {u : unit | let p = Lines_plain.wanted_at l f in entry_at (figures_of q own w) f === figure_of q own (wanted_in w f) && is_wanted_at l p (wanted_in w f) && not (Lines_plain.bad_wanted l p)} =
  figure_there l q own (Lines_plain.wanteds_at l) w f; Lines_plain.wanted_at_def l f
let (one_figure @ total) (l : word list) (a : {a : t option list | is_answered l a}) (x : {x : asked | is_asked l x}) (i : {i : t | 0Z <= i && i < x.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = wanted_number f x.q.wanted_ in let own = own_of_it x i in figure_asked x i f === figure_of (given_of x) own g && 1Z <= number g.kind && number g.kind <= 8Z && (number g.kind = 8Z || (is_even own g && 0Z <= number g.gaps && number g.gaps <= 1Z))} =
  asked_is l a x; question_is l a x; let k = question_of l x in let q = x.q in is_question_def k; let h = { l; w = 1Z + i; rows_ = rows_of_it i q.columns_; names_ = names_of_it i q.names_ } in here_at k (start_of x) i; engine_figures_def x.w x.unrated_ x.crit_ q; own_of_it_def x i; given_of_def x; figure_asked_def x i f;
  Figure_laws.stands_alone k.q q.lists_ q.wanted_ 1Z x.w q.columns_ q.names_ i; let own = own_in k h in let e = figures_of k.q own q.wanted_ in entries_agree e f; wanted_agree q.wanted_ f; is_read_figures l q.wanted_ f k.q own;
  let p = Lines_plain.wanted_at l f in let g = wanted_in q.wanted_ f in is_wanted_at_def l p g; Lines_plain.bad_wanted_def l p; argument_is l p 1Z 8Z; if Plain.number_at l p = 8Z then () else figure_even k h p g
(* Each figure of the kinds 1 to 7 is what [fits] says of what the watershed has. *)
let (numbers_fit @ total) (l : word list) (a : {a : t option list | is_answered l a}) (x : {x : asked | is_asked l x}) (i : {i : t | 0Z <= i && i < x.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = wanted_number f x.q.wanted_ in number g.kind = 8Z || fits (given_of x) (own_of_it x i) g (figure_asked x i f)} =
  one_figure l a x i f; let g = wanted_number f x.q.wanted_ in if number g.kind = 8Z then () else Fit_laws.figure_fits (given_of x) (own_of_it x i) g
(* A figure of villages: a condition [c] on it, whatever its limit, holds exactly when one village of the list has an amount that meets it. Without a list it is missing. *)
let (villages_fit @ total) (l : word list) (a : {a : t option list | is_answered l a}) (x : {x : asked | is_asked l x}) (i : {i : t | 0Z <= i && i < x.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) (c : condition) :
    {u : unit | let g = wanted_number f x.q.wanted_ in number g.kind <> 8Z || (let values = values_at x.q.values_ (first_of g.columns) in match list_at x.q.lists_ (1Z + i), figure_asked x i f with
      | Listed e, Any v -> one_meets c v === one_village_meets values c e && one_silent v === one_village_silent values e
      | Unlisted r, Absent s -> r = s && r <> 0Z
      | _ -> false)} =
  one_figure l a x i f; own_of_it_def x i; given_of_def x; let g = wanted_number f x.q.wanted_ in let own = own_of_it x i in figure_of_def (given_of x) own g; let values = values_at x.q.values_ (first_of g.columns) in village_figure_def values own.villages; list_at_def x.q.lists_ (1Z + i);
  match own.villages with Unlisted _ -> () | Listed e -> Value_laws.villages_told values c e
