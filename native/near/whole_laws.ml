(* The whole program, from the characters of the input to those of the output: one line is given out for each line of the input, in
   the same order, and each says what is right for the line it answers. *)
open Text_spec
open Text_laws
open Plain_shapes
open Plain_answers
module Big = Bigint

(* {1 One line}  [t] is a line of the input and [l] are the numbers of the line that is given out for it.

   1 alone: some word is no number. 2 alone: the line is no question by its places. Another number alone is why the question is refused,
   and 0 stands before the numbers of an answer. [read] are the numbers of [t], and [asked] is the question whose numbers stand at the
   places that plain_places.ml gives them. [n] names a body, a watershed and a feature. [which] says any number of the question and
   [at] is any place of a fault: like all of [line_others] they are ghost in the laws, so what is shown is the same for all of them. *)

type line_proof = { read : Big.t list; asked : Question_spec.question; shows : fault_place; row : proof }
type line_others = { which : Plain_places.which; at : fault_place; o : others }
let[@def] line_says (t : text) (l : Big.t list) (n : numbers) (p : line_proof) (x : line_others) : bool @ ghost = ghost_ (
  match l with
  | [] -> false
  | first :: answer ->
    if Big.equal first 1Z then answer === [] && some_bad (cut t)
    else
      are_numbers (cut t) p.read
      && (if Big.equal first 2Z then answer === [] && not (Plain_places.is_question p.read)
          else
            Plain_places.is_question p.read && Question_spec.read p.read === Some p.asked && Plain_places.stands p.read p.asked x.which && run_refused p.asked first p.shows x.at
            && (if Big.equal first 0Z then says p.asked answer n p.row x.o else answer === [])))

let no_fault : fault_place = { n = 0Z; which = 0Z; i = 0Z }
let blank_question = Question_spec.Drainage { d_unit = 0Z; lines = []; d_bodies = [] }
let (line_told @ total) (t : text) (n : numbers) (x : line_others @ ghost) : {p : line_proof | line_says t (Question_spec.reply (numbers_of (cut t))) n p x} @ real =
  let l = numbers_of (cut t) in let r = ghost_ (Question_spec.reply l) in
  ghost_ (numbers_told (cut t); Question_spec.reply_def l);
  let blank = { read = []; asked = blank_question; shows = no_fault; row = Told.blank_proof } in
  match l with
  | None -> ghost_ (line_says_def t r n blank x); blank
  | Some v ->
    (match Question_spec.read v with
     | None ->
       let p = { blank with read = v } in
       ghost_ (Place_laws.read_stands v x.which; line_says_def t r n p x); p
     | Some q ->
       ghost_ (Place_laws.read_stands v x.which; Place_laws.read_filled v);
       let w = Told.run_told q (ghost_ x.at) in let f = Question_spec.fault q in
       let z = (if Big.equal f 0Z then Told.answer_told q n (ghost_ x.o) else Told.blank_proof) in
       let p = { read = v; asked = q; shows = w; row = z } in
       ghost_ (Question_spec.fault_def q; line_says_def t r n p x); p)

(* {1 All lines} *)

let[@def] rec feeds (t : text) : Big.t = match t with [] -> 0Z | c :: later -> if c = 10 then Big.add 1Z (feeds later) else feeds later
let rec (feeds_append @ total) (a : text) (b : text) : {u : unit | Big.equal (feeds (append a b)) (Big.add (feeds a) (feeds b))} =
  append_def a b; feeds_def a; feeds_def (append a b); match a with [] -> () | _ :: later -> feeds_append later b
let rec (one_feed @ total) (place : int) (t : {t : text | neat place t}) : {u : unit | Big.equal (feeds t) 1Z} =
  neat_def place t; feeds_def t; feeds_def [];
  match t with
  | [] -> ()
  | c :: rest ->
    if c = 10 then () else one_feed (if c = 32 then 0 else if c = 45 then 1 else if c = 48 then (if place = 0 then 3 else 2) else 2) rest
let rec (join_three @ total) (a : text) (b : text) (c : text) : {u : unit | append (append a b) c === append a (append b c)} =
  append_def a b; append_def a (append b c); append_def (append a b) c; match a with [] -> () | _ :: later -> join_three later b c

let[@def] rec count (l : text list) : Big.t = match l with [] -> 0Z | _ :: rest -> Big.add 1Z (count rest)
let (answer_is @ total) (t : text) : {u : unit | answer_line t === line_of (Question_spec.reply (numbers_of (cut t))) && is_line_of (Question_spec.reply (numbers_of (cut t))) (answer_line t) (spoken (Question_spec.reply (numbers_of (cut t))))} =
  let l = Question_spec.reply (numbers_of (cut t)) in
  answer_line_def t; Question_spec.reply_def (numbers_of (cut t)); written_told l
let rec (as_many @ total) (l : text list) : {u : unit | Big.equal (feeds (answers l)) (count l)} =
  answers_def l; count_def l; feeds_def [];
  match l with
  | [] -> ()
  | t :: rest -> let r = Question_spec.reply (numbers_of (cut t)) in answer_is t; is_line_of_def r (answer_line t) (spoken r); one_feed 0 (answer_line t); feeds_append (answer_line t) (answers rest); as_many rest

type parts = { before : text; line : text; bare : text; after : text; numbers : Big.t list }
(* [out] has [i] lines and then [line], which is [bare] and a line feed, says the numbers, and is right for the line [t] of the input. *)
let[@def] answers_line (out : text) (i : Big.t) (t : text) (n : numbers) (s : parts) (p : line_proof) (x : line_others) : bool @ ghost = ghost_ (
  out === append s.before (append s.line s.after) && Big.equal (feeds s.before) i && is_line_of s.numbers s.line s.bare && line_says t s.numbers n p x)

type found_line = { s : parts; p : line_proof }
let rec (line_at @ total) (l : text list) (i : Big.t) (n : numbers) (x : line_others @ ghost) :
    {r : found_line | match item l i with Some t -> answers_line (answers l) i t n r.s r.p x | None -> true} @ real =
  ghost_ (answers_def l; item_def l i);
  match l with
  | [] -> { s = { before = []; line = []; bare = []; after = []; numbers = [] }; p = { read = []; asked = blank_question; shows = no_fault; row = Told.blank_proof } }
  | t :: rest ->
    let here = answer_line t in
    let r = Question_spec.reply (numbers_of (cut t)) in
    ghost_ (answer_is t);
    if Big.equal i 0Z then begin
      let s = { before = []; line = here; bare = spoken r; after = answers rest; numbers = r } in let p = line_told t n x in
      ghost_ (answers_line_def (answers l) i t n s p x; append_def [] (append here (answers rest)); feeds_def []); { s; p } end
    else begin
      let y = line_at rest (Big.sub i 1Z) n x in
      let s = { y.s with before = append here y.s.before } in
      ghost_ (match item rest (Big.sub i 1Z) with
        | Some u ->
          answers_line_def (answers rest) (Big.sub i 1Z) u n y.s y.p x; answers_line_def (answers l) i u n s y.p x; join_three here y.s.before (append y.s.line y.s.after); feeds_append here y.s.before;
          is_line_of_def r here (spoken r); one_feed 0 here
        | None -> ());
      { s; p = y.p }
    end

(* {1 The program}  For any characters [b], and any line number [i]: the output has as many lines as the input, and where the input has
   a line [i], line [i] of the output is right for it. [lines] are the lines of the input: glued together they are the input. *)

let[@def] program_says (b : characters) (out : text) (lines : text list) (i : Big.t) (n : numbers) (r : found_line) (x : line_others) : bool @ ghost = ghost_ (
  cut_into b lines && Big.equal (feeds out) (count lines) && (match item lines i with Some t -> answers_line out i t n r.s r.p x | None -> true))
let (output_told @ total) (b : characters) (i : Big.t) (n : numbers) (x : line_others @ ghost) : {r : found_line | program_says b (output b) (lines_from b 0) i n r x} @ real =
  let l = lines_from b 0 in
  let r = line_at l i n x in ghost_ (output_def b; cut_told b; as_many l; program_says_def b (output b) l i n r x); r
