(* The whole program: from the characters of the input to those of the output, one number after the other. *)
open Text_spec
module View = Vox_string_view

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (line_end_def (View.contents s) i; at_def (View.contents s) i);
  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* [written] in numbers of the machine where they are large enough. *)
let rec (few_digits @ total) (v : {v : int | 0 <= v}) (rest : text) : {t : text | t === digits (Bigint.of_int v) rest} =
  ghost_ (digits_def (Bigint.of_int v) rest; last_digit_def (Bigint.of_int v));
  let c = 48 + Int.Refined.rem v 10 in
  if v < 10 then c :: rest else few_digits (Int.Refined.div v 10) (c :: rest)
[@@decreases let v : int = v in v]
let (write @ total) (v : Bigint.t) (rest : text) : {t : text | t === written v rest} =
  ghost_ (written_def v rest);
  match Bigint.to_int_opt v with
  | Some n when 0 <= n -> few_digits n rest
  | Some n when -4_611_686_018_427_387_904 < n -> 45 :: few_digits (-n) rest
  | _ -> written v rest

(* The numbers of the line in hand that are not given out, and where the next line begins. *)
type place = { todo : Bigint.t list; from : int }
type step = Done | Piece of text * place
let[@def transparent] is_place (b : characters) (p : place) = 0 <= p.from && p.from <= Iarray.length b
(* All that is to come. *)
let[@def] to_come (b : characters) (p : place) : text = let later = together (answers (lines_from b p.from)) in match p.todo with [] -> later | l -> append (line_of l) later
let (first @ total) (s : string) : {p : place | is_place (View.contents s) p && p.from = 0 && p.todo === []} = { todo = []; from = 0 }

(* The next number with the blank or the line feed behind it. *)
let (say @ total) (b : characters @ ghost) (v : Bigint.t) (later : Bigint.t list) (from : {i : int | 0 <= i && i <= Iarray.length b}) :
    {r : step | match r with Done -> false | Piece (t, p) -> to_come b { todo = v :: later; from } === append t (to_come b p) && is_place b p && p.from = from && p.todo === later} =
  let p = { todo = later; from } in
  let t = (match later with [] -> write v [ 10 ] | _ -> write v [ 32 ]) in
  ghost_ (to_come_def b { todo = v :: later; from }; to_come_def b p; line_of_def (v :: later);
    let rest = together (answers (lines_from b from)) in
    match later with [] -> () | _ -> let l = line_of later in append_def [] l; append_def [ 32 ] l; Text_laws.written_end v [ 32 ] l; Text_laws.append_join (written v [ 32 ]) l rest);
  Piece (t, p)

(* What was to come is the piece that is given out and then what is to come after it, and nothing is lost at the end. *)
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p}) :
    {r : step | match r with
      | Done -> to_come (View.contents s) p === []
      | Piece (t, later) -> to_come (View.contents s) p === append t (to_come (View.contents s) later) && is_place (View.contents s) later
          && (p.from < later.from || (p.from = later.from && (match p.todo with [] -> false | _ :: rest -> later.todo === rest)))} =
  let b = ghost_ (View.contents s) in
  match p.todo with
  | v :: later -> say b v later p.from
  | [] ->
    let i = p.from in
    ghost_ (to_come_def b p; lines_from_def b i; answers_def (lines_from b i); together_def (answers (lines_from b i)));
    if i < View.length s then begin
      let e = end_of s i in
      let a = Replies.quick_reply (Scan.line_numbers s i e) in
      let from = if e < View.length s then e + 1 else e in
      ghost_ (answer_line_def (chars b i e); line_end_def b i; lines_from_def b (e + 1); lines_from_def b (Iarray.length b); to_come_def b { todo = a; from });
      match a with [] -> Done | v :: later -> say b v later from
    end else Done
