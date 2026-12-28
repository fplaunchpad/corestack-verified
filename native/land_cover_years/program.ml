(* One line of text in, one line of text out. *)
open Words

(* The numbers of the text, from those found by [Digits.scan], the last of them first. *)
let rec (gather @ total) (back : int list) (l : Digits.numbers @ ghost) (after : {w : int list | all_numbers l === Some w}) :
    {o : int list option | o === all_numbers (Digits.onto back l)} =
  ghost_ (Digits.onto_def back l);
  match back with
  | [] -> Some after
  | v :: before -> ghost_ (all_numbers_def (Digits.Number (v, l))); gather before (ghost_ (Digits.Number (v, l))) (v :: after)

let rec (none @ total) (back : int list) (l : {l : Digits.numbers | all_numbers l === None}) : {u : unit | all_numbers (Digits.onto back l) === None} =
  Digits.onto_def back l;
  match back with [] -> () | v :: before -> all_numbers_def (Digits.Number (v, l)); none before (Digits.Number (v, l))

let (numbers_of @ total) (text : Digits.text) : {o : int list option | o === all_numbers (Digits.numbers Digits.Between text)} =
  let s = Digits.scan text in
  ghost_ (Digits.ending_def s.wrong; all_numbers_def Digits.End; all_numbers_def Digits.Wrong);
  if s.wrong then begin ghost_ (none s.back Digits.Wrong); None end else gather s.back (ghost_ Digits.End) []

let (answer_of @ total) (c : case) : {s : said | s === answer_to c} =
  ghost_ (answer_to_def c);
  let one (o : int option) : {s : said | s === one_number o} = ghost_ (one_number_def o); match o with None -> Refused | Some c -> Numbers [c] in
  match c with
  | Merge (m, crop) -> one (Merge.run m crop)
  | Extended (year, of_2017, own, crop) -> one (Merge.run_extended year of_2017 own crop)
  | Old (last, crop) -> one (Merge.run_old last crop)
  | Version_3 (g, h) -> (match Three.correct g h with None -> Refused | Some l -> Numbers l)
  | Version_4 (r, h) -> (match Years.correct r h with None -> Refused | Some o -> Numbers (append o.classes o.status))

let rec (join @ total) (l : int list) : {t : Digits.text | t === joined l} =
  ghost_ (joined_def l);
  match l with [] -> [] | [v] -> Digits.write (Bigint.of_int v) [] | v :: later -> Digits.write (Bigint.of_int v) (32 :: join later)

let (line @ total) (text : Digits.text) : {o : Digits.text | o === Words.line text} =
  ghost_ (line_def text);
  let w = numbers_of text in
  ghost_ (said_def w);
  let s = (match w with None -> Unread | Some w -> match read w with None -> Unread | Some c -> answer_of c) in
  ghost_ (as_text_def s);
  match s with Numbers l -> join l | Unread | Refused -> as_text s
