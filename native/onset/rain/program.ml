(* The program, from the characters of the input to the lines of the output and their characters. *)
open Numbers
open Common_spec

(* The first number of the file says which question it is: the section of the rule, and 61 for the first step of section 6. Definition. *)
let[@def] output (b : bytes) : line list =
  let q = num b 0 in
  if q = 2 then Region_spec.answer b else if q = 3 then Onset_spec.answer b else if q = 4 then Deviation_spec.answer b else if q = 6 then Older_spec.answer b else if q = 61 then Zone_spec.answer b else [Refused 0]

(* {1 Code} *)

(* The onset needs arrays, and says how long. All other answers are there at once. *)
type plan = Ready of line list | Needs of Onset_spec.job * int list
let[@def] is_plan (b : bytes) (p : plan) : bool @ ghost = ghost_ (
  match p with
  | Ready l -> l === output b
  | Needs (j, l) -> num b 0 = 3 && j === Onset_spec.job_of b && Onset_spec.refused b j === None && Onset_code.are_dates b j 0 j.Onset_spec.years l)
let[@def] room_for (p : plan) (r : Onset_code.rooms) = match p with Ready _ -> true | Needs (j, _) -> Onset_code.has_room (Onset_code.want_of j) r
let[@def] can_be_had (p : plan) = match p with Ready _ -> true | Needs (j, _) -> let w = Onset_code.want_of j in 0 <= w.Onset_code.columns && 0 <= w.Onset_code.rows_ && 0 <= w.Onset_code.pictures

let (plan @ total) (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =
  let b = ghost_ (View.contents s) in
  ghost_ (output_def b);
  let ready (l : {l : line list | l === output b}) : {p : plan | is_plan b p && can_be_had p} = let p = Ready l in ghost_ (is_plan_def b p; can_be_had_def p); p in
  let q = num_of s 0 in
  if q = 2 then ready (Region_code.lines s)
  else if q = 4 then ready (Deviation_code.lines s)
  else if q = 6 then ready (Older_code.lines s)
  else if q = 61 then ready (Zone_code.lines s)
  else if q = 3 then begin
    let j = Onset_code.job_from s in
    let c = Onset_code.check s j in
    ghost_ (Onset_code.is_checked_def b j c; Onset_spec.answer_def b);
    match c with
    | Onset_code.Wrong why -> ready [Refused why]
    | Onset_code.Right l -> let p = Needs (j, l) in ghost_ (is_plan_def b p; can_be_had_def p; Onset_code.wanted b j); p
  end
  else ready [Refused 0]

let (lines @ total) (s : string) (p : {p : plan | is_plan (View.contents s) p}) (r : {r : Onset_code.rooms | room_for p r}) : {l : line list | l === output (View.contents s)} =
  ghost_ (is_plan_def (View.contents s) p; room_for_def p r; output_def (View.contents s));
  match p with Ready l -> l | Needs (j, l) -> Onset_code.lines_of s j l r

(* How long the arrays have to be. *)
let[@def] suits (p : plan) (w : Onset_code.want) = 0 <= w.Onset_code.columns && 0 <= w.Onset_code.rows_ && 0 <= w.Onset_code.pictures && (match p with Ready _ -> true | Needs (j, _) -> let v = Onset_code.want_of j in w.Onset_code.columns = v.Onset_code.columns && w.Onset_code.rows_ = v.Onset_code.rows_ && w.Onset_code.pictures = v.Onset_code.pictures)
let (sizes @ total) (p : {p : plan | can_be_had p}) : {w : Onset_code.want | suits p w && 0 <= w.Onset_code.columns && 0 <= w.Onset_code.rows_ && 0 <= w.Onset_code.pictures} =
  ghost_ (can_be_had_def p);
  match p with
  | Ready _ -> let w = { Onset_code.columns = 0; rows_ = 0; pictures = 0 } in ghost_ (suits_def p w); w
  | Needs (j, _) -> let w = Onset_code.want_of j in ghost_ (suits_def p w); w
(* Any three arrays of these lengths do. *)
let (rooms_of @ total) (p : plan @ ghost) (w : {w : Onset_code.want | suits p w}) (one_row : {a : int iarray | Iarray.length a = w.Onset_code.columns}) (one_picture : {a : int iarray iarray | Iarray.length a = w.Onset_code.rows_})
    (all_days : {a : int iarray iarray iarray | Iarray.length a = w.Onset_code.pictures}) : {r : Onset_code.rooms | room_for p r} =
  let r = { Onset_code.one_row; one_picture; all_days } in ghost_ (suits_def p w; room_for_def p r; Onset_code.has_room_def w r); r
(* The arrays that a plan asks for. This is the one step without a proof that it ends, as Vox has no total function that makes an array. It is given nothing
   but the plan, and has nothing but three calls of [Fill.blank]. build.sh asks for these three lines as they are. *)
let space (p : {p : plan | can_be_had p}) : {r : Onset_code.rooms | room_for p r} =
  let w = sizes p in let no_numbers : int iarray = [: :] in let no_rows : int iarray iarray = [: :] in
  rooms_of (ghost_ p) w (Fill.blank w.Onset_code.columns 0) (Fill.blank w.Onset_code.rows_ no_numbers) (Fill.blank w.Onset_code.pictures no_rows)

(* {1 The characters of a line} *)

let rec (joined_of @ total) (l : Bigint.t list) : {t : Digits.text | t === Text_spec.joined l} =
  ghost_ (Text_spec.joined_def l);
  match l with [] -> [10] | v :: later -> (match later with [] -> Writing.write v [10] | _ -> let rest = joined_of later in Writing.write v (32 :: rest))
let (text_of @ total) (l : line) : {t : Digits.text | t === Text_spec.text l} =
  ghost_ (Text_spec.text_def l);
  match l with
  | Numbers l -> joined_of l
  | Refused why -> let rest = joined_of [Bigint.of_int why] in 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 32 :: rest
  | Nothing -> [45; 10]

(* The characters of all lines. The runner takes them line by line with [text_of], so that they need not all be in memory. *)
let[@def] rec texts_of (l : line list) : Digits.text list = match l with [] -> [] | x :: later -> let t = text_of x in t :: texts_of later
