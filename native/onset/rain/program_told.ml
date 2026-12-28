(* What the program gives out, for any input. [b] is the input, a row of bytes. *)
open Numbers
open Common_spec
open Common_told

(* {1 From the characters of the input to those of the output} *)

let[@def] rec texts (l : line list) : Digits.text list = match l with [] -> [] | x :: later -> Text_spec.text x :: texts later
let rec (texts_are @ total) (l : line list) : {u : unit | Program.texts_of l === texts l} = Program.texts_of_def l; texts_def l; match l with [] -> () | x :: later -> let _ = Program.text_of x in texts_are later
(* The lines are those of the definition, and each is written with the characters of [Text_spec]. *)
let (all_told @ total) (s : string) (p : {p : Program.plan | Program.is_plan (View.contents s) p}) (r : {r : Onset_code.rooms | Program.room_for p r}) :
    {u : unit | let l = Program.lines s p r in l === Program.output (View.contents s) && Program.texts_of l === texts (Program.output (View.contents s))} =
  let l = Program.lines s p r in texts_are l

(* The plan ends for every input, and is one that [all_told] speaks of. The runner takes it first. *)
let (plan_told @ total) (s : string) : {p : Program.plan | Program.is_plan (View.contents s) p && Program.can_be_had p} = Program.plan s

(* {1 Which question is asked}  Number 0 of the file says so. Any other number than 2, 3, 4, 6 and 61 is refused with 0. *)

let (question_told @ total) (b : bytes) : {u : unit | let q = num b 0 in let l = Program.output b in
      (q <> 2 || l === Region_spec.answer b) && (q <> 3 || l === Onset_spec.answer b) && (q <> 4 || l === Deviation_spec.answer b) && (q <> 6 || l === Older_spec.answer b)
      && (q <> 61 || l === Zone_spec.answer b) && (q = 2 || q = 3 || q = 4 || q = 6 || q = 61 || l === [Refused 0])} = Program.output_def b

(* {1 A refused file has one line, and it is the reason}  So the laws about [refused] in four of the files of refusals are laws about what is given out. For the zone they speak of the answer itself. An accepted file has
   no line with a reason: its lines are said in the four files of the second statement. *)

let (onset_said @ total) (b : bytes) : {u : unit | match Onset_spec.refused b (Onset_spec.job_of b) with Some why -> Onset_spec.answer b === [Refused why] | None -> (match nth (Onset_spec.answer b) 0 with Numbers _ -> true | _ -> false)} =
  Onset_spec.answer_def b; match Onset_spec.refused b (Onset_spec.job_of b) with Some _ -> () | None -> let _ = Onset_told.first_line b in ()
let (deviation_said @ total) (b : bytes) : {u : unit | match Deviation_spec.refused b (Deviation_spec.job_of b) with Some why -> Deviation_spec.answer b === [Refused why] | None -> (match Deviation_spec.answer b with [Numbers _] -> true | _ -> false)} =
  Deviation_spec.answer_def b
let (older_said @ total) (b : bytes) : {u : unit | match Older_spec.refused b (Older_spec.job_of b) with Some why -> Older_spec.answer b === [Refused why] | None -> (match Older_spec.answer b with [Numbers _] -> true | _ -> false)} =
  Older_spec.answer_def b; let j = Older_spec.job_of b in match Older_spec.refused b j with Some _ -> () | None -> let _ = Older_told.line_told b in ()
let (region_said @ total) (b : bytes) : {u : unit | match Region_spec.input b with
    | Region_spec.Unread -> Region_spec.answer b === [Refused 0]
    | Region_spec.Map m -> (match Region_spec.refused b m with Some why -> Region_spec.answer b === [Refused why] && why <> 0 | None -> (match nth (Region_spec.answer b) 0 with Numbers _ -> true | _ -> false))} =
  Region_spec.answer_def b;
  match Region_spec.input b with
  | Region_spec.Unread -> ()
  | Region_spec.Map m -> Region_spec.refused_def b m; (match Region_spec.refused b m with Some _ -> () | None ->
      Region_told.parts b; Region_told.Says.on_part_def b 0 0; Place.exact 0 (num b 4); let _ = Region_told.cell_told b 0 0 0 0 in ())

(* {1 The characters}  Each line is read back from its characters. *)
let (characters_told @ total) (l : line) : {u : unit | Text_told.is_text l (Text_spec.text l)} = Text_told.text_told l
