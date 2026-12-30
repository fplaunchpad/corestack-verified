(* Laws for a reader about the reply that is given out and about the line of a question: which reply a refused question has, what a line that is no question has, what the words of a line are,
   when a question can be written, and how a figure is rounded. *)
open Bigint
open Pet_asked

(* {1 The reply} *)

(* A question that is refused has the name of its refusal alone, and no figure. The windows are asked first, and the names of the others are said by `refused_as`. All else begins with a 0. *)
let[@def] name_of (c : pet) : t =
  let w = Rule_plain.asked_windows c in if not (Window_plain.windows_question w) then 2Z else if Window_plain.windows_window w then 11Z else if Window_plain.windows_size w then 13Z else Pet_spec.refusal c
let (refused_alone @ total) (c : pet) : {u : unit | let a = Question_spec.answer c in if name_of c <> 0Z then a === [ Some (name_of c) ] else (match a with first :: _ -> first === Some 0Z | [] -> false)} =
  name_of_def c; Rule_laws.window_reason_def c; Rule_laws.windows_are c; Rule_plain.windows_told_def c; Question_spec.answer_def c; Cell_spec.refuse_def (name_of c)
(* A line that is no question has 2 alone. *)
let (no_question @ total) (l : {l : Word_spec.word list | pet_in l === None}) : {u : unit | Question_spec.reply l === [ Some 2Z ]} = Question_spec.reply_def l; Cell_spec.refuse_def 2Z

(* {1 The words of a line} *)

let[@def] rec long (l : t option list) : t = match l with [] -> 0Z | _ :: r -> 1Z + long r
let[@def] rec all_long (n : t) (l : shot list) : bool = match l with [] -> true | s :: r -> long s.stored = n && all_long n r
let rec (long_is @ total) (l : t option list) : {u : unit | long l = many_values l} = long_def l; many_values_def l; match l with [] -> () | _ :: r -> long_is r
let rec (all_long_is @ total) (n : t) (l : shot list) : {u : unit | all_long n l === are_full n l} = all_long_def n l; are_full_def n l; match l with [] -> () | s :: r -> long_is s.stored; all_long_is n r
(* A question can be written when each image has one number for each cell of the block. *)
let (full_is @ total) (c : pet) : {u : unit | let b = c.block in blocks_full c === all_long (if b.width <= 0Z || b.height <= 0Z then 0Z else b.width * b.height) c.shots} = blocks_full_def c; cells_of_def c.block; all_long_is (cells_of c.block) c.shots
(* The order of the words up to the images, and what the three flags are: 1 for `leave`, for `days` and for `mean`. *)
let (words_are @ total) (c : pet) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in let flag (b : bool) = w (if b then 1Z else 0Z) in let b = c.block in
      pet_words c === w c.way :: w c.w2 :: w c.w3 :: w c.w4 :: w c.w5 :: w c.how :: put_spot c.spot (
        w b.first_column :: w b.first_row :: w b.width :: w b.height :: w c.lo :: w c.hi :: flag c.leave :: flag c.by_days :: flag c.of_mean :: w c.least :: w c.scale.Asked_spec.a :: w c.scale.Asked_spec.b
        :: w (Question_laws.size c.shots) :: put_shots c.shots [])} =
  pet_words_def c; put_rest_def c; Asked_spec.flag_word_def c.leave; Asked_spec.flag_word_def c.by_days; Asked_spec.flag_word_def c.of_mean; Question_laws.size_is c.shots
(* The words of the place, and those of an image: its first day, how many days it covers, and its numbers. *)
let (place_words @ total) (s : spot) (l : Word_spec.word list) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in put_spot s l === (match s with
      | Point (x, y, under) -> w 0Z :: w x :: w y :: w under :: l
      | Grid (west, north, size, under, column, row) -> w 1Z :: w west :: w north :: w size :: w under :: w column :: w row :: l)} = put_spot_def s l
let (image_words @ total) (s : shot) (r : shot list) (l : Word_spec.word list) :
    {u : unit | put_shots (s :: r) l === Word_spec.Word (Some s.day) :: Word_spec.Word (Some s.span) :: put_values s.stored (put_shots r l)} = put_shots_def (s :: r) l

(* {1 Rounding}  [n] is the whole number nearest to p / q, and a half goes up. *)

let (rounded @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | let n = Cell_spec.nearest p q in 2Z * p - q < 2Z * (n * q) && 2Z * (n * q) <= 2Z * p + q} = Place_laws.nearest_is p q; Plain.is_nearest_def p q (Cell_spec.nearest p q)
