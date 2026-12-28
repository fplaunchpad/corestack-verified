(* The words of the laws above, written out: which cells they speak of, and what makes a line right. *)
let (all_up_is @ total) (c : Cell_spec.cell) (l : Cell_spec.cell list) : {u : unit | Row_laws.all_up [] && Row_laws.all_up (c :: l) === (Bigint.( <= ) 0Z (Cell_spec.num c) && Row_laws.all_up l)} = Row_laws.all_up_def []; Row_laws.all_up_def (c :: l)
let (line_right_is @ total) (t : Text_spec.text) (x : {x : Text_spec.text | Whole_laws.line_right t x}) :
    {u : unit | let l = Text_laws.said (Text_spec.cut t) in let a = Whole_laws.kept (Text_laws.said (Text_spec.cut (Text_laws.bare x))) in
      if not (Plain.is_question l) then a === [ 2Z ] else if Plain.is_accepted l then Names_plain.answer_says l a else Bigint.( = ) (Plain.size a) 1Z && Plain.is_refused l (Plain.out a 0Z)} = Whole_laws.line_right_def t x
(* Which lines are a question: the counts have to be right, and none has a highest number. *)
let (questions_are @ total) (l : Bigint.t option list) :
    {u : unit | let v (i : Bigint.t) = Plain.number_at l i in let n = Plain.amount l in let k = v 0Z in
      (match Question_spec.read l with None -> not (Plain.is_question l) | Some _ -> Plain.is_question l)
      && (not (Bigint.( = ) k 5Z) || Plain.is_question l === (Bigint.( <= ) 3Z n && not (Plain.odd_at l 2Z) && Bigint.( = ) n (Bigint.( + ) 3Z (v 2Z))))
      && (not (Bigint.( = ) k 51Z) || Plain.is_question l === Bigint.( = ) n 2Z)
      && (not (Bigint.( = ) k 21Z) || Plain.is_question l === (Bigint.( <= ) 2Z n && not (Plain.odd_at l 1Z) && Bigint.( <= ) 0Z (v 1Z) && Bigint.( <= ) (Bigint.( + ) 3Z (v 1Z)) n && not (Plain.odd_at l (Bigint.( + ) 2Z (v 1Z)))
            && Bigint.( = ) n (Bigint.( + ) (Bigint.( + ) 3Z (v 1Z)) (Bigint.( * ) 2Z (v (Bigint.( + ) 2Z (v 1Z))))) && Plain.pairs_fine l (Bigint.( + ) 3Z (v 1Z))))
      && (not (Bigint.( = ) k 22Z) || Plain.is_question l === (Bigint.( <= ) 4Z n && not (Plain.odd_at l 3Z) && Bigint.( = ) n (Bigint.( + ) 4Z (v 3Z)) && (Bigint.( = ) (v 1Z) 1Z || (Bigint.( = ) (v 1Z) 0Z && Bigint.( = ) (v 2Z) 0Z))))
      && (Bigint.( = ) k 5Z || Bigint.( = ) k 51Z || Bigint.( = ) k 21Z || Bigint.( = ) k 22Z || Plain.is_question l === (Bigint.( <= ) 6Z n && not (Plain.odd_at l 0Z || Plain.odd_at l 4Z || Plain.odd_at l 5Z)
            && (Bigint.( = ) k 2Z || Bigint.( = ) k 3Z || Bigint.( = ) k 4Z || (Bigint.( <= ) 6Z k && Bigint.( <= ) k 12Z))
            && (Bigint.( = ) (v 1Z) 0Z || not (Bigint.( = ) k 2Z || Bigint.( = ) k 10Z || Bigint.( = ) k 12Z)) && (Bigint.( = ) (v 2Z) 0Z || Bigint.( = ) k 3Z || Bigint.( = ) k 8Z || Bigint.( = ) k 11Z)
            && Bigint.( <= ) 1Z (v 4Z) && Bigint.( <= ) 0Z (v 5Z) && (Bigint.( = ) (v 5Z) 0Z || Bigint.( = ) k 6Z || Bigint.( = ) k 11Z)
            && Bigint.( = ) (if Plain.has_second k then Plain.behind_layer l (Plain.second_layer l) (Plain.second_shape k) else Plain.second_layer l) n))} =
  Place_laws.read_stands l; Plain.is_question_def l; Plain.is_watershed_line_def l
let (lines_are @ total) (l : Bigint.t option list) (p : {p : Bigint.t | Bigint.( <= ) 0Z p}) (f : Bigint.t) :
    {u : unit | let v (i : Bigint.t) = Plain.number_at l i in let n = Plain.amount l in let p1 = Bigint.( + ) p 1Z in let p2 = Bigint.( + ) p 2Z in
      Plain.behind_line l p f === (if Bigint.( <= ) 0Z f then (if Bigint.( < ) n (Bigint.( + ) p1 f) then (-1Z) else Bigint.( + ) p1 f)
        else if Bigint.( <= ) n p1 || Plain.odd_at l p1 then (-1Z) else if Bigint.( = ) (v p1) (-1_000_000_000_000Z) then p2 else if Bigint.( < ) (v p1) 0Z || Bigint.( < ) n (Bigint.( + ) p2 (v p1)) then (-1Z) else Bigint.( + ) p2 (v p1))
      && Plain.behind_layer l p f === (if Bigint.( <= ) n p || Plain.odd_at l p then (-1Z) else if Bigint.( = ) (v p) 0Z then p1
        else if Bigint.( <> ) (v p) 1Z || Bigint.( <= ) n p1 || Plain.odd_at l p1 || Bigint.( < ) (v p1) 0Z then (-1Z) else Plain.behind_lines l p2 f (v p1))} = Plain.behind_line_def l p f; Plain.behind_layer_def l p f
(* Sections 7 and 12 leave no number out, and section 5 the landforms. *)
let (all_count @ total) (w : Bigint.t) (v : Bigint.t) (l : Bigint.t list) :
    {u : unit | Rule_spec.different w (v :: l) === Bigint.( + ) (Rule_spec.different w l) (if Bigint.( = ) v w || Cell_spec.is_in v l then 0Z else 1Z)
      && Rule_spec.other_labels (v :: l) === Bigint.( + ) (Rule_spec.other_labels l) (if Bigint.( <= ) 0Z v && Bigint.( <= ) v 3Z then 0Z else 1Z)} =
  Rule_spec.different_def w (v :: l); Rule_spec.other_labels_def (v :: l); Cell_spec.one_if_def true; Cell_spec.one_if_def false
let (no_landform @ total) (v : {v : Bigint.t | Bigint.( < ) v 0Z || Bigint.( < ) 3Z v}) : {u : unit | Names_spec.landform_name v === [ (if Bigint.( = ) v (-1_000_000_000_000Z) then 4Z else 6Z); (-1_000_000_000_000Z) ]} = Names_spec.landform_name_def v
