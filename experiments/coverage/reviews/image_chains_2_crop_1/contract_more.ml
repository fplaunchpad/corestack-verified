(* What more_laws.ml says of the answer, for contract.ml. A question is refused exactly when one of the named comparisons fails, and with the number of the first that does. *)
let (refused_when @ total) (q : Crop_form.crop) : {u : unit | Question_spec.answer q === (let why = More_laws.why_not q in if why <> 0Z then [ Some why ] else Some 0Z :: Crop_spec.figures q)} = More_laws.refused_when q
(* Every question that the definition does not refuse meets the condition of the next law. *)
let (answered_are @ total) (q : {q : Crop_form.crop | Crop_spec.is_even q && Crop_spec.refusal q = 0Z}) : {u : unit | More_laws.why_not q = 0Z} = More_laws.refused_when q; Question_spec.answer_def q
(* Each date has four figures, by its images, its images of MODIS and the line through all pairs, and nothing stands behind the last. D and D' are the distances from the full series. *)
let (figures_told @ total) (q : {q : Crop_form.crop | More_laws.why_not q = 0Z}) :
    {u : unit | let a = Crop_spec.figures q in More_laws.dates_told q (More_laws.its_pairs q q.Crop_form.first) q.Crop_form.first (Reader.of_dates a) && More_laws.far_told q a} = More_laws.figures_told q
