(* The line of a question of section 4, word by word: which number of the line is which argument. Without it `least` and `unit` could change places in the format and in its reader, and all other
   laws would hold. *)
let (words_of_a_named_question @ total) (q : Named_spec.named) :
    {u : unit | match Asked_form.asked (Asked_form.Named q) with
      | Word_spec.Word (Some kind) :: Word_spec.Word (Some margin) :: Word_spec.Word (Some round) :: Word_spec.Word (Some order) :: Word_spec.Word (Some least) :: Word_spec.Word (Some top) :: Word_spec.Word (Some unit_) :: rest ->
        kind = 4Z && margin = q.Named_spec.margin && round = q.Named_spec.round && order = q.Named_spec.order && least = q.Named_spec.least && top = q.Named_spec.top && unit_ = q.Named_spec.unit_
        && rest === Land_spec.put_outline q.Named_spec.region (Word_spec.Word (Some (Land_spec.many q.Named_spec.polygons)) :: Asked_form.put_outlines q.Named_spec.polygons
             (Land_spec.put_outline q.Named_spec.ridges (Word_spec.Word (Some (Land_spec.many q.Named_spec.places)) :: In_chains.Asked_form.put_places q.Named_spec.places [])))
      | _ -> false} = Asked_form.asked_def (Asked_form.Named q)
