(* The two questions together, and when a text is right for a file. *)
open Number_spec
open Plain

let[@def] asks (b : bytes) (kind : Bigint.t) (long_ : int) : bool = long_ <= count b && Bigint.equal (whole b 0) kind
let[@def] why (b : bytes) : Bigint.t = if asks b 1Z 9 then Plain_groups.groups_reason b else if asks b 2Z 11 then Plain_rings.rings_reason b else 1Z
(* One number alone when the question is refused, and else a 0 and the figures. *)
let[@def] answer_says (b : bytes) (a : Pixel_spec.field list) : bool =
  match a with
  | [] -> false
  | f :: rest ->
    is_number f (why b) && (if not (Bigint.equal (why b) 0Z) then (match rest with [] -> true | _ -> false) else if asks b 1Z 9 then Plain_groups.figures_say b rest else Plain_rings.codes_say b 0 rest)
(* [a] are the figures that the text [o] shows, each on its line. *)
let[@def] right (b : bytes) (a : Pixel_spec.field list) (o : int list) : bool = Text_plain.shows a o && answer_says b a
