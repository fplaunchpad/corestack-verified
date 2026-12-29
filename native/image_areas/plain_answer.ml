(* The four questions together, and when a text is right for a file. *)
open File_spec
open Plain

let[@def] kind_is (b : file) (kind : Bigint.t) (long_ : int) : bool = long_ <= count b && Bigint.equal (whole b 0) kind
let[@def] of_series (b : file) : bool = kind_is b 3Z 13 && Bigint.equal (whole b 4) 1Z
let[@def] of_both (b : file) : bool = kind_is b 4Z 12 && Bigint.equal (whole b 1) 2Z
let[@def] why (b : file) : Bigint.t =
  if kind_is b 1Z 9 then Plain_groups.groups_reason b else if kind_is b 2Z 11 then Plain_rings.rings_reason b else if of_series b then Plain_made.series_reason b else if of_both b then Plain_made.both_reason b else 1Z
let[@def] figures_right (b : file) (a : Pixel_spec.field list) : bool =
  if kind_is b 1Z 9 then Plain_groups.figures_say b a else if kind_is b 2Z 11 then Plain_rings.codes_say b 0 a else if of_series b then Plain_made.series_says b a else Plain_groups.figures_say (Plain_made.marked b) a
(* One number alone when the question is refused, and else a 0 and the figures. *)
let[@def] answer_says (b : file) (a : Pixel_spec.field list) : bool =
  match a with [] -> false | f :: rest -> is_number f (why b) && (if Bigint.equal (why b) 0Z then figures_right b rest else (match rest with [] -> true | _ -> false))
(* [a] are the figures that the text [o] shows, each on its line. *)
let[@def] right (b : Number_spec.bytes) (a : Pixel_spec.field list) (o : int list) : bool = Text_plain.shows a o && answer_says (Stored b) a
