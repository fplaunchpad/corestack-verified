(* native/watershed_texts asks this name for the answer to a line. The definition is run as it is, but for the first zone that the area touches: the rectangle around each outline is
   looked at first, and then that around each side. The code for this is that of native/places. *)
open Bigint
open Word_spec
open Day_asked

let rec (zone_quick @ total) (area : {b : Shape_code.boxed | Shape_code.is_boxed b}) (l : zone list) : {z : t option | z === Day_spec.zone_touched area.Shape_code.o l} =
  ghost_ (Day_spec.zone_touched_def area.Shape_code.o l);
  match l with [] -> None | z :: r -> if Shape_code.touch_of area (Shape_code.boxed (outline_of z.outline)) then Some z.number else zone_quick area r
let (answer_quick @ total) (c : day) : {r : t option list | r === Question_spec.answer c} =
  ghost_ (Question_spec.answer_def c);
  let why = Day_spec.refusal c in if why <> 0Z then Cell_spec.refuse why else Day_spec.told_with c (zone_quick (Shape_code.boxed (outline_of c.area)) c.zones)
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l); match day_in l with Some c -> answer_quick c | None -> Cell_spec.refuse 2Z
