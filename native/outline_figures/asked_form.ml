(* The questions of this folder and how a line says them. Definition, and shared by both statements: [asked] is the format, and reading.ml says that a line has a question exactly
   when it is written like this for it. Outlines and places are written as in native/shape_chains. *)
open Bigint
open Word_spec
open Land_spec
open Towns_spec
open Round_spec
open Named_spec

type question = Towns of towns | Round of basin | Named of named
(* What a line says: a question, or none. *)
type said = Nothing | Question of question

let[@def] rec put_outlines (n : outline list) (l : word list) : word list = match n with [] -> l | o :: r -> put_outline o (put_outlines r l)
(* The words of a question. The first is the section of the rule. A list is how many it has and then each of them. *)
let[@def] asked (q : question) : word list =
  match q with
  | Towns s -> Word (Some 2Z) :: Word (Some s.axis) :: Word (Some (many s.region)) :: put_outlines s.region (Word (Some (many s.places)) :: In_chains.Asked_form.put_places s.places [])
  | Round b -> Word (Some 3Z) :: Word (Some b.area) :: put_outline b.rim [ Word b.stored ]
  (* The ridges have the form of an outline: a number of ridges, each with a number of parts, each with a number of corners. *)
  | Named n ->
    Word (Some 4Z) :: Word (Some n.margin) :: Word (Some n.round) :: Word (Some n.order) :: Word (Some n.least) :: Word (Some n.top) :: Word (Some n.unit_)
    :: put_outline n.region (Word (Some (many n.polygons)) :: put_outlines n.polygons (put_outline n.ridges (Word (Some (many n.places)) :: In_chains.Asked_form.put_places n.places [])))
