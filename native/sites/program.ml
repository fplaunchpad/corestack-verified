(* From the bytes of IN to those of OUT. run.ml asks [plan], and for a map [next] of aspect_code.ml until there is no more. *)
open Number_spec
open Pixel_spec
open Pixel_code
module View = Vox_string_view

(* [Text]: all of OUT. [Map]: the line with the 0, and then six bytes for each pixel. *)
type plan = Text of int list | Map of Aspect_code.job
let[@def transparent] plan_fits (b : bytes) (p : plan) : bool = match p with Text _ -> true | Map j -> number b 0 = 7 && Aspect_code.is_job b j
let[@def] text_right (b : bytes) (o : int list) : bool @ ghost = ghost_ (
  if number b 0 = 7 then Aspect_spec.refusal b <> 0 && o === Answer_spec.lines [ Number (Bigint.of_int (Aspect_spec.refusal b)) ] else o === Answer_spec.lines (Answer_spec.fields b))
let (plan @ total) (s : string) : {p : plan | plan_fits (View.contents s) p && (match p with Text o -> text_right (View.contents s) o | Map _ -> true)} =
  let b = ghost_ (View.contents s) in
  if number_of s 0 = 7 then (match Aspect_code.plan s with
    | Aspect_code.Stop why -> let o = Answer_spec.lines [ Number (Bigint.of_int why) ] in ghost_ (text_right_def b o); Text o
    | Aspect_code.Go j -> Map j)
  else begin let o = Answer_spec.lines (Answer_code.fields_of s) in ghost_ (text_right_def b o); Text o end
let (front @ total) (u : unit) : {o : int list | o === [ 48; 10 ]} = [ 48; 10 ]
let (bytes_of @ total) (f : Aspect_spec.facing) : {o : int list | o === Aspect_spec.six f []} = Aspect_spec.six f []
