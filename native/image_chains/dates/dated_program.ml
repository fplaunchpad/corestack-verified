(* The program for a series with dates: from the characters of a question to those of its answer. *)
open File_spec
module View = Vox_string_view

(* The file is the string [s], and nothing of it is copied. [blank] is any array of 257 places, and only gives the program an array of this length. *)
let (answer @ total) (s : string) (blank : {a : Tally_code.table | Iarray.length a = 257}) : {o : int list | o === Dated_spec.output (View.contents s)} =
  let b = ghost_ (Stored (View.contents s)) in ghost_ (Dated_spec.output_def (View.contents s); count_def b; extent_def b);
  let (read @ total) (k : int) : {v : int | v = number b k} = Program.stored_number s k in
  Program.text_of (Dated_code.dated_fields_of b read (View.length s) (Pixel_code.count_of s) blank)
