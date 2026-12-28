(* The whole program, from the characters that are read to the characters that are written. *)
open Area_spec
open Figures_spec
open Text

(* {1 The characters in turn} *)

(* The characters of [back] stand before [rest], the last of them first. *)
let[@def] rec turned (back : text) (rest : text) : text = match back with [] -> rest | c :: earlier -> turned earlier (c :: rest)

let rec (scan @ total) (back : text) (rest : text @ ghost) (s : {s : scan | s === scanned rest}) : {r : scan | r === scanned (turned back rest)} =
  ghost_ (turned_def back rest);
  match back with
  | [] -> s
  | c :: earlier -> ghost_ (scanned_def (c :: rest)); scan earlier (ghost_ (c :: rest)) (next c s)

(* The program is given the characters from the last to the first. *)
let (read_back @ total) (back : text) : {r : read | r === reading (turned back [])} =
  ghost_ (scanned_def []; reading_def (turned back []));
  input_of (ended (scan back (ghost_ []) (begun ())))

open Words
open Grammar
open Whole
open Print
open Print_laws

(* {1 The contract} *)

(* What is written for the text [l]. The rest is there for the proof alone: the input that was read, its result, and the
   lines that are written. *)
type told = Nothing_read | Told of input * result
type output = { written_text : text; told : told @@ ghost; lines : cell list list @@ ghost }

let[@def] unreadable (lines : cell list list) : bool = match lines with [[Name W_refused; Name W_unreadable]] -> true | _ -> false

(* The words of the text are those of an input, and what is written tells its result; or the text is unreadable. *)
let[@def] is_output (l : text) (o : output) : bool @ ghost = ghost_ (
  text_shows o.written_text o.lines
  && (match o.told with
      | Told (i, r) -> say (words l) (tokens i) && result_says i r && tells_result r o.lines && Places.in_place r o.lines
      | Nothing_read -> (match reading l with Unreadable -> true | Input _ -> false) && unreadable o.lines))

(* **Whatever input [i] the text is that of, its result is written**, and so only what is the text of no input is unreadable. *)
let[@def] is_answered (i : input) (o : output) : bool @ ghost = ghost_ (match o.told with Told (_, r) -> result_says i r && tells_result r o.lines && Places.in_place r o.lines | Nothing_read -> false)
let (answered @ total) (l : text) (o : {o : output | is_output l o}) (i : {i : input | say (words l) (tokens i)}) : {u : unit | is_answered i o} @ ghost =
  ghost_ (is_output_def l o; is_answered_def i o; read_right l i; match o.told with Nothing_read -> () | Told (j, _) -> read_right l j)

(* {1 The program} *)

(* A class of rocks is 0, 1 or 2. *)
let rec (classes_right @ total) (i : input) (l : shape list) (out : {o : answer list | answers_say i l o}) : {u : unit | classes_fit out} =
  answers_say_def i l out; classes_fit_def out;
  match l, out with
  | w :: later, a :: rest ->
    classes_right i later rest; answer_says_def i w a; class_fits_def a;
    (match a with
     | Figures f ->
       figures_say_def i w f;
       (match f with
        | Rocks_are _ ->
          let s = i.surface in let u = i.u in let m = measure s u w i.layer in
          (match i.request with
           | Rocks (alluvium, by) ->
             let single = (match by with Rock -> m | Polygon -> measure s u w (Plain.rock_places 1Z i.layer)) in Answers.rocks_say_def s alluvium by i.layer m single f
           | Shares -> Laws.shares_say_def s m f
           | Largest enough -> Answers.largest_says_def s enough m f
           | Listed least -> Answers.listed_says_def s least m f
           | Yield known -> Weigh.yield_says_def known i.layer (measure s u w (Plain.yield_places 1Z i.layer)) f
           | Stage enough -> Answers.stage_says_def s enough i.layer (measure s u w (Plain.every_place 1Z i.layer)) f
           | Villages -> Answers.area_list_says_def m f
           | Mean (enough, r) -> (match r with No_raster -> () | Raster r -> Maps.mean_says_def enough r (area s u w) (pixels s u w r.of_grid) f)
           | Intensity (enough, gap, maps) -> (match maps with [] -> () | r :: _ -> Crops.years_say_def enough gap maps (area s u w) (pixels s u w r.of_grid) f))
        | _ -> ())
     | _ -> ())
  | _ -> ()

let (run @ total) (back : text) : {o : output | is_output (turned back []) o} =
  match read_back back with
  | Unreadable ->
    let lines = [[Name W_refused; Name W_unreadable]] in
    let o = { written_text = lines_text lines; told = ghost_ Nothing_read; lines = ghost_ lines } in
    ghost_ (lines_shown lines; unreadable_def lines; is_output_def (turned back []) o); o
  | Input i ->
    let r = figures i in
    let lines = result_lines r in
    let o = { written_text = lines_text lines; told = ghost_ (Told (i, r)); lines = ghost_ lines } in
    ghost_ (read_right (turned back []) i; result_says_def i r; (match r with Answers out -> classes_right i i.shapes out | Refused _ -> ());
      result_told r; Places.result_placed r; lines_shown lines; is_output_def (turned back []) o); o
