(* Not proved. Reads whole numbers from standard input, as the README describes, and writes one line
   for each result. Watersheds follow one another until the input ends. *)
open Report_spec

exception Bad of string

let source = In_channel.input_all (set_binary_mode_in stdin true; stdin)
let size = String.length source
let at = ref 0

let rec skip () =
  if !at < size && (match String.get source !at with ' ' | '\n' | '\t' | '\r' -> true | _ -> false) then begin incr at; skip () end

let ended () = skip (); !at >= size

(* A number beyond the 63 bits becomes the largest or smallest one, which is outside every range of
   the rule and no class of drought. *)
let number () =
  if ended () then raise (Bad "the input ends in the middle of a watershed");
  let negative = String.get source !at = '-' in
  if negative then incr at;
  let first = !at in
  let rec digits v =
    if !at < size then
      match String.get source !at with
      | '0' .. '9' as c ->
        incr at;
        let d = Char.code c - 48 in
        digits (if v > (max_int - d) / 10 then max_int else (10 * v) + d)
      | ' ' | '\n' | '\t' | '\r' -> v
      | _ -> raise (Bad (Printf.sprintf "no whole number at byte %d" !at))
    else v in
  let v = digits 0 in
  if !at = first then raise (Bad (Printf.sprintf "no whole number at byte %d" first));
  if negative then (if v = max_int then min_int else -v) else v

let length () =
  let n = number () in
  if n < 0 || n > size then raise (Bad (Printf.sprintf "a list has the length %d" n)) else n

let list () : int iarray = let n = length () in let l = List.init n (fun _ -> number ()) in Iarray.of_list l
let lists () : int iarray iarray = let n = length () in let l = List.init n (fun _ -> list ()) in Iarray.of_list l

let watershed () =
  let n = number () in let k = number () in
  let least = number () in let drop = number () in let crit = number () in let level = number () in let weeks = number () in
  let sure = number () in let peak = number () in let by = number () in let dates = number () in
  let farmland = number () in
  let rain = list () in let kharif = list () in let runoff = list () in let storage = list () in let intensity = list () in
  let one = list () in let two = list () in let three = list () in
  let labels = lists () in let spell = list () in let onset = list () in let ndvi = list () in let season = list () in
  { n; k; rain; kharif; runoff; storage; intensity; one; two; three; farmland; labels; spell; onset; ndvi; season;
    least; drop; crit; level; weeks; sure; peak; by; dates }

let show = function
  | None -> print_string "refused\n"
  | Some r ->
    let line name v = Printf.printf "%s %d\n" name v in
    let wide name v = Printf.printf "%s %s\n" name (Bigint.to_string v) in
    line "rain_mean" r.rain_mean; line "runoff_mean" r.runoff_mean; line "storage_mean" r.storage_mean;
    line "rain_trend" r.rain_trend; line "intensity_trend" r.intensity_trend; line "ground_trend" r.ground_trend; line "ndvi_trend" r.ndvi_trend;
    line "intensity_mean" r.intensity_mean; line "intensity_slope" r.intensity_slope; line "kharif_share" r.kharif_share;
    wide "one_share" r.one_share; wide "two_share" r.two_share; wide "three_share" r.three_share;
    line "drought_category" r.drought_category; line "drought_weeks" r.drought_weeks;
    line "spell_mean" r.spell_mean; line "spell_max" r.spell_max;
    line "onset_range" r.onset_range; line "onset_first" r.onset_first; line "onset_last" r.onset_last;
    line "ndvi_mean" r.ndvi_mean; line "ndvi_slope" r.ndvi_slope

let () =
  let count = ref 0 in
  try
    while not (ended ()) do
      incr count;
      let i = watershed () in
      Printf.printf "watershed %d\n" !count;
      show (Report.report i)
    done
  with Bad why -> flush stdout; Printf.eprintf "watershed %d: %s\n" !count why; exit 2
