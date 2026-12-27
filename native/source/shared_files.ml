(* Files as the joined programs take them. Reading is not proved: it takes binary numbers apart, brings the parts of the
   files together and works out the ground areas. *)
open Printf
open Shared_terrain

(* [x] is m * 2^e with an odd m, and nothing is rounded. *)
let binary x =
  if not (Float.is_finite x) then failwith "a number that is not finite";
  let f, k = Float.frexp x in
  let rec strip m e = if m <> 0 && m land 1 = 0 then strip (m asr 1) (e + 1) else m, e in
  let m, e = strip (Float.to_int (Float.ldexp f 53)) (k - 53) in
  if Float.ldexp (Float.of_int m) e <> x then failwith (sprintf "%h was not taken apart exactly" x);
  { m; e = if m = 0 then 0 else e }

let corner (g : Raster.grid) : corner = { x = binary g.x; y = binary g.y; dx = binary g.dx; dy = binary g.dy }

let file year (t : Raster.t) : file = { year; corner = corner t.grid; across = t.grid.w; down = t.grid.h; bytes = t.pixels }

let outline (region : Geo.region) : outline =
  let list f a = List.map f (Array.to_list a) in
  list (list (list (fun (p : float array) -> binary p.(0), binary p.(1)))) region.polygons

let rad v = v *. (Float.pi /. 180.)

(* Ground area of a pixel of row [r] in square metres, on the sphere of the CoRE Stack and on the ellipsoid of WGS 84. *)
let sphere (g : Raster.grid) r =
  let lat = g.y -. float r *. g.dy in
  6378137. ** 2. *. rad g.dx *. abs_float (sin (rad lat) -. sin (rad (lat -. g.dy)))

let ellipsoid (g : Raster.grid) r =
  let b = 6356752.314245179 and e = 0.0818191908426215 in
  let q lat =
    let s = sin (rad lat) in
    b *. b /. 2. *. (s /. (1. -. e *. e *. s *. s) +. Float.atanh (e *. s) /. e) in
  let lat = g.y -. float r *. g.dy in
  rad g.dx *. abs_float (q lat -. q (lat -. g.dy))

(* The areas of the rows that the region reaches, and one more on each side. *)
let ground earth (g : Raster.grid) (region : Geo.region) : ground =
  let rows = List.concat_map (fun part -> List.concat_map (fun ring -> List.map (fun (p : float array) -> (g.y -. p.(1)) /. g.dy)
    (Array.to_list ring)) (Array.to_list part)) (Array.to_list region.polygons) in
  let low = List.fold_left min infinity rows and high = List.fold_left max neg_infinity rows in
  if rows = [] || high -. low > 50_000. || abs_float low > 1e12 then { first = 0; cells = [: :] }
  else
    let first = Float.to_int (floor low) - 1 in
    { first; cells = Input.areas (Float.to_int (ceil high) + 1 - first)
      (fun i -> Float.to_int (Float.round (earth g (first + i) *. 1e4))) }

let why : Outline_answer.answer -> string = function
  | Outline _ -> "fits" | Too_wide _ -> "too wide" | Too_high _ -> "too high" | Too_far _ -> "too far"

(* {1 Made-up input}  Words with spaces between them. A number of a grid or an outline is as [%h] prints it, or m/e for m * 2^e,
   which no file has to hold, for input that has to be refused. *)
module Case = struct
  let words = ref []
  let word () = match !words with w :: rest -> words := rest; w | [] -> failwith "the case ends too early"
  let int () = int_of_string (word ())
  let list n f = List.init n (fun _ -> f ())
  let number () = match String.split_on_char '/' (word ()) with
    | [m; e] -> { m = int_of_string m; e = int_of_string e }
    | w -> binary (float_of_string (List.hd w))
  let outline () : outline =
    list (int ()) (fun () -> list (int ()) (fun () -> list (int ()) (fun () -> let x = number () in x, number ())))
  let corner () : corner = let x = number () in let y = number () in let dx = number () in { x; y; dx; dy = number () }
  let bytes () = let n = int () in String.init n (fun _ -> Char.chr (int ()))
  let file () : file = let year = int () in let corner = corner () in let across = int () in let down = int () in
    { year; corner; across; down; bytes = bytes () }
  let ground () : ground = let first = int () in let l = Array.of_list (list (int ()) int) in { first;
    cells = Input.areas (Array.length l) (Array.get l) }
  (* One case for each line of the input. *)
  let each f =
    let rec go () = match In_channel.input_line stdin with
      | Some l -> words := List.filter (( <> ) "") (String.split_on_char ' ' l); f ();
        if !words <> [] then failwith "the case goes on"; go ()
      | None -> () in
    go ()
end
