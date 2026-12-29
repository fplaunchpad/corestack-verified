(* Runs the whole way from pixels on the watersheds of a tehsil.
   Usage: run PIXELS LAYERS INPUTS WORKERS [OUT]. PIXELS.bin and PIXELS.json are written by
   `class-areas clip`, LAYERS.bin by layers.py, and INPUTS is the folder of
   reference/inputs. With - for LAYERS only crops and drought are worked out. Not proved:
   which pixels are inside a watershed, the area of a pixel of each row, the soil code and
   the slope of a pixel, reading the files, taking the numbers of each watershed out of
   them, and writing. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

let ints n f = (Iarray.init : int -> local_ (int -> int) -> int iarray) n f

(* {1 Input} *)

type window = { uid : string; width : int; at : int; ground : int iarray }

let items ic item =
  let rec more acc = Scanf.bscanf ic "%c" (function ',' -> more (item ic :: acc) | ']' -> List.rev acc | _ -> failwith "list") in
  if Scanf.bscanf ic "%0c" Fun.id = ']' then Scanf.bscanf ic "]" [] else let first = item ic in more [first]

let windows file : int list * window array =
  let ic = Scanf.Scanning.open_in_bin file in
  let int ic = Scanf.bscanf ic "%d" Fun.id in
  Scanf.bscanf ic "{\"x\":%f,\"y\":%f,\"dx\":%f,\"dy\":%f,\"w\":%d,\"h\":%d,\"years\":[" (fun _ _ _ _ _ _ -> ());
  let years = items ic int in
  Scanf.bscanf ic ",\"windows\":[" ();
  let one ic = Scanf.bscanf ic "{\"uid\":%S,\"row\":%d,\"col\":%d,\"width\":%d,\"at\":%d,\"ground\":["
    (fun uid _ _ width at ->
      let ground = Iarray.of_list (items ic int) in Scanf.bscanf ic "}" (); { uid; width; at; ground }) in
  let all = Array.of_list (items ic one) in
  Array.sort (fun a b -> compare a.uid b.uid) all;
  if years <> List.init (List.length years) (fun j -> 2017 + j) then failwith "the maps have to be those of 2017, 2018 and so on, in this order";
  years, all

(* The watersheds of the input folder, in the order of its arrays. *)
let watersheds dir =
  let ic = Scanf.Scanning.open_in_bin (Filename.concat dir "manifest.json") in
  Scanf.bscanf ic " { \"watersheds\" : [ %S" (fun first ->
    let rec more acc = Scanf.bscanf ic " %c" (function
      | ',' -> Scanf.bscanf ic " %S" (fun u -> more (u :: acc))
      | ']' -> List.rev acc
      | _ -> failwith "manifest.json") in
    more [first])

(* The values of each year. The file has 254 for a pixel outside. *)
let values bin (w : window) years : int iarray list =
  let n = w.width * Iarray.length w.ground in
  In_channel.with_open_bin bin (fun ic ->
    In_channel.seek ic (Int64.of_int w.at);
    List.map (fun _ ->
      let s = Option.get (In_channel.really_input_string ic n) in
      ints n (fun k -> match Char.code s.[k] with 254 -> -1 | v -> v)) years)

let read dir name =
  let s = In_channel.with_open_bin (Filename.concat dir (name ^ ".bin")) In_channel.input_all in
  Array.init (String.length s / 4) (fun i -> Int32.to_int (String.get_int32_le s (4 * i)))

(* The weather of watershed [i], in the order of the uids. *)
let weather dir zones years : int -> Season_spec.weather =
  let season name per = let v = read dir name in
    if Array.length v <> years * per * zones then failwith (name ^ " has another size");
    fun i -> ints (years * per) (fun k -> v.(k * zones + i)) in
  let wr = season "week_rain" 52 and wn = season "week_normal" 52 and spi = season "spi" 22
  and known = season "spi_known" 22 and vci = season "vci" 22 and mai = season "mai" 22
  and onset = season "onset_week" 1 in
  fun i -> { rain = wr i; normal = wn i; spi = spi i; spi_known = known i; vci = vci i; mai = mai i; onset = onset i }

(* The soil code and the gradient of each pixel of window [w], whose bytes start at [at]. *)
let layers file bins (w : window) at : Land_spec.layer * Land_spec.layer =
  let height = Iarray.length w.ground in
  let n = w.width * height in
  let s = In_channel.with_open_bin file (fun ic ->
    In_channel.seek ic (Int64.of_int at); Option.get (In_channel.really_input_string ic (2 * n))) in
  let rows f = (Iarray.init : int -> local_ (int -> int iarray) -> int iarray iarray) height (fun r ->
    ints w.width (fun c -> f (r * w.width + c))) in
  rows (fun k -> Char.code s.[k]), rows (fun k -> bins.(2 * Char.code s.[n + k]))

(* {1 Output} *)

let list f l = "[" ^ String.concat "," (List.map f l) ^ "]"
let i = string_of_int

let print (a : Pixel_kernel.answer) =
  let figures (f : Crops_spec.figures) = list i [f.sown_area; f.kharif_area; f.crop_area; f.per_sown; f.share; f.per_largest] in
  (* The area sown and the usual area, both 8 times, the common land and all land. *)
  let compared (d : Season_join.drought) (a : Pixel_spec.compared) = list i [d.season.sown; d.season.usual; a.common; a.land_] in
  let drought (d : Season_join.drought) = Printf.sprintf "{\"onset\":%d,\"labels\":%s,\"windows\":%s,\"spell\":%d}"
    d.season.onset (list i d.labels) (list i d.windows) d.dry_spell in
  if not a.accepted then "\"ok\":false" else
  Printf.sprintf "\"ok\":%b,\"crops\":%s,\"drought\":%s,\"compared\":%s" a.accepted (list figures a.crops.figures)
    (list drought a.drought) (list Fun.id (List.map2 compared a.drought a.compared))

let print_water name (a : Land_kernel.answer) =
  let b = a.balance in
  let period (p : Balance_spec.period) = list i [p.first; p.days; p.rain; p.runoff; p.et; Bool.to_int p.known; p.change; Bool.to_int p.storage_known; p.storage] in
  if not a.accepted then Printf.sprintf ",\"%s\":{\"ok\":false}" name else
  Printf.sprintf ",\"%s\":{\"ok\":%b,\"parts\":%d,\"no_data\":%s,\"daily\":%s,\"balance\":%s}" name a.accepted
    (Iarray.length a.land_.kind) (list i b.no_data) (list i (Iarray.to_list b.runoff)) (list period b.periods)

(* [f] of every place below [n], in [workers] processes that take one place after the
   other from a pipe. *)
let parallel workers n (f : int -> string) : string array =
  let take, give = Unix.pipe () in
  let worker _ =
    let file = Filename.temp_file "whole" ".bin" in
    match Unix.fork () with
    | 0 ->
      Unix.close give;
      let b = Bytes.create 4 in
      let rec work done_ =
        if Unix.read take b 0 4 = 4 then
          let i = Int32.to_int (Bytes.get_int32_le b 0) in work ((i, f i) :: done_)
        else done_ in
      let answers = work [] in
      Out_channel.with_open_bin file (fun oc -> Marshal.to_channel oc answers []); Unix._exit 0
    | pid -> pid, file in
  let all = List.init workers worker in
  Unix.close take;
  let b = Bytes.create 4 in
  for i = 0 to n - 1 do Bytes.set_int32_le b 0 (Int32.of_int i); ignore (Unix.write give b 0 4) done;
  Unix.close give;
  let ends = List.map (fun (pid, file) -> snd (Unix.waitpid [] pid), file) all in
  let out = Array.make n "" in
  List.iter (fun (e, file) ->
    if e <> Unix.WEXITED 0 then failwith "a worker stopped";
    let answers : (int * string) list = In_channel.with_open_bin file Marshal.from_channel in
    Sys.remove file; List.iter (fun (i, o) -> out.(i) <- o) answers) ends;
  out

let () =
  let pixels = Sys.argv.(1) and layer = Sys.argv.(2) and dir = Sys.argv.(3) and workers = int_of_string Sys.argv.(4) in
  let t0 = Unix.gettimeofday () in
  let years, all = windows (pixels ^ ".json") in
  let n = Array.length all in
  if List.map (fun w -> w.uid) (Array.to_list all) <> watersheds dir then failwith "the pixels and the inputs are of different watersheds";
  let weather = weather dir n (List.length years) in
  let maps (w : window) = values (pixels ^ ".bin") w years in
  let one =
    if layer = "-" then fun i ->
      let w = all.(i) in print (Pixel_kernel.run (maps w) w.width w.ground (weather i))
    else begin
      let bins = read dir "slope_bin" and rain = read dir "rain_day" and et = read dir "et_fortnight" in
      let part a i = let k = Array.length a / n in if k * n <> Array.length a then failwith "rain or evapotranspiration has another size"; ints k (fun d -> a.(i * k + d)) in
      let at = Array.make (n + 1) 0 in
      Array.iteri (fun i w -> at.(i + 1) <- at.(i) + 2 * w.width * Iarray.length w.ground) all;
      if (Unix.stat (layer ^ ".bin")).st_size <> at.(n) then failwith "the layers are not those of these pixels";
      fun i ->
        let w = all.(i) in
        let soil, gradient = layers (layer ^ ".bin") bins w at.(i) in
        let rain = part rain i and et = part et i in
        let a = Whole.run (maps w) w.width w.ground soil gradient rain et (weather i) in
        print a.dry ^ print_water "on" a.on ^ print_water "off" a.off
    end in
  let out = parallel workers n (fun i -> Printf.sprintf "%S:{%s}" all.(i).uid (one i)) in
  Printf.printf "%d workers: %d watersheds in %.2f s\n" workers n (Unix.gettimeofday () -. t0);
  if Array.length Sys.argv > 5 then
    Out_channel.with_open_bin Sys.argv.(5) (fun oc ->
      output_string oc ("{" ^ String.concat "," (Array.to_list out) ^ "}"))
