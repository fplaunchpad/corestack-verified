(* Terrain and land cover labels of watersheds. Reading, placing and writing are outside the proof.

   run maps PIXELS LANDFORM COARSE YEARS CENTRES ZONE TIE DIVISOR EMPTY HECTARES WEIGHT OUT.csv
   run cases CENTRES ZONE < CASES

   PIXELS.json and PIXELS.bin come from `class-areas clip`. LANDFORM has one byte for each pixel of a
   year of PIXELS.bin, and COARSE.json and COARSE.bin have the landforms of the pixels of 30 m: see
   reference/terrain. With - for COARSE the terrain is counted on the pixels of the land cover.
   YEARS: three in order of time, such as 2023,2024,2025. TIE: lowest, latest or nothing. DIVISOR: own or both.
   EMPTY: count or leave, for land without a class in any year. HECTARES: only larger watersheds get
   a label for land cover. WEIGHT: area, or number to count each pixel as 1.

   CENTRES is a text file that centres.py writes. The first line has the number of the zone, which has
   to be ZONE, the numbers of centres and the unit, 1 / 10,000: `table zone 8 terrain 4 plains 3 slopes 2
   unit 10000`. Each other line has a name and whole numbers: `terrain`, `plains` and `slopes` a
   centre in hundredths of a percent, in the order of the labels; `with_plains` and `with_slopes`
   the terrain labels whose plains or slopes get a label. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf
open Terrain_spec
open Terrain_zone
open Terrain_labels

let ints l = Iarray.of_list l

let choice name of_ = match List.assoc_opt name of_ with Some v -> v | None -> failwith (name ^ " is not a choice")
let tie name = choice name ["lowest", Lowest; "latest", Latest; "nothing", Nothing]

let whole name s =
  if s <> "" && String.length s <= 15 && String.for_all (fun c -> '0' <= c && c <= '9') s then int_of_string s
  else failwith (name ^ ": not a whole number: " ^ s)

let centres file zone : centres =
  let lines = In_channel.with_open_bin file In_channel.input_lines in
  let rows = List.filter_map (fun l ->
    match List.filter (( <> ) "") (String.split_on_char ' ' (String.trim l)) with
    | [] -> None | name :: rest -> Some (name, rest)) lines in
  let first, rows = match rows with ("table", h) :: rows -> h, rows | _ -> failwith (file ^ ": no line `table` at the top") in
  List.iter (fun (n, _) -> if not (List.mem n ["terrain"; "plains"; "slopes"; "with_plains"; "with_slopes"])
    then failwith (file ^ ": " ^ n)) rows;
  let all name = List.filter_map (fun (n, v) -> if n = name then Some (ints (List.map (whole file) v)) else None) rows in
  let one name = match all name with [v] -> v | _ -> failwith (file ^ ": one line expected for " ^ name) in
  let count name = string_of_int (List.length (all name)) in
  if first <> ["zone"; zone; "terrain"; count "terrain"; "plains"; count "plains"; "slopes"; count "slopes"; "unit"; "10000"]
  then failwith (sprintf "%s: the top says `%s`, and zone %s with %s, %s and %s centres is expected" file
    (String.concat " " first) zone (count "terrain") (count "plains") (count "slopes"));
  let table name : points = Iarray.of_list (all name) in
  { of_terrain = table "terrain"; of_plains = table "plains"; of_slopes = table "slopes";
    with_plains = one "with_plains"; with_slopes = one "with_slopes" }

let numbers a = String.concat ";" (List.map string_of_int (Iarray.to_list a))
let figures (f : figures) =
  sprintf "%d,%d,%d,%b,%d,%d,%s,%s" f.label f.gap f.slack f.safe f.whole f.total (numbers f.parts) (numbers f.shares)
let line (o : outcome) = String.concat "," [figures o.terrain; figures o.plains; figures o.slopes]
let head = String.concat "," (List.concat_map (fun s ->
  List.map (fun c -> s ^ "_" ^ c) ["label"; "gap"; "slack"; "safe"; "whole"; "total"; "parts";
    "shares"]) ["terrain"; "plains"; "slopes"])

(* {1 Maps} *)

type window = { uid : string; width : int; at : int; ground : int array }

let windows file =
  let get k = function `Assoc l -> List.assoc k l | _ -> failwith file in
  let int = function `Int i -> i | _ -> failwith file and list = function `List l -> l | _ -> failwith file in
  let j = (Yojson.Safe.from_file file : Yojson.Safe.t) in
  List.map int (list (get "years" j)),
  List.map (fun w -> { uid = (match get "uid" w with `String s -> s | _ -> failwith file);
    width = int (get "width" w);
    at = int (get "at" w); ground = Array.of_list (List.map int (list (get "ground" w))) }) (list (get "windows" j))

let bytes ic at n = In_channel.seek ic (Int64.of_int at); Option.get (In_channel.really_input_string ic n)

(* A zone from bytes, with 254 for each pixel outside. The proved program refuses maps whose
   outlines differ. *)
let zone (w : window) (values : string) : Zone.rows =
  Input.rows (Array.length w.ground) (fun r ->
    let at i = r * w.width + i in
    Input.row w.width (fun i -> values.[at i] <> '\254') (fun i -> Char.code values.[at i]))

let landforms name (w : window) values : Zone.rows =
  String.iter (fun c -> let v = Char.code c in
    if not (1 <= v && v <= 11 || v = 254 || v = 255) then failwith (sprintf "%s: %s: %d is no landform" name w.uid v)) values;
  zone w values

(* The file has just the bytes of the windows, [times] for each pixel. *)
let opened name times windows =
  let ic = In_channel.open_bin name in
  let need = times * List.fold_left (fun n w -> n + w.width * Array.length w.ground) 0 windows in
  if In_channel.length ic <> Int64.of_int need then
    failwith (sprintf "%s has %Ld bytes and not %d" name (In_channel.length ic) need);
  ic

let distinct name windows =
  let ids = List.map (fun w -> w.uid) windows in
  if List.length (List.sort_uniq compare ids) <> List.length ids then failwith (name ^ ": a watershed is there twice")

let maps pixels landform coarse years c rule number out =
  let all, fine = windows (pixels ^ ".json") in
  let index y = match List.find_index (( = ) y) all with Some i -> i | None -> failwith (sprintf "no map of %d" y) in
  let ya, yb, yc = match years with
    | [a; b; c] when a < b && b < c -> index a, index b, index c
    | _ -> failwith "YEARS: three expected, in order of time" in
  let big = if coarse = "-" then [] else snd (windows (coarse ^ ".json")) in
  distinct pixels fine; distinct coarse big;
  let area_of (w : window) : Zone.areas = Input.areas (Array.length w.ground) (fun r -> if number then 1
    else w.ground.(r)) in
  let cover = opened (pixels ^ ".bin") (List.length all) fine and form = opened landform 1 fine in
  let rough = if coarse = "-" then None else Some (opened (coarse ^ ".bin") 1 big) in
  let part = out ^ ".part" in
  Out_channel.with_open_bin part (fun ch ->
    fprintf ch "uid,size,%s\n" head;
    List.iter (fun w ->
      let n = w.width * Array.length w.ground in
      let form_bytes = bytes form (w.at / List.length all) n in
      let ground : Zone.areas = area_of w in
      let relief : Zone.rows = landforms landform w form_bytes in
      let forms : Zone.rows = match rough with
        | None -> relief
        | Some ic -> let b = List.find (fun b -> b.uid = w.uid) big in
          landforms coarse b (bytes ic b.at (b.width * Array.length b.ground)) in
      let forms_ground : Zone.areas = area_of (if coarse = "-" then w else List.find (fun b -> b.uid = w.uid) big) in
      let year i : Zone.rows = zone w (bytes cover (w.at + i * n) n) in
      let size = ref 0 in
      Array.iteri (fun r g -> for i = 0 to w.width - 1 do
        if form_bytes.[r * w.width + i] <> '\254' then size := !size + g done) w.ground;
      let o = terrain_labels rule c { forms; forms_ground; relief; a = year ya; b = year yb; c = year yc;
        ground } !size in
      if o.status <> 0 then failwith (sprintf "%s: refused, status %d" w.uid o.status);
      fprintf ch "%s,%d,%s\n" w.uid !size (line o)) fine);
  Sys.rename part out

(* {1 Cases}  A line each, of whole numbers: tie (0 lowest, 1 latest, 2 nothing), own, empty, least,
   size, the number of pixels of the first map with landform, area and inside for each, and the
   number of pixels of the second with landform, three classes, area and inside. A row has one
   pixel. The answer has the status and the figures. *)
let cases c =
  let rec go () =
    match In_channel.input_line stdin with
    | None -> ()
    | Some l ->
      let v = Array.of_list (List.map int_of_string (String.split_on_char ' ' l)) in
      let tie = [|Lowest; Latest; Nothing|].(v.(0)) in
      let rule = { tie; own = v.(1) = 1; empty = v.(2) = 1; least = v.(3) } in
      let n = v.(5) in
      let first r k = v.(6 + 3 * r + k) in
      let at = 7 + 3 * n in
      let m = v.(at - 1) in
      let second r k = v.(at + 6 * r + k) in
      let zone n inside value : Zone.rows = Input.rows n (fun r -> Input.row 1 (fun _ -> inside r = 1) (fun _
        -> value r)) in
      let map k : Zone.rows = zone m (fun r -> second r 5) (fun r -> second r k) in
      let o = terrain_labels rule c {
        forms = zone n (fun r -> first r 2) (fun r -> first r 0); forms_ground = Input.areas n (fun r -> first r 1);
        relief = map 0; a = map 1; b = map 2; c = map 3; ground = Input.areas m (fun r -> second r 4) } v.(4) in
      printf "%d,%s\n" o.status (line o);
      go () in
  go ()

let () =
  match Sys.argv with
  | [|_; "cases"; c; z|] -> cases (centres c z)
  | [|_; "maps"; pixels; landform; coarse; years; c; z; t; divisor; empty; hectares; weight; out|] ->
    let rule = { tie = tie t; own = choice divisor ["own", true; "both", false];
      empty = choice empty ["count", true; "leave", false]; least = min 4_000_001 (whole "HECTARES" hectares) * 100_000_000 } in
    maps pixels landform coarse (List.map (whole "YEARS") (String.split_on_char ',' years)) (centres c z) rule
      (choice weight ["number", true; "area", false]) out
  | _ -> failwith "expected cases CENTRES ZONE, or maps PIXELS LANDFORM COARSE YEARS CENTRES ZONE TIE DIVISOR EMPTY HECTARES WEIGHT OUT.csv"
