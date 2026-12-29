(* One line of whole numbers to one line of answer, for [Run] and [Edges]. This file is not proved.

   Every map is given row by row, after its numbers of rows R and of columns C. [ground] has R numbers.
     trees R C ground map                         cm2 m2 unknown
     single R C ground map                        cm2 m2 unknown
     sown N season R C ground map_1 ... map_N     percent NOW EIGHT PERCENT LEVEL, large J, never or no common land;
                                                  after each the area of the common land of the season and of all land
     label RUNS class soil                        curve number of a class of Dynamic World; RUNS is 1 when the rain on water runs off
     land RUNS kind season soil                   the same for a class of the yearly map
     density gap N inside division s1 s2 s3 d1 d2 d3    columns of N numbers; far, then fitted and predicted of test and application
     target R C value HAS gap side map            the distances; HAS is 1 when there is a value for no data
     roads R C ground map    drainage R C ground map    settlements TIE R C ground map_1 map_2 map_3
     index CLIP in out in out R C east south zone map    the indexes at the small scale and at the large one
   The same programs with maps, rows and columns of any lengths, to see what is refused:
     uneven G ground R (C row) ...                trees, single and target 6 with a width of 1000, with a line between them
     sown_of N season G ground (R C map) ...      as sown, each map with its own size
     years TIE N G ground (R C map) ...           as settlements, with N years
     units RUNS season N kind ... M soil ...      the curve numbers of N units, with the classes of the yearly map
     density_of year1 year2 year3 ahead ...       then as density
     index_of CLIP in out in out  N east ... M south ...  R C zone  R C map
   RUNS, HAS and CLIP are 0 or 1, and TIE is 0 lowest, 1 latest or 2 no class. A refusal of the program is the word
   refused. A line that is no job raises [Bad]: too few or too many words, a word that is no whole number, a negative count,
   another RUNS, HAS, CLIP or TIE, and for the index a ring or a number that the types of [Landforms] cannot hold. *)

exception Bad of string

let space = Two_codes.space ()
let risk_space = Fill.blank 200_000 0

let numbers text = String.split_on_char ' ' text |> List.filter (fun w -> w <> "")

let answer (text : string) : string =
  let words = ref (numbers text) in
  let word () = match !words with [] -> raise (Bad "too few") | w :: rest -> words := rest; w in
  let int () = match int_of_string_opt (word ()) with Some v -> v | None -> raise (Bad "no number") in
  let count () = let n = int () in if n < 0 || n > 100_000_000 then raise (Bad "count") else n in
  let flag () = match int () with 0 -> false | 1 -> true | _ -> raise (Bad "neither 0 nor 1") in
  let row n : int iarray = Iarray.of_array (Array.init n (fun _ -> int ())) in
  let rows n (each : unit -> int iarray) : int iarray iarray = Iarray.of_array (Array.init n (fun _ -> each ())) in
  let several n (each : unit -> int iarray iarray) : int iarray iarray iarray = Iarray.of_array (Array.init n (fun _ -> each ())) in
  let map r c = rows r (fun () -> row c) in
  let sized () = let r = count () in let c = count () in map r c in
  let listed () = row (count ()) in
  let show l = String.concat " " (List.map string_of_int l) in
  let cells (a : int iarray) = List.init (Iarray.length a) (fun i -> Values.get a i) in
  let all (g : int iarray iarray) = String.concat " " (List.map (fun r -> show (cells r)) (Array.to_list (Iarray.to_array g))) in
  let figure (o : Two_codes.figure option) = match o with None -> "refused" | Some f -> show [f.cm2; f.m2; f.unknown] in
  let plot () : Two_codes.plot = let r = count () in let c = count () in let ground = row r in { values = map r c; ground } in
  let curve (a : Curve_number.answer) = match a with
    | Number n -> string_of_int n | Holds_all -> "holds all" | No_cover -> "no cover" | No_group -> "no group" | No_season -> "no season" | Differs -> "differs" in
  let sown season ground maps = match Sown_percent.sown_percent space { maps; ground; season } with
    | Refused -> "refused"
    | Found (l, f) ->
      (match f with
       | No_common -> "no common land " | Large j -> "large " ^ string_of_int j ^ " " | Never -> "never "
       | Percent f -> "percent " ^ show [f.now; f.eight; f.percent; f.level] ^ " ") ^ show [l.common; l.all] in
  let tie () : Plant.Spec.tie = match int () with 0 -> Lowest | 1 -> Latest | 2 -> No_class | _ -> raise (Bad "tie") in
  let feature feature ground = match Plant.To_feature.to_feature { feature; ground } with None -> "refused" | Some m -> all m.distances in
  let target values target gap side = match Plant.To_target.to_target { values; target; gap; side } with None -> "refused" | Some m -> all m.distances in
  let density y1 y2 y3 ahead =
    let gap = int () in let n = count () in
    let inside = row n in let division = row n in let s1 = row n in let s2 = row n in let s3 = row n in
    let d1 = row n in let d2 = row n in let d3 = row n in
    let m : Forest.Risk_spec.maps = { inside; division; s1; s2; s3; d1; d2; d3; year1 = Bigint.of_int y1; year2 = Bigint.of_int y2; year3 = Bigint.of_int y3; gap; ahead } in
    if Iarray.length inside = n && Iarray.length division = n && Iarray.length s1 = n && Iarray.length s2 = n && Iarray.length s3 = n
       && Iarray.length d1 = n && Iarray.length d2 = n && Iarray.length d3 = n then
      (match Forest.Density.density risk_space m with
       | Bad_maps -> "refused" | No_classes -> "no classes"
       | Densities b -> show (b.threshold.far :: List.concat_map cells [b.test.fitted; b.test.predicted; b.application.fitted; b.application.predicted]))
    else raise (Bad "columns") in
  let grid (g : int iarray iarray) : Relief.Landforms_spec.grid =
    let cell v : Relief.Landforms_spec.cell =
      if v = -1_000_000_000_000 || (-20_000_000_000 <= v && v <= 20_000_000_000) then v else raise (Bad "range") in
    let line (l : int iarray) : Relief.Landforms_spec.line =
      let l = Iarray.of_array (Array.map cell (Iarray.to_array l)) in if Iarray.length l <= 40_000 then l else raise (Bad "row") in
    let g = Iarray.of_array (Array.map line (Iarray.to_array g)) in
    if Iarray.length g <= 40_000 then g else raise (Bad "rows") in
  let index maps =
    let clip = flag () in
    let ring () : Relief.Landforms.annulus =
      let inner = int () in let outer = int () in
      if 0 <= inner && inner < outer && outer <= 100 then { inner; outer } else raise (Bad "ring") in
    let small = ring () in let large = ring () in
    let rule : Relief.Landforms.rule = { small; large; clip; limit = Fixed 1000 } in
    let m : Relief.Landforms.land_maps = maps () in
    let o = Relief.Position_index.position_index rule m (Relief.Landforms.from_elevation rule m) in
    if o.answer.found.status = 1 then (if Iarray.length o.small + Iarray.length o.large = 0 then "refused" else raise (Bad "maps after a refusal"))
    else begin
      let show_grid (g : Relief.Landforms_spec.grid) = List.concat_map (fun (l : Relief.Landforms_spec.line) -> List.map (fun (c : Relief.Landforms_spec.cell) -> (c :> int)) (Array.to_list (Iarray.to_array l))) (Array.to_list (Iarray.to_array g)) in
      show (show_grid o.small @ show_grid o.large) end in
  let result = match word () with
    | "trees" -> figure (Trees.trees space (plot ()))
    | "single" -> figure (Single.single space (plot ()))
    | "uneven" ->
      let ground = listed () in let values = rows (count ()) listed in
      figure (Trees.trees space { values; ground }) ^ " | " ^ figure (Single.single space { values; ground }) ^ " | " ^ target values 6 None 1000
    | "sown" ->
      let n = count () in let season = int () in let r = count () in let c = count () in let ground = row r in
      sown season ground (several n (fun () -> map r c))
    | "sown_of" -> let n = count () in let season = int () in let ground = listed () in sown season ground (several n sized)
    | "label" -> let runs = flag () in let label = int () in let soil = int () in curve (Curve_number.of_label runs label soil)
    | "land" -> let runs = flag () in let kind = int () in let season = int () in let soil = int () in curve (Curve_number.of_land runs kind season soil)
    | "units" ->
      let water_runs_off = flag () in let season = int () in let kind = listed () in let soil = listed () in
      let none : int iarray = Iarray.of_array [||] in
      (match Curve_number.units { kind; soil; gradient = none; area = none; years = 1; water_runs_off } season with None -> "refused" | Some r -> show (cells r))
    | "density" -> density 2005 2010 2015 1
    | "density_of" -> let y1 = int () in let y2 = int () in let y3 = int () in let ahead = int () in density y1 y2 y3 ahead
    | "target" ->
      let r = count () in let c = count () in let value = int () in let has = flag () in let gap = int () in let side = int () in
      target (map r c) value (if has then Some gap else None) side
    | "roads" -> let r = count () in let c = count () in let ground = row r in feature (Roads (map r c)) ground
    | "drainage" -> let r = count () in let c = count () in let ground = row r in feature (Drainage (map r c)) ground
    | "settlements" ->
      let t = tie () in let r = count () in let c = count () in let ground = row r in feature (Settlements (t, several 3 (fun () -> map r c))) ground
    | "years" -> let t = tie () in let n = count () in let ground = listed () in feature (Settlements (t, several n sized)) ground
    | "index" -> index (fun () ->
        let r = count () in let c = count () in let east = row r in let south = row r in
        let area = grid (map r c) in let ground = grid (map r c) in { ground; area; east; south })
    | "index_of" -> index (fun () ->
        let east = listed () in let south = listed () in let area = grid (sized ()) in let ground = grid (sized ()) in { ground; area; east; south })
    | w -> raise (Bad ("no job " ^ w)) in
  if !words <> [] then raise (Bad "too many");
  result
