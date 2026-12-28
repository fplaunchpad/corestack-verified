(* One line of whole numbers to one line of answer, for [Run] and [Edges]. This file is not proved.

   Every map is given row by row, after its numbers of rows R and of columns C. [ground] has R numbers.
     trees R C ground map                         cm2 m2 unknown
     single R C ground map                        cm2 m2 unknown
     sown N season R C ground map_1 ... map_N     percent NOW EIGHT PERCENT LEVEL, gap J, large J, never
     label RUNS class soil                        curve number of a class of Dynamic World; RUNS is 1 when the rain on water runs off
     land RUNS kind season soil                   the same for a class of the yearly map
     density gap N inside division s1 s2 s3 d1 d2 d3    columns of N numbers; far, then fitted and predicted of test and application
     target R C value HAS gap side map            the distances; HAS is 1 when there is a value for no data
     roads R C ground map    drainage R C ground map    settlements TIE R C ground map_1 map_2 map_3
     index CLIP in out in out R C east south zone map    the indexes at the small scale and at the large one
   A refusal is the word refused. *)

exception Bad of string

let numbers text = String.split_on_char ' ' text |> List.filter (fun w -> w <> "")

let answer (text : string) : string =
  let words = ref (numbers text) in
  let word () = match !words with [] -> raise (Bad "too few") | w :: rest -> words := rest; w in
  let int () = match int_of_string_opt (word ()) with Some v -> v | None -> raise (Bad "no number") in
  let count () = let n = int () in if n < 0 || n > 100_000_000 then raise (Bad "count") else n in
  let row n : int iarray = let a = Array.make n 0 in for i = 0 to n - 1 do a.(i) <- int () done; Iarray.of_array a in
  let map r c : int iarray iarray = let a = Array.make r (Iarray.of_array [||] : int iarray) in for i = 0 to r - 1 do a.(i) <- row c done; Iarray.of_array a in
  let show l = String.concat " " (List.map string_of_int l) in
  let cells (a : int iarray) = List.init (Iarray.length a) (fun i -> Values.get a i) in
  let all (g : int iarray iarray) = String.concat " " (List.map (fun r -> show (cells r)) (Array.to_list (Iarray.to_array g))) in
  let figure (o : Two_codes.figure option) = match o with None -> "refused" | Some f -> show [f.cm2; f.m2; f.unknown] in
  let plot () : Two_codes.plot = let r = count () in let c = count () in let ground = row r in { values = map r c; ground } in
  let curve (a : Curve_number.answer) = match a with
    | Number n -> string_of_int n | Holds_all -> "holds all" | No_cover -> "no cover" | No_group -> "no group" | Differs -> "differs" in
  let feature make = let r = count () in let c = count () in let ground = row r in
    match Plant.To_feature.to_feature { feature = make r c; ground } with None -> "refused" | Some m -> all m.distances in
  let result = match word () with
    | "trees" -> figure (Trees.trees (plot ()))
    | "single" -> figure (Single.single (plot ()))
    | "sown" ->
      let n = count () in let season = int () in let r = count () in let c = count () in let ground = row r in
      let maps = Array.make n (Iarray.of_array [||] : int iarray iarray) in
      for i = 0 to n - 1 do maps.(i) <- map r c done;
      (match Sown_percent.sown_percent { maps = Iarray.of_array maps; ground; season } with
       | Refused -> "refused" | Gap j -> "gap " ^ string_of_int j | Large j -> "large " ^ string_of_int j | Never -> "never"
       | Percent f -> "percent " ^ show [f.now; f.eight; f.percent; f.level])
    | "label" -> let runs = int () = 1 in let label = int () in let soil = int () in curve (Curve_number.of_label runs label soil)
    | "land" -> let runs = int () = 1 in let kind = int () in let season = int () in let soil = int () in curve (Curve_number.of_land runs kind season soil)
    | "density" ->
      let gap = int () in let n = count () in
      let inside = row n in let division = row n in let s1 = row n in let s2 = row n in let s3 = row n in
      let d1 = row n in let d2 = row n in let d3 = row n in
      let m : Forest.Risk_spec.maps = { inside; division; s1; s2; s3; d1; d2; d3; year1 = Bigint.of_int 2005; year2 = Bigint.of_int 2010; year3 = Bigint.of_int 2015; gap; ahead = 1 } in
      if Iarray.length inside = n && Iarray.length division = n && Iarray.length s1 = n && Iarray.length s2 = n && Iarray.length s3 = n
         && Iarray.length d1 = n && Iarray.length d2 = n && Iarray.length d3 = n then
        (match Forest.Density.density (Fill.blank 200_000 0) m with
         | Bad_maps -> "refused" | No_classes -> "no classes"
         | Densities b -> show (b.threshold.far :: List.concat_map cells [b.test.fitted; b.test.predicted; b.application.fitted; b.application.predicted]))
      else raise (Bad "columns")
    | "target" ->
      let r = count () in let c = count () in let target = int () in let has = int () in let gap = int () in let side = int () in
      let values = map r c in
      (match Plant.To_target.to_target { values; target; gap = (if has = 1 then Some gap else None); side } with None -> "refused" | Some m -> all m.distances)
    | "roads" -> feature (fun r c -> Roads (map r c))
    | "drainage" -> feature (fun r c -> Drainage (map r c))
    | "settlements" ->
      let tie : Plant.Spec.tie = match int () with 0 -> Lowest | 1 -> Latest | _ -> No_class in
      feature (fun r c -> let a = map r c in let b = map r c in let d = map r c in Settlements (tie, Iarray.of_array [| a; b; d |]))
    | "index" ->
      let clip = int () = 1 in
      let ring () : Relief.Landforms.annulus =
        let inner = int () in let outer = int () in
        if 0 <= inner && inner < outer && outer <= 100 then { inner; outer } else raise (Bad "ring") in
      let small = ring () in let large = ring () in
      let r = count () in let c = count () in let east = row r in let south = row r in
      let grid () : Relief.Landforms_spec.grid =
        let cell v : Relief.Landforms_spec.cell =
          if v = -1_000_000_000_000 || (-20_000_000_000 <= v && v <= 20_000_000_000) then v else raise (Bad "range") in
        let line (l : int iarray) : Relief.Landforms_spec.line =
          let l = Iarray.of_array (Array.map cell (Iarray.to_array l)) in if Iarray.length l <= 40_000 then l else raise (Bad "row") in
        let g = Iarray.of_array (Array.map line (Iarray.to_array (map r c))) in
        if Iarray.length g <= 40_000 then g else raise (Bad "rows") in
      let area = grid () in let ground = grid () in
      let o = Relief.Position_index.position_index { small; large; clip; limit = Fixed 1000 } { ground; area; east; south } in
      if o.answer.found.status = 1 then "refused" else begin
        let show_grid (g : Relief.Landforms_spec.grid) = List.concat_map (fun (l : Relief.Landforms_spec.line) -> List.map (fun (c : Relief.Landforms_spec.cell) -> (c :> int)) (Array.to_list (Iarray.to_array l))) (Array.to_list (Iarray.to_array g)) in
        show (show_grid o.small @ show_grid o.large) end
    | w -> raise (Bad ("no job " ^ w)) in
  if !words <> [] then raise (Bad "too many");
  result
