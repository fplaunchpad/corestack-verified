(* Reads cases from standard input and writes one line for each. Not verified. A case is the
   number of a catalogue entry, then its numbers, where an array is its length and its items. *)
let () =
  let int () = Scanf.scanf " %d" Fun.id in
  let array () = let n = int () in Iarray.of_list (List.init n (fun _ -> int ())) in
  let p = Printf.printf in
  let rec go () =
    (match Scanf.scanf " %s" Fun.id with
     | "" -> raise End_of_file
     | "53" ->
       let weeks = array () in
       let past = array () in
       let past : {p : int iarray | Iarray.length p <= 1_000} = assume_ past in
       p "%d\n" (Rain_deviation.deviation weeks 0 past).q
     | "94" ->
       let maps = array () in
       let crops = int () in
       p "%d\n" (Merged_land_cover.merged_of maps crops (int ()))
     | "111" ->
       let y = Iarray.get (array ()) in
       let before = (Forest_gain.usual (y 0) (y 1) (y 2)).g in
       p "%d\n" (Forest_gain.change before (Forest_gain.usual (y 3) (y 4) (y 5)).g)
     | "112" ->
       let y = Iarray.get (array ()) in
       let before = (Crop_intensity_change.usual (y 0) (y 1) (y 2)).g in
       p "%d\n" (Crop_intensity_change.change before (Crop_intensity_change.usual (y 3) (y 4) (y 5)).g)
     | "185" -> let before = int () in p "%d\n" (Forest_loss_and_gain.change before (int ()))
     | "195" ->
       let pixels = array () in
       let from = int () in
       let until = int () in
       let pixels : {p : int iarray | Iarray.length p <= 1_000_000_000} = assume_ pixels in
       let from : Yearly_forest_loss.year = assume_ from in
       let until : Yearly_forest_loss.year = assume_ until in
       p "%d\n" (Yearly_forest_loss.rate pixels from until)
     | "205" ->
       let products = array () in
       let parts = array () in
       let powers = array () in
       let days = array () in
       let years = int () in
       let parts : Fire_figures.pixels = assume_ parts in
       let days : Fire_figures.pixels = assume_ days in
       let years : {y : int | 1 <= y && y <= 1_000} = assume_ years in
       p "%d %d %d\n" (Fire_figures.mean products parts) (Fire_figures.highest_of powers) (Fire_figures.count days years)
     | "206" -> let a = int () in let b = int () in p "%d\n" (Tree_mask.mask_of a b (int ())).m
     | "221" ->
       let usual = int () = 1 in
       let project = int () = 1 in
       let score = int () in
       p "%d\n" (Suitability_class.suitability_of usual project score (int ()))
     | "251" -> let s = int () in p "%d\n" (Prediction_year.year_of s (int ()))
     | "270" ->
       let a = array () in
       let a : {a : int iarray | Iarray.length a <= 1_000} = assume_ a in
       p "%d %d %b\n" (Dry_spell_figures.average a) (Dry_spell_figures.longest_of a) (Dry_spell_figures.often a).b
     | "291" ->
       let label = array () in
       let weeks = Drought_weeks.weeks label in
       p "%d %d %d %d\n" (weeks 0) (weeks 1) (weeks 2) (weeks 3)
     | k -> failwith k);
    go ()
  in
  try go () with End_of_file -> ()
