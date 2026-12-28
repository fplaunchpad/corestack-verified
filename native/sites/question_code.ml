(* The code for the questions about pixels: reading, refusing and answering. *)
open Number_spec
open Pixel_spec
open Names_spec
open Question_spec
open Pixel_code
module View = Vox_string_view

(* {1 Reading} *)

let (size_of @ total) (s : string) (q : question) (k : int) : {n : int | n = size (View.contents s) q k} = ghost_ (size_def (View.contents s) q k); number_of s (head q + k)
let rec (start_of @ total) (s : string) (q : question) (k : int) : {n : int | n = start (View.contents s) q k} =
  ghost_ (start_def (View.contents s) q k);
  if 0 < k && k <= maps q then start_of s q (k - 1) + (if weighted q then 2 * size_of s q (k - 1) else size_of s q (k - 1)) else head q + maps q
[@@decreases let k : int = k in if 0 < k then k else 0]
let (question_from @ total) (s : string) : {q : question option | q === question_of (View.contents s)} =
  ghost_ (question_of_def (View.contents s));
  let a = number_of s 1 in let c = number_of s 2 in let d = number_of s 3 in
  match number_of s 0 with
  | 1 -> if choice a 1 then Some (Figures (a = 1, c)) else None
  | 2 -> if choice a 1 && 1 <= c && c <= 6 && choice d 1 then Some (Frequent (a = 1, c, d = 0)) else None
  | 3 -> if choice a 2 && choice c 1 then Some (Soil (4 + a, c = 0)) else None
  | 4 -> Some Nutrients
  | 5 -> if choice a 2 then Some (Site (4 + a)) else None
  | _ -> None
let rec (whole_from @ total) (s : string) (q : question) (k : int) : {t : bool | t = sizes_whole (View.contents s) q k} =
  ghost_ (sizes_whole_def (View.contents s) q k); if 0 <= k && k < maps q then (if 0 <= size_of s q k then whole_from s q (k + 1) else false) else true
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let (read_from @ total) (s : string) : {q : question option | q === read (View.contents s)} =
  ghost_ (read_def (View.contents s));
  match question_from s with None -> None | Some q -> if head q + maps q <= count_of s then (if whole_from s q 0 then Some q else None) else None
let (map_from @ total) (s : string) (q : question) (k : int) : {m : map | m === map_of (View.contents s) q k} =
  ghost_ (map_of_def (View.contents s) q k);
  let c = column q k in let n = size_of s q k in let at = start_of s q k in
  { values = at; weights = (if weighted q then at + n else -1); n; void = c.void; low = c.low; high = c.high }

(* {1 Refusals} *)

let rec (weights_ok @ total) (s : string) (at : int) (all : bool @ ghost) (n : {n : int | all = weights_right (View.contents s) at n}) : {t : bool | t = all} =
  ghost_ (weights_right_def (View.contents s) at n);
  if 0 < n then (let v = number_of s (at + n - 1) in if 1 <= v && v <= 1_000_000_000_000 then weights_ok s at (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (values_ok @ total) (s : string) (figure : figure) (at : int) (all : bool @ ghost) (n : {n : int | all = values_right (View.contents s) figure at n}) : {t : bool | t = all} =
  ghost_ (values_right_def (View.contents s) figure at n);
  if 0 < n then (if value_right figure (number_of s (at + n - 1)) then values_ok s figure at (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let (map_ok @ total) (s : string) (q : question) (what : check) (k : int) : {t : bool | t = map_right (View.contents s) q what k} =
  let b = ghost_ (View.contents s) in ghost_ (map_right_def b q what k);
  let m = map_from s q k in
  match what with
  | Sizes -> m.n <= 1_000_000_000
  | Weights -> if m.weights < 0 then true else weights_ok s m.weights (ghost_ (weights_right b m.weights m.n)) m.n
  | Values -> let f = (column q k).figure in values_ok s f m.values (ghost_ (values_right b f m.values m.n)) m.n
let rec (maps_ok @ total) (s : string) (q : question) (what : check) (k : int) : {t : bool | t = maps_right (View.contents s) q what k} =
  ghost_ (maps_right_def (View.contents s) q what k); if 0 <= k && k < maps q then (if map_ok s q what k then maps_ok s q what (k + 1) else false) else true
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let (refusal_of @ total) (s : string) (q : question) : {v : int | v = refusal (View.contents s) q} =
  ghost_ (refusal_def (View.contents s) q);
  if not (maps_ok s q Sizes 0) then 10
  else if View.length s <> 8 * start_of s q (maps q) then 2
  else if not (maps_ok s q Weights 0) then 11
  else if not (maps_ok s q Values 0) then 12
  else if not (percent_right q) then 13
  else 0

(* {1 Figures} *)

let[@def] coded_figure (f : figure) : bool = match f with Code _ -> true | Class _ -> true | Water -> true | Way -> true | _ -> false
let[@def] narrow (c : column) : bool = -1_000_000 <= c.low && c.high <= 1_000_000 && coded_figure c.figure
let (classes_told @ total) (f : {f : figure | coded_figure f}) (void : bool) (t : int) (before : bool) : {u : unit | narrow (classes f void t before)} =
  classes_def f void t before; any_code_def f void; first_code_def t; last_code_def t; narrow_def (classes f void t before)
let (soil_told @ total) (j : int) (drains : int) (before : bool) : {u : unit | narrow (soil_class j drains before)} =
  soil_class_def j drains before; coded_figure_def (Class 1); coded_figure_def (Class 2); coded_figure_def Water; coded_figure_def (Class drains);
  classes_told (Class 1) true 1 before; classes_told (Class 2) true 2 before; classes_told Water true 3 before; classes_told (Class drains) (drains <> 4) drains before
(* The limits of a column are those that the code for its figure needs. *)
let (column_told @ total) (q : question) (k : int) : {u : unit | let c = column q k in narrow c || (not (coded_figure c.figure) && -10_000_000_000_000 <= c.low && c.high <= 10_000_000_000_000)} =
  let c = column q k in column_def q k; coded_figure_def c.figure; narrow_def c;
  match q with
  | Figures (z, p) -> any_value_def (Five p) z
  | Frequent (z, t, before) -> coded_figure_def (Code t); classes_told (Code t) z t before
  | Soil (d, before) -> any_value_def Mean true; soil_told (k - 8) d before
  | Nutrients -> any_value_def Fourteen false
  | Site d -> any_value_def Mean_and_share false; any_value_def Mean_and_share true; any_value_def Distance false; soil_told 0 d true; soil_told 1 d true; soil_told 2 d true; soil_told 3 d true

let (way_of @ total) (s : string) (m : {m : map | Class_code.coded m}) : {f : field | f === way (View.contents s) m} =
  ghost_ (way_def (View.contents s) m);
  let c = Class_code.winner_of s m in
  if c <> missing then Number (Bigint.of_int c) else if Bigint.equal (known_of s { m with low = flat; high = flat }) 0Z then Nothing else Word (flat_word ())
let (eleven_fair @ total) (u : unit) : {u : unit | Percent_code.fair_percents (eleven ())} =
  let f = Percent_code.fair_percents_def in eleven_def (); f [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ];
  f [ 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 70Z; 80Z; 90Z; 95Z ]; f [ 80Z; 90Z; 95Z ]; f [ 90Z; 95Z ]; f [ 95Z ]; f []
let (figures_of @ total) (s : string) (f : {f : figure | match f with Five p -> 0 <= p && p <= 100_000_000 | _ -> true}) (m : {m : map | if coded_figure f then Class_code.coded m else Percent_code.fair m}) (rest : field list) :
    {r : field list | r === figures (View.contents s) f m rest} =
  let b = ghost_ (View.contents s) in ghost_ (figures_def b f m rest; coded_figure_def f);
  match f with
  | Five p ->
    let c = Bigint.of_int (Int.Refined.div p 1_000_000) in
    ghost_ (Percent_code.fair_percents_def [ c ]; Percent_code.fair_percents_def []; percentiles_def b m [ c ] rest; percentiles_def b m [] rest);
    let l = Percent_code.percentiles_of s m [ c ] rest in Number (known_of s m) :: share_of s m :: mean_of s m :: smallest_of s m 1Z :: l
  | Mean -> mean_of s m :: rest
  | Mean_and_share -> mean_of s m :: share_of s m :: rest
  | Fourteen -> ghost_ (eleven_fair ()); let l = Percent_code.percentiles_of s m (eleven ()) rest in Number (known_of s m) :: share_of s m :: mean_of s m :: l
  | Distance -> smallest_of s m 1_000Z :: rest
  | Way -> way_of s m :: rest
  | _ -> class_field f (Class_code.winner_of s m) :: rest

(* {1 What an accepted file has} *)

let rec (size_told @ total) (b : bytes) (q : {q : question | sizes_whole b q 0 && maps_right b q Sizes 0}) (k : {k : int | 0 <= k && k < maps q}) (j : {j : int | 0 <= j && j <= k && sizes_whole b q j && maps_right b q Sizes j}) :
    {u : unit | 0 <= size b q k && size b q k <= 1_000_000_000} =
  sizes_whole_def b q j; maps_right_def b q Sizes j; if j = k then begin map_right_def b q Sizes k; map_of_def b q k end else size_told b q k (j + 1)
[@@decreases let k : int = k in let j : int = j in if 0 <= j && j <= k then k - j else 0]
let (some_question @ total) (b : bytes) : {u : unit | match read b with Some q -> question_of b === Some q && head q + maps q <= count b && sizes_whole b q 0 | None -> true} = read_def b
(* What is known of a file with this question that is not refused. *)
let[@def] accepted (b : bytes) (q : question) : bool @ ghost = ghost_ (read b === Some q && refusal b q = 0)
let (accepted_told @ total) (b : bytes) (q : {q : question | accepted b q}) :
    {u : unit | read b === Some q && sizes_whole b q 0 && maps_right b q Sizes 0 && maps_right b q Weights 0 && maps_right b q Values 0 && percent_right q && Iarray.length b = 8 * start b q (maps q)} =
  accepted_def b q; refusal_def b q; some_question b
let rec (all_figures_of @ total) (s : string) (q : {q : question | accepted (View.contents s) q}) (k : int) : {l : field list | l === all_figures (View.contents s) q k} =
  let b = ghost_ (View.contents s) in ghost_ (all_figures_def b q k);
  if 0 <= k && k < maps q then begin
    let rest = all_figures_of s q (k + 1) in let m = map_from s q k in let f = (column q k).figure in
    ghost_ (accepted_told b q; size_told b q k 0; map_of_def b q k; column_told q k; narrow_def (column q k); Class_code.coded_def m; Percent_code.fair_def m; percent_right_def q; column_def q k;
      match q with Figures (z, p) -> any_value_def (Five p) z | Frequent (z, t, w) -> classes_def (Code t) z t w; any_code_def (Code t) z
      | Soil (d, w) -> soil_told (k - 8) d w; coded_figure_def f; any_value_def Mean true | Nutrients -> any_value_def Fourteen false
      | Site d -> any_value_def Mean_and_share false; any_value_def Mean_and_share true; any_value_def Distance false; soil_told 0 d true; soil_told 1 d true; soil_told 2 d true; soil_told 3 d true;
        narrow_def (soil_class 0 d true); narrow_def (soil_class 1 d true); narrow_def (soil_class 2 d true); narrow_def (soil_class 3 d true); coded_figure_def f);
    figures_of s f m rest end
  else []
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
