(* The fields of a question about pixels say what the second statement asks, the refusals included. *)
open Number_spec
open Pixel_spec
open Question_spec
open Question_code
open Plain
open Number_laws
open Layout_laws
open Sum_laws
open Rank_laws
open Winner_laws

(* {1 One map} *)

let[@def] rec percents_fit (l : Bigint.t list) : bool = match l with [] -> true | p :: later -> Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z && percents_fit later
let rec (percents_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (l : {l : Bigint.t list | percents_fit l}) (rest : field list) :
    {u : unit | percents_say b k l (percentiles b (map_of b q k) l rest) === Some rest} =
  let m = map_of b q k in let a = percentiles b m l rest in percents_fit_def l; percentiles_def b m l rest; percents_say_def b k l a; match l with [] -> () | p :: later -> percent_told b q k p; percents_told b q k later rest
let (eleven_fit @ total) (u : unit) : {u : unit | percents_fit [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ] && eleven () === [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]} =
  let f = percents_fit_def in eleven_def (); f [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ];
  f [ 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 60Z; 70Z; 80Z; 90Z; 95Z ]; f [ 70Z; 80Z; 90Z; 95Z ]; f [ 80Z; 90Z; 95Z ]; f [ 90Z; 95Z ]; f [ 95Z ]; f []
let (codes_here @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q && coded_figure (column q k).figure}) : {u : unit | codes_only b q k} =
  begins_told b q k; let c = column q k in column_told q k; narrow_def c; let m = map_of b q k in map_of_def b q k; Class_code.coded_def m; codes_only_def b q k
let[@def] percent_of (p : int) : Bigint.t = Bigint.of_int (Int.Refined.div p 1_000_000)
let (whole_percent @ total) (b : bytes) (q : {q : question | accepted b q}) (p : {p : int | match q with Figures (_, r) -> r = p | _ -> false}) :
    {u : unit | 0 <= p && p <= 100_000_000 && percent_of p = Bigint.div (whole b 2) 1_000_000Z} =
  accepted_told b q; accepted_headed b q; percent_right_def q; choices_told b q; headed_def b q; head_def q; maps_def q; percent_of_def p; number_is b 2

let (five_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (p : {p : int | (column q k).figure === Five p && match q with Figures (_, r) -> r = p | _ -> false}) (rest : field list) :
    {u : unit | map_says b k (figures b (Five p) (map_of b q k) rest) === Some rest} =
  let m = map_of b q k in let a = figures b (Five p) m rest in figures_def b (Five p) m rest; map_says_def b k a; accepted_headed b q; shape_told b q;
  tally_told b q k; is_number_def (Number (known b m)) (of_map b k Tally); share_told b q k; mean_told b q k; smallest_told b q k 1Z; whole_percent b q p; percent_of_def p; percent_told b q k (percent_of p)
let (fourteen_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q && (column q k).figure === Fourteen}) (rest : field list) :
    {u : unit | map_says b k (figures b Fourteen (map_of b q k) rest) === Some rest} =
  let m = map_of b q k in let a = figures b Fourteen m rest in figures_def b Fourteen m rest; map_says_def b k a; accepted_headed b q; shape_told b q; limits_told b q k; limits_agree_def b q k;
  tally_told b q k; is_number_def (Number (known b m)) (of_map b k Tally); share_told b q k; mean_told b q k; eleven_fit (); percents_told b q k (eleven ()) rest
let (map_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (rest : field list) :
    {u : unit | map_says b k (figures b (column q k).figure (map_of b q k) rest) === Some rest} =
  let m = map_of b q k in let f = (column q k).figure in accepted_headed b q; shape_told b q; limits_told b q k; limits_agree_def b q k;
  match f with
  | Five p -> column_def q k; (match q with Figures (z, r) -> any_value_def (Five r) z; five_told b q k p rest | _ -> ())
  | Fourteen -> fourteen_told b q k rest
  | _ ->
    let a = figures b f m rest in figures_def b f m rest; map_says_def b k a; coded_figure_def f;
    (match f with
     | Mean -> mean_told b q k
     | Mean_and_share -> mean_told b q k; share_told b q k
     | Distance -> smallest_told b q k 1_000Z
     | Way -> codes_here b q k; way_told b q k
     | _ -> codes_here b q k; class_told b q k f)
let rec (maps_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k <= maps q}) : {u : unit | maps_say b k (all_figures b q k)} =
  let a = all_figures b q k in all_figures_def b q k; maps_say_def b k a; accepted_headed b q; shape_told b q; if k < maps q then begin map_told b q k (all_figures b q (k + 1)); maps_told b q (k + 1) end else ()
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
