(* From the outline of a watershed and daily rain to its onset weeks, and on to the weather of its seasons.

   The outline gives the pixels and the rain cell under each. The onset is worked out for these cells, and its week goes into
   [Weather_spec.season.onset] of the same year. The weeks that the caller has put there are only checked to be from -1 to 53. *)
open Values
open Indices_spec
module W = Weather_spec
module O = Onset_spec

(* The rain of the days for the onset, as in [Onset_spec.input], from 1981 to the last season. *)
type days = { rain : images; stations : images }

(* The question for the onset. Place, years and pixels are those of the weather. *)
let[@def] question (w : W.input) (cells : int iarray) (d : days) : O.input =
  { row = w.site.rain.row; col = w.site.rain.col; down = w.site.rain.down; across = w.site.rain.across; rain = d.rain;
    stations = d.stations; last = W.last w; first_season = W.first w; cells }

(* {1 Both records have the same rain}

   They are compared on the 112 days of the weeks 19 to 34, which end on 26 August. The last five days for the onset are in week
   35, which is not over by 31 August. A record for the weather can have the total of that week on its first day. *)

(* The image of the weather for day [d] of year [y] from 1981. That record has 366 images a year, from 1 January. *)
let[@def] image_of (w : W.input) (y : int) (d : int) = 366 * (1981 + y - w.first_rain) + O.day_of_year (1981 + y) d - 1

(* The first [n] cells of a day, the first [d] days of a year, and the first [y] years from 1981, without those that the record
   of the weather does not have. *)
let[@def] rec same_cells (w : W.input) (o : O.input) (y : int) (d : int) (n : int) =
  if 0 < n then
    read w.rain (image_of w y d) (n - 1)
      = O.cell_rain o (O.image y d) (o.row + O.row_in o.across (n - 1)) (o.col + O.col_in o.across (n - 1))
    && same_cells w o y d (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec same_days (w : W.input) (o : O.input) (y : int) (d : int) =
  if 0 < d then same_cells w o y (d - 1) (Cells_spec.size w.site.rain) && same_days w o y (d - 1) else true
[@@decreases let d : int = d in if 0 < d then d else 0]
let[@def] rec same_rain (w : W.input) (o : O.input) (y : int) =
  if 0 < y then (1981 + (y - 1) < w.first_rain || same_days w o (y - 1) 112) && same_rain w o (y - 1) else true
[@@decreases let y : int = y in if 0 < y then y else 0]

(* {1 The seasons with their onset} *)

let[@def] rec same_numbers (a : int iarray) (b : int iarray) (n : int) =
  if 0 < n then item a (n - 1) = item b (n - 1) && same_numbers a b (n - 1) else Iarray.length a = Iarray.length b
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [s] is season [j] of the weather, with the week that the watershed has in this year. *)
let[@def] dated (old : W.season iarray) (o : O.input) (j : int) (s : W.season) =
  let t : W.season = W.season_at old j in
  s.year = t.year && same_numbers s.low t.low (Iarray.length s.low) && same_numbers s.high t.high (Iarray.length s.high)
  && s.onset = (O.season o (s.year - 1981)).week
let[@def] rec all_dated (old : W.season iarray) (o : O.input) (l : W.season iarray) (n : int) =
  if 0 < n then dated old o (n - 1) (W.season_at l (n - 1)) && all_dated old o l (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

type answer =
  | No_weather of W.condition   (* what is wrong with the place, the images or the rain of the weather *)
  | No_onset of O.condition     (* what is wrong with the rain for the onset *)
  | Other_rain                  (* the two records of rain differ in a cell on a day from 7 May to 26 August *)
  (* the rain cells, the onsets with their marks, the seasons with the weeks of these, and the weather *)
  | Weather of int iarray * O.season iarray * W.season iarray * W.answer

let[@def] with_seasons (w : W.input) (l : W.season iarray) : W.input = { w with seasons = l }

(* [cells] are the rain cells that the outline gives. *)
let[@def] is_answer (w : W.input) (d : days) (cells : int iarray) (a : answer) =
  match a with
  | No_weather c -> not (W.satisfies w c)
  | No_onset c -> Cells_spec.holds cells (Cells_spec.listed w.site Every) 0 && not (O.satisfies (question w cells d) c)
  | Other_rain -> Cells_spec.holds cells (Cells_spec.listed w.site Every) 0
    && not (same_rain w (question w cells d) (O.year_count (question w cells d)))
  | Weather (used, found, l, x) ->
    Cells_spec.holds used (Cells_spec.listed w.site Every) 0 && O.right (question w used d) (Onsets found)
    && same_rain w (question w used d) (O.year_count (question w used d))
    && Iarray.length l = Iarray.length w.seasons && all_dated w.seasons (question w used d) l (Iarray.length l)
    && W.right (with_seasons w l) x

type result = { cells : int iarray; answer : answer }

(* {1 Laws} *)

let rec (year_is @ total) (l : W.season iarray) (year : int) (n : {n : int | 0 <= n && W.one_a_year l year n}) (j : {j : int | 0
    <= j && j < n}) :
    {u : unit | (W.season_at l j).year = year + j} =
  W.one_a_year_def l year n; if j = n - 1 then () else year_is l year (n - 1) j
[@@decreases let n : int = n in n]

let rec (onset_is @ total) (o : O.input) (l : O.season iarray) (n : {n : int | 0 <= n && O.seasons o l n}) (j : {j : int | 0 <=
    j && j < n}) :
    {u : unit | O.same (O.season_at l j) (O.season o (o.first_season - 1981 + j))} =
  O.seasons_def o l n; if j = n - 1 then () else onset_is o l (n - 1) j
[@@decreases let n : int = n in n]

let rec (dated_at @ total) (old : W.season iarray) (o : O.input) (l : W.season iarray) (n : {n : int | 0 <= n && all_dated old o
    l n})
    (j : {j : int | 0 <= j && j < n}) : {u : unit | dated old o j (W.season_at l j)} =
  all_dated_def old o l n; if j = n - 1 then () else dated_at old o l (n - 1) j
[@@decreases let n : int = n in n]
(* The number that the drought classes read as the week of onset of season [j] is the week of [Onset_spec] for its year. *)
let (set_in @ total) (w : W.input) (o : O.input) (l : {l : W.season iarray | all_dated w.seasons o l (Iarray.length l)}) (lists
    : W.lists)
    (j : {j : int | 0 <= j && j < Iarray.length l}) (q : {q : int | W.number (with_seasons w l) lists Set_in j 0 q}) :
    {u : unit | q = (O.season o ((W.season_at w.seasons j).year - 1981)).week} =
  with_seasons_def w l; W.number_def (with_seasons w l) lists Set_in j 0 q; dated_at w.seasons o l (Iarray.length l) j;
  dated_def w.seasons o j (W.season_at l j)

(* {1 Code} *)

(* Whether the first [n] seasons of [l] are those of the weather with the weeks found. *)
let rec (check @ total) (w : {w : W.input | W.one_a_year w.seasons (W.first w) (Iarray.length w.seasons)})
    (o : {o : O.input | o.first_season = W.first w}) (found : {f : O.season iarray | O.seasons o f (Iarray.length f)}) (l :
    W.season iarray)
    (n : {n : int | 0 <= n && n <= Iarray.length w.seasons && n <= Iarray.length found}) : {b : bool | not b || all_dated
    w.seasons o l n} =
  ghost_ (all_dated_def w.seasons o l n);
  if n = 0 then true else begin
    let j : {j : int | j = n - 1 && 0 <= j && j < Iarray.length found} = n - 1 in
    let s = W.season_at l j in let t = W.season_at w.seasons j in let week = (O.season_at found j).week in
    ghost_ (year_is w.seasons (W.first w) (Iarray.length w.seasons) j; onset_is o found (Iarray.length found) j;
      O.same_def (O.season_at found j) (O.season o (o.first_season - 1981 + j)); dated_def w.seasons o j s);
    s.year = t.year && same_numbers s.low t.low (Iarray.length s.low) && same_numbers s.high t.high (Iarray.length s.high)
    && s.onset = week && check w o found l (n - 1)
  end
[@@decreases let n : int = n in n]

(* Library code fills the array, and then it is compared. *)
let dates (w : {w : W.input | W.one_a_year w.seasons (W.first w) (Iarray.length w.seasons)})
    (o : {o : O.input | o.first_season = W.first w}) (found : {f : O.season iarray | O.seasons o f (Iarray.length f) &&
    Iarray.length f = Iarray.length w.seasons}) :
    {l : W.season iarray | Iarray.length l = Iarray.length w.seasons && all_dated w.seasons o l (Iarray.length l)} =
  let n = Iarray.length w.seasons in
  let l = (Iarray.init : int -> local_ (int -> W.season) -> W.season iarray) n
    (fun j -> { (W.season_at w.seasons j) with onset = (O.season_at found j).week }) in
  if Iarray.length l = n && check w o found l n then l else failwith "an array was not filled with the seasons"

let run (w : W.input) (d : days) : {r : result | is_answer w d r.cells r.answer} =
  let say (cells : int iarray) (answer : {a : answer | is_answer w d cells a}) : {r : result | is_answer w d r.cells r.answer} =
      { cells; answer } in
  let refused (c : {c : W.condition | not (W.satisfies w c)}) : {r : result | is_answer w d r.cells r.answer} =
    let a = No_weather c in ghost_ (is_answer_def w d [: :] a); say [: :] a in
  match Weather_kernel.fault w with
  | Some c -> refused c
  | None ->
    ghost_ (Weather_kernel.sound_def w; W.satisfies_def w Years; W.satisfies_def w Place; W.satisfies_def w Reach;
    W.satisfies_def w Pixels;
      W.satisfies_def w Cells; W.count_def w.seasons);
    let s : Cells_kernel.good_site = w.site in
    let region = Cells_spec.flat_region s.degree s.region in
    let every : {l : int list | l === Cells_spec.listed s Every} =
      ghost_ (Cells_spec.listed_def s Every); Cells_kernel.rows_of s region (Cells_kernel.window_of s) Every 0 in
    if not (Bigint.( <= ) 1Z (W.length every) && Bigint.( <= ) (W.length every) 100_000Z) then refused Pixels
    else if not (W.none_missing every) then refused Cells
    else begin
      let cells = Cells_kernel.array_of every in
      let o : {o : O.input | o === question w cells d} = question w cells d in
      if not (same_rain w o (O.year_count o)) then begin let a = Other_rain in ghost_ (is_answer_def w d cells a); say cells a end
      else match Onset_kernel.onset o with
        | Refused c -> let a = No_onset c in ghost_ (O.right_def o (Refused c); is_answer_def w d cells a); say cells a
        | Onsets found ->
          ghost_ (O.right_def o (Onsets found); question_def w cells d; W.last_def w; W.first_def w);
          let l = dates w o found in
          let x = Weather_kernel.run (with_seasons w l) in
          let a = Weather (cells, found, l, x) in ghost_ (is_answer_def w d cells a); say cells a
    end
