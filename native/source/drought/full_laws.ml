(* First laws, which the program needs: the seasons with their weeks are still one a year, and what the stages are asked is the
   same whichever way it is put together. *)
open Full_spec

(* {1 Seasons} *)

let rec (one_year @ total) (l : W.season iarray) (n : {n : int | 0 <= n && W.one_a_year l 2017 n}) (j : {j : int | 0 <= j
    && j < n}) :
    {u : unit | (W.season_at l j).year = 2017 + j} =
  W.one_a_year_def l 2017 n; if j = n - 1 then () else one_year l (n - 1) j
[@@decreases let n : int = n in n]

(* The seasons that have the weeks of [o] are those of the same years, and each of these weeks is one of the monsoon. *)
let rec (with_weeks @ total) (old : W.season iarray) (o : {o : O.input | O.good o && o.first_season = 2017}) (l : W.season iarray)
    (m : {m : int | 0 <= m && W.one_a_year old 2017 m && o.last = 2016 + m}) (n : {n : int | 0 <= n && n <= m
        && H.all_dated old o l n}) :
    {u : unit | W.one_a_year l 2017 n && W.good_seasons l n && weeks_in o l n} =
  H.all_dated_def old o l n; W.one_a_year_def l 2017 n; W.good_seasons_def l n; weeks_in_def o l n;
  if n = 0 then () else begin
    let j = n - 1 in
    with_weeks old o l m j; one_year old m j; H.dated_def old o j (W.season_at l j); W.good_season_def (W.season_at l j);
    O.good_def o; O.satisfies_def o Years; O.year_count_def o; Onset_laws.season_means o (36 + j)
  end
[@@decreases let n : int = n in n]

(* {1 The parts put together} *)

(* The question for the onset is the same with the weeks as before. *)
let (same_question @ total) (g : region) (p : place) (flags : int iarray) (a : W.season iarray) (b : W.season iarray)
    (cells : int iarray)
    (n : {n : int | 1 <= n && Iarray.length a = n && Iarray.length b = n && W.one_a_year a 2017 n && W.one_a_year b 2017 n}) :
    {u : unit | (let o : O.input = H.question (sky_of g p flags a) cells g.days in
      o === H.question (sky_of g p flags b) cells g.days && o.first_season = 2017 && o.last = 2016 + n)
      && W.first (sky_of g p flags a) = 2017} =
  let v = sky_of g p flags a in let w = sky_of g p flags b in
  sky_of_def g p flags a; sky_of_def g p flags b; H.question_def v cells g.days; H.question_def w cells g.days;
  W.last_def v; W.last_def w; W.first_def v; W.first_def w; W.count_def a; W.count_def b; one_year a n 0; one_year b n 0

(* [Joined] asks the images with this outline and this unit, which they have already. *)
let (same_sky @ total) (g : region) (p : place) (flags : int iarray) (l : W.season iarray) :
    {u : unit | Joined.sky_of (joined_of g p flags l) === sky_of g p flags l} =
  joined_of_def g p flags l; files_of_def g p; sky_of_def g p flags l; Joined.sky_of_def (joined_of g p flags l)

let rec (same_itself @ total) (a : string) (n : int) : {u : unit | S.same_bytes a a n} =
  S.same_bytes_def a a n; if 0 < n then same_itself a (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The images take the name of the watershed, so [Joined] finds another one only when there is no name. That is wrong with the
   files too. The years are those of the maps, so they cannot be other ones. *)
let (no_name @ total) (g : region) (p : {p : place | not (S.same_name p.name p.name)}) : {u
    : unit | S.refusal_right (files_of g p) (Not Names)} =
  same_itself p.name (Areas.Outline_map.size p.name); S.same_name_def p.name p.name; S.same_name_def p.name p.climate;
  files_of_def g p; S.refusal_right_def (files_of g p) (Not Names); S.holds_def Names (files_of g p)

let (years_agree @ total) (g : region) (p : place) (flags : int iarray)
    (l : {l : W.season iarray | are_seasons g l && 1 <= Iarray.length l}) :
    {u : unit | Joined.same_years (joined_of g p flags l)} =
  let j = joined_of g p flags l in
  joined_of_def g p flags l; files_of_def g p; sky_of_def g p flags l; Joined.same_years_def j; are_seasons_def g l;
  W.first_def j.sky; W.count_def l; one_year l (Iarray.length l) 0

(* What is wrong with the files is wrong whatever the weather is. *)
let (weather_apart @ total) (g : region) (p : place) (flags : int iarray) (l : W.season iarray) (x : Season_spec.weather) (f
    : S.refusal) :
    {u : unit | S.refusal_right (Joined.files_of (joined_of g p flags l) x) f = S.refusal_right (files_of g p) f} =
  let j = joined_of g p flags l in let a = Joined.files_of j x in let b = files_of g p in
  joined_of_def g p flags l; files_of_def g p; Joined.files_of_def j x;
  S.refusal_right_def a f; S.refusal_right_def b f; S.scene_of_def a; S.scene_of_def b;
  match f with Not c -> S.holds_def c a; S.holds_def c b | No_window _ | No_area _ -> ()

(* {1 The pixels of the watershed} *)

(* A rain cell is listed for each pixel, and so there are as many of both. *)
let rec (row_pairs @ total) (s : Cells_spec.site) (region : Cells_spec.Outline_spec.region) (r : int) (c : {c : int | 0 <= c})
    (a : int list) (b : {b : int list | W.length a = W.length b}) :
    {u : unit | W.length (Cells_spec.row s region Every r c a) = W.length (spots_row s region r c b)} =
  let e = Cells_spec.row s region Every r (c + 1) a in let f = spots_row s region r (c + 1) b in
  Cells_spec.row_def s region Every r c a; spots_row_def s region r c b; Cells_spec.put_def s region Every r c e;
  if c < s.images.across then begin
    row_pairs s region r (c + 1) a b;
    W.length_def (Cells_spec.cell_under s (s.images.row + r) (s.images.col + c) :: e);
        W.length_def (Cells_spec.place s.images r c :: f)
  end else ()
[@@decreases let c : int = c in if c < s.images.across then s.images.across - c else 0]

let rec (rows_pair @ total) (s : Cells_spec.site) (region : Cells_spec.Outline_spec.region) (r : {r : int | 0 <= r}) :
    {u : unit | W.length (Cells_spec.rows s region Every r) = W.length (spots_from s region r)} =
  Cells_spec.rows_def s region Every r; spots_from_def s region r;
  if r < s.images.down then begin rows_pair s region (r + 1);
    row_pairs s region r 0 (Cells_spec.rows s region Every (r + 1)) (spots_from s region (r + 1)) end else ()
[@@decreases let r : int = r in if r < s.images.down then s.images.down - r else 0]

let (as_many @ total) (s : Cells_spec.site) : {u : unit | W.length (Cells_spec.listed s Every) = W.length (spots s)} =
  Cells_spec.listed_def s Every; spots_def s; rows_pair s (Cells_spec.flat_region s.degree s.region) 0
