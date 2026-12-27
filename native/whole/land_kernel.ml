(* From the pixels of a watershed to its runoff and water balance. *)
open Stages
open Join_spec
open Join_kernel
open Land_spec
open Land_tree
open Land_laws

let rec (check_areas @ total) (l : terrain) (areas : int list) (i : int) (j : {j : int | 0 <= j}) :
    {b : bool | b = has_areas l areas i j} =
  ghost_ (has_areas_def l areas i j);
  if j = 0 then true
  else begin
    let a = area_in areas (j - 1) in
    get l.area (l.years * i + (j - 1)) = a && 0 <= a && a <= 2_000_000_000_000 && check_areas l areas i (j - 1)
  end
[@@decreases let j : int = j in j]

let rec (check_parts @ total) (l : {l : terrain | 0 <= l.years}) (qs : part list) (n : int) : {b : bool | b = holds l qs n} =
  ghost_ (holds_def l qs n);
  match qs with
  | [] -> n = 0
  | q :: rest ->
    0 < n && n <= 1_000_000 && get l.kind (n - 1) = q.land_.kind && get l.soil (n - 1) = q.land_.soil
    && get l.gradient (n - 1) = q.land_.gradient && check_areas l q.areas (n - 1) l.years
    && check_parts l rest (n - 1)

let rec (check_codes @ total) (x : pixels) (j : {j : int | 0 <= j && j <= Iarray.length x.maps}) :
    {b : bool | not b || no_zero x j} =
  ghost_ (no_zero_def x j);
  if j = Iarray.length x.maps then true
  else begin
    let z : Zone.rows = Iarray.Refined.get x.maps j in
    if Iarray.length x.ground <> Iarray.length z then false
    else begin
      let #{ Zone_kernel.a = unused; b = _; c = _ } = Zone_kernel.totals z x.ground 0 0 0 in
      ghost_ (Pixel_spec.land_of_def x.maps x.ground j 0);
      unused = 0 && check_codes x (j + 1)
    end
  end
[@@decreases let j : int = j in Iarray.length x.maps - j]

(* The parts as the arrays of [Join_spec.terrain], in the order of the tree from the end.
   Library code fills them, and [check_parts] compares every number. *)
let terrain (x : pixels) (qs : part list) (years : int) : terrain =
  let all = Array.of_list (List.rev_map (fun (q : part) -> q.land_, Array.of_list q.areas) qs) in
  let n = Array.length all in
  let ints n f = (Iarray.init : int -> local_ (int -> int) -> int iarray) n f in
  { kind = ints n (fun i -> (fst all.(i)).kind); soil = ints n (fun i -> (fst all.(i)).soil);
    gradient = ints n (fun i -> (fst all.(i)).gradient);
    area = ints (n * years) (fun k ->
      let areas = snd all.(k / years) in let j = k mod years in if j < Array.length areas then areas.(j) else 0);
    years; water_runs_off = x.water_runs_off }

type answer = { accepted : bool; land_ : terrain; balance : Water_join.balance }

(* [rain] has a value for each day from 26 June 2017, and [et] for each fortnight from
   1 July 2017. *)
let water (x : pixels) (rain : int iarray) (et : int iarray) :
    {a : answer | a.accepted = false
      || (made_from a.land_ x && keeps_land a.land_ x 0 && good_water a.land_ rain et && a.balance.accepted
          && Iarray.length a.balance.rain = 14 * Iarray.length et && Iarray.length a.balance.runoff = 14 * Iarray.length et
          && holds_rain a.balance.rain rain 0 (14 * Iarray.length et)
          && holds_days a.balance.runoff x rain 0 (14 * Iarray.length et)
          && are_gaps a.balance.no_data x 0
          && a.balance.periods === fortnights a.balance.rain a.balance.runoff et (Iarray.length et))} =
  let years = Iarray.length x.maps in
  let qs = parts x in
  let l = terrain x qs years in
  let f = Iarray.length et in
  let no = { accepted = false; land_ = l; balance = Water_join.refused } in
  if years < 1 || years > 80 || f > 2_800 || l.years <> years || l.water_runs_off <> x.water_runs_off then no
  else if 14 * f + 5 > first_of (years - 1) 3 || not (check_codes x 0) || not (check_parts l qs (Iarray.length l.kind)) then no
  else begin
    let b = Water_join.water l rain et in
    if not b.accepted then no
    else begin
      ghost_ (made_from_def l x; Join_laws.order (years - 1); land_kept l x 0;
              same_days b.runoff l x rain 0 (14 * f); same_gaps b.no_data l x 0);
      { accepted = true; land_ = l; balance = b }
    end
  end
