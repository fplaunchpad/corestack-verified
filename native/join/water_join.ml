(* The water balance of a watershed from its land, its daily rain and its
   evapotranspiration. [Join_spec.good_water] says which input it takes. *)
open Join_spec
open Join_laws
open Join_kernel

type balance = {
  accepted : bool;
  rain : int iarray;
  runoff : int iarray;
  periods : Balance_spec.period list;
  no_data : int list;  (* the land of each year that is left out of the runoff *)
}

let refused = { accepted = false; rain = Iarray.of_list []; runoff = Iarray.of_list []; periods = []; no_data = [] }

let rec (check_rain @ total) (r : int iarray) (rain : int iarray) (k : day) (m : day) :
    {b : bool | b = holds_rain r rain k m} =
  ghost_ (holds_rain_def r rain k m);
  if k < m then get r k = Kernel.rain_of rain (k + 5) && check_rain r rain (k + 1) m
  else true
[@@decreases let k : int = k in let m : int = m in if k < m then m - k else 0]

(* The array holds the numbers of the list. *)
let rec (check_runoff @ total) (q : int iarray) (l : terrain) (n : size) (rain : int iarray)
    (k : {k : int | 0 <= k && k <= 39_995}) (m : {m : int | 0 <= m && m <= 39_995})
    (days : {q : int list | q === runoffs l n rain (k + 5) (m + 5)}) :
    {b : bool | not b || holds_runoff q l n rain k m} =
  ghost_ (holds_runoff_def q l n rain k m; runoffs_def l n rain (k + 5) (m + 5));
  if k < m then
    match days with
    | [] -> false
    | v :: rest -> get q k = v && check_runoff q l n rain (k + 1) m rest
  else true
[@@decreases let k : int = k in let m : int = m in if k < m then m - k else 0]

let rec (all_known @ total) (l : terrain) (i : {i : int | 0 <= i}) : {b : bool | b = known_land l i} =
  ghost_ (known_land_def l i);
  if i < Iarray.length l.kind then
    0 <= get l.kind i && get l.kind i <= 13 && 0 <= group_of (get l.soil i)
    && 0 <= slope_of (get l.gradient i) && all_known l (i + 1)
  else true
[@@decreases let i : int = i in if i < Iarray.length l.kind then Iarray.length l.kind - i else 0]

let rec (left_out_of @ total) (l : terrain) (j : {j : int | 0 <= j && j < l.years && l.years <= 80})
    (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {a : int | a = -1 || (a = left_out l j n && 0 <= a && a <= n * 2_000_000_000_000)} =
  ghost_ (left_out_def l j n);
  if n = 0 then 0
  else begin
    let before = left_out_of l j (n - 1) in
    let a = if get l.kind (n - 1) = 0 then get l.area (l.years * (n - 1) + j) else 0 in
    if before < 0 || a < 0 || a > 2_000_000_000_000 then -1 else before + a
  end
[@@decreases let n : int = n in n]

type left = { fine : bool; areas : int list }

let rec (all_left_out @ total) (l : {l : terrain | l.years <= 80 && Iarray.length l.kind <= 1_000_000})
    (j : {j : int | 0 <= j && j <= l.years}) :
    {a : left | a.fine = false || are_left_out a.areas l j} =
  if j = l.years then begin
    let areas : int list = [] in
    ghost_ (are_left_out_def areas l j); { fine = true; areas }
  end else begin
    let a = left_out_of l j (Iarray.length l.kind) in
    let rest = all_left_out l (j + 1) in
    let areas : int list = a :: rest.areas in
    ghost_ (are_left_out_def areas l j);
    { fine = a >= 0 && rest.fine; areas }
  end
[@@decreases let j : int = j in let y : int = l.years in if j < y then y - j else 0]

(* [rain] has a value for each day from 26 June 2017, and [et] for each fortnight from
   1 July 2017. The balance ends with the last fortnight. *)
let water (l : terrain) (rain : int iarray) (et : int iarray) :
    {b : balance | b.accepted = false
      || (good_water l rain et && Iarray.length b.rain = 14 * Iarray.length et && Iarray.length b.runoff = 14 * Iarray.length et
          && holds_rain b.rain rain 0 (14 * Iarray.length et)
          && holds_runoff b.runoff l (Iarray.length l.kind) rain 0 (14 * Iarray.length et)
          && are_left_out b.no_data l 0
          && b.periods === fortnights b.rain b.runoff et (Iarray.length et))} =
  let n = Iarray.length l.kind in
  let f = Iarray.length et in
  if n > 1_000_000 || f > 2_800 || Iarray.length rain > 40_000 || l.years < 1 || l.years > 80
     || Iarray.length l.soil <> n || Iarray.length l.gradient <> n || Iarray.length l.area <> n * l.years
  then refused
  else begin
    let m = 14 * f in
    let e = m + 5 in
    let j = l.years - 1 in
    let last = first_of j 3 in
    ghost_ (order j; july_def 0; july_grows 0 j);
    if e > Iarray.length rain || e > last || not (all_within rain (-1) 2_000_000 0)
       || not (all_within et (-1) 1_000_000_000 0) || not (all_within l.area 0 2_000_000_000_000 0) || not (all_known l 0)
    then refused
    else begin
      ghost_ (runoffs_def l n rain e e; good_water_def l rain et);
      let a = years l n rain e j { ok = true; days = [] } in
      if not a.ok then refused
      else begin
        let r = (Iarray.init : int -> local_ (int -> int) -> int iarray) m
            (fun k -> if 0 <= k && k < 40_000 then Kernel.rain_of rain (k + 5) else -1) in
        let q = Iarray.of_list a.days in
        let no_data = all_left_out l 0 in
        if no_data.fine && Iarray.length r = m && Iarray.length q = m && check_rain r rain 0 m
           && check_runoff q l n rain 0 m a.days
        then begin
          ghost_ (fortnights_def r q et f);
          { accepted = true; rain = r; runoff = q; periods = Balance_kernel.run r q et m 14 0 0 true 0;
            no_data = no_data.areas }
        end
        else refused
      end
    end
  end
