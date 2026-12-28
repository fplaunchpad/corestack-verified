(* What is refused of a file for the older onset a second time. A fault names one thing that is wrong. An accepted file has none, a refused one has one of
   the kind that is said, and none of a kind that comes before it. *)
open Numbers
open Common_spec
open Older_spec
open Common_told

(* Where the lists of the years stand: [l] has the place of the length of each one, and then the place behind the last. *)
let[@def] rec chain (b : bytes) (l : int list) (n : int) =
  match l with
  | [] -> false
  | i :: later -> (match later with
      | [] -> n = 0 && i = count b
      | next :: _ -> 0 < n && 0 <= i && i < count b && 0 <= num b i && num b i < count b && next = i + num b i + 1 && next <= count b && chain b later (n - 1))
let[@def] starts_at (l : int list) (i : int) = match l with [] -> false | x :: _ -> x = i

type fault =
  | Rest                      (* fewer than 8 numbers, or bytes behind the last one *)
  | Setting of int            (* number 2, 3, 4 or 5 is not 0 or 1 *)
  | Size                      (* the lists do not end with the file *)
  | Seasons                   (* number 6 is not from 1 to 120, or it is 1 and that one year does not count *)
  | Percent                   (* number 1 is not from 0 to 100 *)
  | Lists                     (* number 7 is not number 6 *)
  | Length of int             (* the list of this year has not as many numbers as the year has days *)
  | Rain of int * int         (* the rain of this year on this day is below 0 or above 10^12 *)

(* Every fourth year from 1984 on has 366 days, but 2100 has not. *)
let[@def] year_length (y : int) = if Int.Refined.rem y 4 = 3 && y <> 119 then 366 else 365
let[@def] wrong (b : bytes) (f : fault) =
  match f with
  | Rest -> count b < 8 || Iarray.length b <> 8 * count b
  | Setting k -> 2 <= k && k <= 5 && num b k <> 0 && num b k <> 1
  | Size -> behind b 8 (num b 7) <> count b
  | Seasons -> num b 6 < 1 || 120 < num b 6 || (num b 6 = 1 && num b 5 = 0)
  | Percent -> num b 1 < 0 || 100 < num b 1
  | Lists -> num b 7 <> num b 6
  | Length y -> 0 <= y && y < num b 6 && y < 120 && num b (Older_told.Says.home y) <> year_length y
  | Rain (y, d) -> 0 <= y && y < num b 6 && y < 120 && 1 <= d && d <= num b (Older_told.Says.home y) && d <= 366 && (Older_told.Says.rain b y d < 0 || 1_000_000_000_000 < Older_told.Says.rain b y d)
let[@def] reason (f : fault) = match f with Rest -> 0 | Setting _ -> 0 | Size -> 0 | Seasons -> 1 | Percent -> 2 | Lists -> 3 | Length _ -> 3 | Rain (_, _) -> 4

(* [Size] in other words: the lists end with the file when there is a chain of their places, one for each list. *)
let rec (chain_is @ total) (b : bytes) (i : {i : int | 0 <= i}) (n : {n : int | behind b i n = count b}) : {l : int list | chain b l n && starts_at l i} =
  behind_def b i n; count_def b;
  if 0 < n then begin let l = i :: chain_is b (i + 1 + num b i) (n - 1) in starts_at_def l i; (match l with _ :: later -> starts_at_def later (i + 1 + num b i) | [] -> ()); chain_def b l n; behind_def b (i + 1 + num b i) (n - 1); l end
  else begin let l = [i] in chain_def b l n; starts_at_def l i; l end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (chain_back @ total) (b : bytes) (l : int list) (i : {i : int | starts_at l i}) (n : {n : int | chain b l n}) : {u : unit | behind b i n = count b} =
  chain_def b l n; starts_at_def l i; behind_def b i n; count_def b;
  match l with [] -> () | _ :: later -> match later with [] -> () | next :: _ -> starts_at_def later next; chain_back b later next (n - 1)

let (days_is @ total) (y : {y : int | 0 <= y && y < 120}) : {u : unit | days_in (1_981 + y) = year_length y} = days_in_def (1_981 + y); leap_def (1_981 + y); year_length_def y

let rec (length_at @ total) (b : bytes) (y : {y : int | 0 <= y}) (n : {n : int | n <= 120 && lengths_right b (Older_told.Says.home y) y n}) (z : {z : int | y <= z && z < n}) : {u : unit | num b (Older_told.Says.home z) = days_in (1_981 + z)} =
  lengths_right_def b (Older_told.Says.home y) y n; if y = z then () else begin Older_told.next_home y; length_at b (y + 1) n z end
[@@decreases let y : int = y in let z : int = z in z - y]
let rec (length_out @ total) (b : bytes) (y : {y : int | 0 <= y}) (n : {n : int | n <= 120 && not (lengths_right b (Older_told.Says.home y) y n)}) : {z : int | y <= z && z < n && num b (Older_told.Says.home z) <> days_in (1_981 + z)} =
  lengths_right_def b (Older_told.Says.home y) y n; if y < n && num b (Older_told.Says.home y) = days_in (1_981 + y) then (if y < 119 then begin Older_told.next_home y; length_out b (y + 1) n end else begin lengths_right_def b (Older_told.Says.home y + 1 + days_in (1_981 + y)) (y + 1) n; y end) else y
[@@decreases let y : int = y in let n : int = n in if y < n then n - y else 0]
type day = { year_ : int; day_ : int }
let rec (rain_out @ total) (b : bytes) (y : {y : int | 0 <= y}) (n : {n : int | n <= 120 && not (values_right b (Older_told.Says.home y) y n)}) :
    {z : day | y <= z.year_ && z.year_ < n && 1 <= z.day_ && z.day_ <= days_in (1_981 + z.year_) && not (0 <= Older_told.Says.rain b z.year_ z.day_ && Older_told.Says.rain b z.year_ z.day_ <= 1_000_000_000_000)} =
  let i = Older_told.Says.home y in values_right_def b i y n; Older_told.Says.home_def y; days_in_def (1_981 + y); let m = days_in (1_981 + y) in
  if y < n && all_in b 0 1_000_000_000_000 (i + 1) (i + 1 + m) then (if y < 119 then begin Older_told.next_home y; rain_out b (y + 1) n end else begin values_right_def b (i + 1 + m) (y + 1) n; { year_ = y; day_ = 1 } end)
  else begin let k = outside b 0 1_000_000_000_000 (i + 1) (i + 1 + m) in Older_told.Says.rain_def b y (k - i); { year_ = y; day_ = k - i } end
[@@decreases let y : int = y in let n : int = n in if y < n then n - y else 0]
let rec (rain_at @ total) (b : bytes) (y : {y : int | 0 <= y}) (n : {n : int | n <= 120 && values_right b (Older_told.Says.home y) y n}) (z : {z : int | y <= z && z < n}) (d : {d : int | 1 <= d && d <= days_in (1_981 + z)}) :
    {u : unit | 0 <= Older_told.Says.rain b z d && Older_told.Says.rain b z d <= 1_000_000_000_000} =
  let i = Older_told.Says.home y in values_right_def b i y n; Older_told.Says.home_def y; days_in_def (1_981 + y); Older_told.Says.rain_def b z d;
  if y = z then Common.in_range b 0 1_000_000_000_000 (i + 1) (i + 1 + days_in (1_981 + y)) (i + d) else begin Older_told.next_home y; rain_at b (y + 1) n z d end
[@@decreases let y : int = y in let z : int = z in z - y]

(* No fault of an accepted file, and none before the reason [why] of a refused one. *)
let (none_before @ total) (b : bytes) (f : fault) : {u : unit | match refused b (job_of b) with None -> not (wrong b f) | Some why -> not (wrong b f) || why <= reason f} =
  let j = job_of b in job_of_def b; refused_def b j; fits_def b j; wrong_def b f; reason_def f; count_def b; flag_def (num b 2); flag_def (num b 3); flag_def (num b 4); flag_def (num b 5); Older_told.Says.home_def 0;
  match f with
  | Length y -> if 0 <= y && y < j.years && y < 120 && j.years <= 120 && lengths_right b 8 0 j.years then begin length_at b 0 j.years y; days_is y end else ()
  | Rain (y, d) -> if 0 <= y && y < j.years && y < 120 && j.years <= 120 && lengths_right b 8 0 j.years && values_right b 8 0 j.years && 1 <= d && d <= num b (Older_told.Says.home y) then begin length_at b 0 j.years y; rain_at b 0 j.years y d end else ()
  | _ -> ()

let (one_said @ total) (b : bytes) (why : {w : int | refused b (job_of b) === Some w}) : {f : fault | wrong b f && reason f = why} =
  let j = job_of b in job_of_def b; refused_def b j; fits_def b j; count_def b; flag_def (num b 2); flag_def (num b 3); flag_def (num b 4); flag_def (num b 5); Older_told.Says.home_def 0;
  let say (f : {f : fault | wrong b f && reason f = why}) : {f : fault | wrong b f && reason f = why} = f in
  if why = 0 then begin
    wrong_def b Rest; wrong_def b (Setting 2); wrong_def b (Setting 3); wrong_def b (Setting 4); wrong_def b (Setting 5); wrong_def b Size;
    reason_def Rest; reason_def (Setting 2); reason_def (Setting 3); reason_def (Setting 4); reason_def (Setting 5); reason_def Size;
    if wrong b Rest then say Rest else if wrong b (Setting 2) then say (Setting 2) else if wrong b (Setting 3) then say (Setting 3) else if wrong b (Setting 4) then say (Setting 4) else if wrong b (Setting 5) then say (Setting 5) else say Size end
  else if why = 1 then begin wrong_def b Seasons; reason_def Seasons; say Seasons end
  else if why = 2 then begin wrong_def b Percent; reason_def Percent; say Percent end
  else if why = 3 then begin
    wrong_def b Lists; reason_def Lists;
    if wrong b Lists then say Lists else begin let y = length_out b 0 j.years in days_is y; wrong_def b (Length y); reason_def (Length y); say (Length y) end end
  else begin
    let z = rain_out b 0 j.years in length_at b 0 j.years z.year_; days_is z.year_; year_length_def z.year_; let f = Rain (z.year_, z.day_) in wrong_def b f; reason_def f; say f end
