(* What is refused of a file for the zone a second time. A fault names one thing that is wrong. An accepted file has none, a refused one has one of the kind that
   is said, and none of a kind that comes before it. *)
open Numbers
open Common_spec
open Outline_spec

(* Reason 0: the first numbers are wrong, or no outline at all makes the numbers of the file. *)
let (unread_told @ total) (b : {b : bytes | match Zone_spec.input b with Unread -> true | Zone _ -> false}) (o : region) : {u : unit | not (Zone_told.Says.head b && Zone_told.Says.written b o) && Zone_spec.answer b === [Refused 0]} =
  Zone_spec.answer_def b; if Zone_told.Says.head b && Zone_told.Says.written b o then Zone_told.written_told b o else ()

type fault =
  | Corner of point   (* a corner of the outline lies beyond 180 degrees east or west or 90 degrees north or south *)
  | Boxes             (* there is no box, or there are more than 20 *)
  | Unknown of int    (* a side of this box is a number beyond 63 bits, or -2^62 *)
  | West of int       (* the west side of this box is not west of the east side *)
  | South of int      (* the south side of this box is not south of the north side *)
  | Percent of int    (* the percent of this box is not from 0 to 100 *)
  | No_zone           (* no box shares an area above 0 with the outline *)

let[@def] lost (v : int) = v <= -4_611_686_018_427_387_904
let[@def] is_box (b : bytes) (k : int) = 1 <= k && k <= num b 4 && num b 4 <= count b
(* No box from [k] on shares anything. *)
let[@def] rec all_nothing (b : bytes) (s : Zone_told.shape) (k : int) = if 1 <= k && k <= num b 4 then Zone_told.Says.nothing (Zone_told.Says.share b s k) && all_nothing b s (k + 1) else true
[@@decreases let k : int = k in let n : int = num b 4 in if 1 <= k && k <= n then n - k + 1 else 0]
(* [o] is the outline of the file, and [s] has its corners. *)
let[@def] wrong (b : bytes) (o : region) (s : Zone_told.shape) (f : fault) : bool @ ghost = ghost_ (
  match f with
  | Corner p -> Region_faults_told.of_region o p && Region_faults_told.far_out (Bigint.of_int (num b 2)) p
  | Boxes -> num b 4 = 0 || 20 < num b 4
  | Unknown k -> is_box b k && (lost (num b (5 * k + 1)) || lost (num b (5 * k + 2)) || lost (num b (5 * k + 3)) || lost (num b (5 * k + 4)))
  | West k -> is_box b k && num b (5 * k + 3) <= num b (5 * k + 1)
  | South k -> is_box b k && num b (5 * k + 4) <= num b (5 * k + 2)
  | Percent k -> is_box b k && (num b (5 * k + 5) < 0 || 100 < num b (5 * k + 5))
  | No_zone -> all_nothing b s 1)
let[@def] reason (f : fault) = match f with Corner _ -> 1 | Boxes -> 2 | Unknown _ -> 2 | West _ -> 2 | South _ -> 2 | Percent _ -> 2 | No_zone -> 3

(* {1 The table} *)

let[@def] sound (b : bytes) (k : int) = not (lost (num b (5 * k + 1))) && not (lost (num b (5 * k + 2))) && num b (5 * k + 1) < num b (5 * k + 3) && num b (5 * k + 2) < num b (5 * k + 4) && 0 <= num b (5 * k + 5) && num b (5 * k + 5) <= 100
let (sound_is @ total) (b : bytes) (i : {i : int | 0 <= i && i < count b}) : {u : unit | sound b (i + 1) = Zone_spec.side_right (Zone_spec.side b i)} =
  count_def b; sound_def b (i + 1); Zone_spec.side_def b i; Zone_spec.side_right_def (Zone_spec.side b i); far_def (); lost_def (num b (5 * i + 6)); lost_def (num b (5 * i + 7))
let rec (table_at @ total) (b : bytes) (n : {n : int | n <= count b}) (i : {i : int | 0 <= i && Zone_spec.table_right b n i}) (k : {k : int | i < k && k <= n}) : {u : unit | sound b k} =
  Zone_spec.table_right_def b n i; sound_is b i; if k = i + 1 then () else table_at b n (i + 1) k
[@@decreases let i : int = i in let k : int = k in k - i]
let rec (table_out @ total) (b : bytes) (n : {n : int | n <= count b}) (i : {i : int | 0 <= i && not (Zone_spec.table_right b n i)}) : {k : int | i < k && k <= n && not (sound b k)} =
  Zone_spec.table_right_def b n i; if i < n then begin sound_is b i; if sound b (i + 1) then table_out b n (i + 1) else i + 1 end else i + 1
[@@decreases let i : int = i in let n : int = n in if i < n then n - i else 0]

let rec (nothing_at @ total) (b : bytes) (s : Zone_told.shape) (i : {i : int | 1 <= i && all_nothing b s i}) (k : {k : int | i <= k && k <= num b 4}) : {u : unit | Zone_told.Says.nothing (Zone_told.Says.share b s k)} =
  all_nothing_def b s i; if k = i then () else nothing_at b s (i + 1) k
[@@decreases let i : int = i in let k : int = k in k - i]
let rec (nothing_from @ total) (b : {b : Zone_told.readable | Zone_spec.answer b === [Refused 3]}) (s : {s : Zone_told.shape | Zone_told.Says.same (Zone_told.outline_of b) s}) (k : {k : int | 1 <= k}) : {u : unit | all_nothing b s k} =
  all_nothing_def b s k; if k <= num b 4 then begin Zone_told.no_zone_told b s k; Zone_told.read_told b; Zone_told.Says.head_def b; count_def b; nothing_from b s (k + 1) end else ()
[@@decreases let k : int = k in let n : int = num b 4 in if k <= n then n - k + 1 else 0]

(* {1 The laws} *)

(* No fault of an accepted file, and none before the reason of a refused one. *)
let (none_before @ total) (b : Zone_told.readable) (s : {s : Zone_told.shape | Zone_told.Says.same (Zone_told.outline_of b) s}) (f : fault) :
    {u : unit | match Zone_spec.answer b with [Refused why] -> not (wrong b (Zone_told.outline_of b) s f) || why <= reason f | _ -> not (wrong b (Zone_told.outline_of b) s f)} = ghost_ (
  let o = Zone_told.outline_of b in let j = Zone_spec.job_of b in Zone_spec.answer_def b; Zone_spec.job_of_def b; Zone_told.read_told b; Zone_told.Says.head_def b; count_def b; wrong_def b o s f; reason_def f;
  let u = Bigint.of_int j.unit_ in
  let table (k : int) : {u : unit | not (1 <= k && k <= num b 4 && num b 4 <= 20 && Zone_spec.table_right b (num b 4) 0) || sound b k} = if 1 <= k && k <= num b 4 && num b 4 <= 20 && Zone_spec.table_right b (num b 4) 0 then table_at b (num b 4) 0 k else () in
  match f with
  | Corner p -> if Region_spec.Range.outline_in u o && Region_faults_told.of_region o p then Region_faults_told.region_at u o p else ()
  | Boxes -> ()
  | Unknown k -> table k; is_box_def b k; sound_def b k; lost_def (num b (5 * k + 1)); lost_def (num b (5 * k + 2)); lost_def (num b (5 * k + 3)); lost_def (num b (5 * k + 4))
  | West k -> table k; is_box_def b k; sound_def b k
  | South k -> table k; is_box_def b k; sound_def b k
  | Percent k -> table k; is_box_def b k; sound_def b k
  | No_zone ->
    (match Zone_spec.answer b with
     | [Numbers _] -> if all_nothing b s 1 then begin let z = Zone_told.zone_told b s 1 in nothing_at b s 1 z; let _ = Zone_told.zone_told b s z in Zone_told.Says.wins_def b s z 1; Zone_told.Says.something_def (Zone_told.Says.share b s z); Zone_told.Says.nothing_def (Zone_told.Says.share b s z) end else ()
     | _ -> ()))

let (one_said @ total) (b : Zone_told.readable) (s : {s : Zone_told.shape | Zone_told.Says.same (Zone_told.outline_of b) s}) (why : {w : int | Zone_spec.answer b === [Refused w]}) :
    {f : fault | wrong b (Zone_told.outline_of b) s f && reason f = why} @ ghost = ghost_ (
  let o = Zone_told.outline_of b in let j = Zone_spec.job_of b in Zone_spec.answer_def b; Zone_spec.job_of_def b; Zone_told.read_told b; Zone_told.Says.head_def b; count_def b;
  let u = Bigint.of_int j.unit_ in
  let say (f : {f : fault | wrong b o s f && reason f = why}) : {f : fault | wrong b o s f && reason f = why} = f in
  if why = 1 then begin let p = Region_faults_told.region_out u o in wrong_def b o s (Corner p); reason_def (Corner p); say (Corner p) end
  else if why = 2 then begin
    wrong_def b o s Boxes; reason_def Boxes;
    if num b 4 = 0 || 20 < num b 4 then say Boxes
    else begin
      let k = table_out b j.lines 0 in sound_def b k; is_box_def b k; lost_def (num b (5 * k + 1)); lost_def (num b (5 * k + 2));
      wrong_def b o s (Unknown k); wrong_def b o s (West k); wrong_def b o s (South k); wrong_def b o s (Percent k); reason_def (Unknown k); reason_def (West k); reason_def (South k); reason_def (Percent k);
      if lost (num b (5 * k + 1)) || lost (num b (5 * k + 2)) then say (Unknown k) else if num b (5 * k + 3) <= num b (5 * k + 1) then say (West k) else if num b (5 * k + 4) <= num b (5 * k + 2) then say (South k) else say (Percent k) end end
  else begin nothing_from b s 1; wrong_def b o s No_zone; reason_def No_zone; say No_zone end)

(* What the area is asked for: the units of the outline and of the table, and the west, south, east and north side of box k, each as its eight bytes in the
   file say, with their sign. So it is the box of the file, wherever it lies. This holds when the table is not refused. *)
let (box_told @ total) (b : {b : Zone_told.readable | match Zone_spec.answer b with [Refused why] -> why = 3 | _ -> true}) (s : Zone_told.shape) (k : {k : int | 1 <= k && k <= num b 4}) :
    {u : unit | let n (i : int) = Numbers_told.Says.eight b (8 * i) in Zone_told.Says.share b s k === Zone_area.amount (n 2) (n 3) s (n (5 * k + 1)) (n (5 * k + 2)) (n (5 * k + 3)) (n (5 * k + 4))} =
  Zone_spec.answer_def b; Zone_spec.job_of_def b; Zone_told.read_told b; Zone_told.Says.head_def b; count_def b; table_at b (num b 4) 0 k; sound_def b k;
  Zone_told.Says.share_def b s k; lost_def (num b (5 * k + 1)); lost_def (num b (5 * k + 2));
  let same (i : {i : int | 0 <= i && i < count b && -4_611_686_018_427_387_904 < num b i}) : {u : unit | Zone_told.Says.big b i = Numbers_told.Says.eight b (8 * i)} = Zone_told.Says.big_def b i; Numbers_told.number_told b i in
  far_def (); num_def b (5 * k + 1); num_def b (5 * k + 2); num_def b (5 * k + 3); num_def b (5 * k + 4);
  same 2; same 3; same (5 * k + 1); same (5 * k + 2); same (5 * k + 3); same (5 * k + 4)

(* The answer is one line, a zone or one of the four reasons, and 0 only for a file that says of no outline what it is. *)
let (one_line @ total) (b : bytes) : {u : unit | match Zone_spec.answer b with
    | [Refused why] -> 0 <= why && why <= 3 && (why = 0) = (match Zone_spec.input b with Unread -> true | Zone _ -> false)
    | [Numbers _] -> true
    | _ -> false} = Zone_spec.answer_def b
