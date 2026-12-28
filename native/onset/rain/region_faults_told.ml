(* What is refused of a file for the regions a second time. A fault names one thing that is wrong. An accepted file has none, a refused one has one of the
   kind that is said, and none of a kind that comes before it. *)
open Numbers
open Common_spec
open Outline_spec
open Region_spec
open Common_told
open Region_told

(* {1 A file without areas}  Reason 0: the first numbers are wrong, or no areas and outlines at all make the numbers of the file. *)

let (unread_told @ total) (b : {b : bytes | match input b with Unread -> true | Map _ -> false}) (tehsils : area list) (country : area list) : {u : unit | not (Says.head b && Says.written b tehsils country)} =
  if Says.head b && Says.written b tehsils country then written_told b tehsils country else ()

(* {1 Faults of the other files}  [m] is what is written in the file. *)

type fault =
  | Part                    (* the part of the grid has no cell, more than 1,000 rows or columns, or is not all on the grid *)
  | Land_number             (* number 5 is not that of the cells *)
  | Land of int             (* the mark for land of this cell is not 0 or 1 *)
  | Code of area            (* the code of this area is not from 0 to 7 *)
  | Corner of area * point  (* a corner of this area or outline of the mainland lies beyond 180 degrees east or west or 90 degrees north or south *)
  | No_code                 (* no area with a code has the centre of a cell *)

let[@def] rec one_of (l : area list) (a : area) : bool @ ghost = ghost_ (match l with [] -> false | x :: later -> x === a || one_of later a)
let[@def] rec of_ring (l : ring) (p : point) : bool @ ghost = ghost_ (match l with [] -> false | x :: later -> x === p || of_ring later p)
let[@def] rec of_part (l : part) (p : point) : bool @ ghost = ghost_ (match l with [] -> false | x :: later -> of_ring x p || of_part later p)
let[@def] rec of_region (l : region) (p : point) : bool @ ghost = ghost_ (match l with [] -> false | x :: later -> of_part x p || of_region later p)
let[@def] is_part (b : bytes) = let down = num b 3 in let across = num b 4 in
  1 <= down && down <= 1_000 && 1 <= across && across <= 1_000 && 0 <= num b 1 && num b 1 <= 4_000 - down && 0 <= num b 2 && num b 2 <= 7_200 - across
(* In units of 1 / (40 u) of a degree. *)
let[@def] far_out (u : Bigint.t) (p : point) = Bigint.( < ) (Bigint.mul 180Z (Bigint.mul 40Z u)) p.x || Bigint.( < ) (Bigint.mul 180Z (Bigint.mul 40Z u)) (Bigint.neg p.x)
  || Bigint.( < ) (Bigint.mul 90Z (Bigint.mul 40Z u)) p.y || Bigint.( < ) (Bigint.mul 90Z (Bigint.mul 40Z u)) (Bigint.neg p.y)
let[@def] wrong (b : bytes) (m : map) (f : fault) : bool @ ghost = ghost_ (
  match f with
  | Part -> not (is_part b)
  | Land_number -> is_part b && num b 5 <> num b 3 * num b 4
  | Land p -> 0 <= p && p < num b 5 && num b 5 <= count b && num b (9 + p) <> 0 && num b (9 + p) <> 1
  | Code a -> one_of m.tehsils a && (a.code < 0 || 7 < a.code)
  | Corner (a, p) -> (one_of m.tehsils a || one_of m.country a) && of_region a.outline p && far_out (Bigint.of_int (num b 6)) p
  | No_code -> not (some_code m 0))
let[@def] reason (f : fault) = match f with Part -> 1 | Land_number -> 2 | Land _ -> 2 | Code _ -> 3 | Corner (_, _) -> 4 | No_code -> 5

(* {1 Codes and corners} *)

let rec (codes_at @ total) (l : {l : area list | codes_right l}) (a : {a : area | one_of l a}) : {u : unit | 0 <= a.code && a.code <= 7} = ghost_ (
  codes_right_def l; one_of_def l a; match l with [] -> () | x :: later -> if one_of later a then codes_at later a else ())
let rec (codes_out @ total) (l : {l : area list | not (codes_right l)}) : {a : area | one_of l a && (a.code < 0 || 7 < a.code)} @ ghost = ghost_ (
  codes_right_def l; match l with [] -> { code = 8; outline = [] } | x :: later -> if x.code < 0 || 7 < x.code then begin one_of_def l x; x end else begin let a = codes_out later in one_of_def l a; a end)

let (far_is @ total) (u : Bigint.t) (p : point) : {z : unit | far_out u p = not (Range.on_earth u p)} = far_out_def u p; Range.on_earth_def u p
let rec (ring_at @ total) (u : Bigint.t) (l : {l : ring | Range.ring_in u l}) (p : {p : point | of_ring l p}) : {z : unit | not (far_out u p)} = ghost_ (
  Range.ring_in_def u l; of_ring_def l p; far_is u p; match l with [] -> () | _ :: later -> if of_ring later p then ring_at u later p else ())
let rec (part_at @ total) (u : Bigint.t) (l : {l : part | Range.part_in u l}) (p : {p : point | of_part l p}) : {z : unit | not (far_out u p)} = ghost_ (
  Range.part_in_def u l; of_part_def l p; match l with [] -> () | x :: later -> if of_ring x p then ring_at u x p else part_at u later p)
let rec (region_at @ total) (u : Bigint.t) (l : {l : region | Range.outline_in u l}) (p : {p : point | of_region l p}) : {z : unit | not (far_out u p)} = ghost_ (
  Range.outline_in_def u l; of_region_def l p; match l with [] -> () | x :: later -> if of_part x p then part_at u x p else region_at u later p)

let rec (area_at @ total) (u : Bigint.t) (l : {l : area list | Range.areas_in u l}) (a : {a : area | one_of l a}) (p : {p : point | of_region a.outline p}) : {z : unit | not (far_out u p)} = ghost_ (
  Range.areas_in_def u l; one_of_def l a; match l with [] -> () | _ :: later -> if one_of later a then area_at u later a p else region_at u a.outline p)

let rec (ring_out @ total) (u : Bigint.t) (l : {l : ring | not (Range.ring_in u l)}) : {p : point | of_ring l p && far_out u p} @ ghost = ghost_ (
  Range.ring_in_def u l; match l with [] -> { x = 0Z; y = 0Z } | p :: later -> far_is u p; if far_out u p then begin of_ring_def l p; p end else begin let q = ring_out u later in of_ring_def l q; q end)
let rec (part_out @ total) (u : Bigint.t) (l : {l : part | not (Range.part_in u l)}) : {p : point | of_part l p && far_out u p} @ ghost = ghost_ (
  Range.part_in_def u l; match l with [] -> { x = 0Z; y = 0Z } | r :: later -> if Range.ring_in u r then begin let q = part_out u later in of_part_def l q; q end else begin let q = ring_out u r in of_part_def l q; q end)
let rec (region_out @ total) (u : Bigint.t) (l : {l : region | not (Range.outline_in u l)}) : {p : point | of_region l p && far_out u p} @ ghost = ghost_ (
  Range.outline_in_def u l; match l with [] -> { x = 0Z; y = 0Z } | r :: later -> if Range.part_in u r then begin let q = region_out u later in of_region_def l q; q end else begin let q = part_out u r in of_region_def l q; q end)

type corner = { of_area : area; its_point : point }
let rec (area_out @ total) (u : Bigint.t) (l : {l : area list | not (Range.areas_in u l)}) : {c : corner | one_of l c.of_area && of_region c.of_area.outline c.its_point && far_out u c.its_point} @ ghost = ghost_ (
  Range.areas_in_def u l;
  match l with
  | [] -> { of_area = { code = 0; outline = [] }; its_point = { x = 0Z; y = 0Z } }
  | a :: later -> if Range.outline_in u a.outline then begin let c = area_out u later in one_of_def l c.of_area; c end else begin let p = region_out u a.outline in one_of_def l a; { of_area = a; its_point = p } end)

(* {1 The laws} *)

(* [No_code] in the words of the second statement: with it no cell has an area, and without it some cell has one. *)
let rec (free_row @ total) (m : map) (a : int) (e : {e : int | 0 <= e && not (some_along m a e)}) (q : {q : int | e <= q && q < m.j.across}) : {u : unit | own m a q = 0} =
  some_along_def m a e; if e = q then () else free_row m a (e + 1) q
[@@decreases let e : int = e in let q : int = q in q - e]
let rec (free_part @ total) (m : map) (a : {a : int | 0 <= a && not (some_code m a)}) (p : {p : int | a <= p && p < m.j.down}) (q : {q : int | 0 <= q && q < m.j.across}) : {u : unit | own m p q = 0} =
  some_code_def m a; if a = p then free_row m a 0 q else free_part m (a + 1) p q
[@@decreases let a : int = a in let p : int = p in p - a]

let (names @ total) (b : bytes) (m : {m : map | input b === Map m}) : {u : unit | let j = m.j in j.row = num b 1 && j.col = num b 2 && j.down = num b 3 && j.across = num b 4 && j.lands = num b 5 && j.unit_ = num b 6 && num b 5 <= count b
      && is_part b = on_grid j.row j.col j.down j.across && (not (is_part b) || (1 <= num b 3 * num b 4 && num b 3 * num b 4 <= 1_000_000))} =
  read_told b; job_of_def b; is_part_def b; on_grid_def m.j.row m.j.col m.j.down m.j.across; Says.head_def b; if is_part b then Place.inside 0 0 (num b 3) (num b 4) else ()

(* No fault of an accepted file, and none before the reason [why] of a refused one. *)
let (none_before @ total) (b : bytes) (m : {m : map | input b === Map m}) (f : fault) : {u : unit | match refused b m with None -> not (wrong b m f) | Some why -> not (wrong b m f) || why <= reason f} = ghost_ (
  names b m; count_def b; refused_def b m; wrong_def b m f; reason_def f; let j = m.j in let u = Bigint.of_int j.unit_ in
  match f with
  | Land p -> if 0 <= p && p < j.lands && all_in b 0 1 9 (9 + j.lands) then Common.in_range b 0 1 9 (9 + j.lands) (9 + p) else ()
  | Code a -> if codes_right m.tehsils && wrong b m f then codes_at m.tehsils a else ()
  | Corner (a, p) ->
    if Range.areas_in u m.tehsils && Range.areas_in u m.country && wrong b m f then (if one_of m.tehsils a then area_at u m.tehsils a p else area_at u m.country a p) else ()
  | _ -> ())

let (one_said @ total) (b : bytes) (m : {m : map | input b === Map m}) (why : {w : int | refused b m === Some w}) : {f : fault | wrong b m f && reason f = why} @ ghost = ghost_ (
  names b m; count_def b; refused_def b m; let j = m.j in let u = Bigint.of_int j.unit_ in
  let say (f : {f : fault | wrong b m f && reason f = why}) : {f : fault | wrong b m f && reason f = why} = f in
  if why = 1 then begin wrong_def b m Part; reason_def Part; say Part end
  else if why = 2 then begin
    wrong_def b m Land_number; reason_def Land_number;
    if j.lands <> num b 3 * num b 4 then say Land_number else begin let p = outside b 0 1 9 (9 + j.lands) - 9 in wrong_def b m (Land p); reason_def (Land p); say (Land p) end end
  else if why = 3 then begin let a = codes_out m.tehsils in wrong_def b m (Code a); reason_def (Code a); say (Code a) end
  else if why = 4 then begin
    let c = if Range.areas_in u m.tehsils then area_out u m.country else area_out u m.tehsils in let f = Corner (c.of_area, c.its_point) in wrong_def b m f; reason_def f; say f end
  else begin wrong_def b m No_code; reason_def No_code; say No_code end)


(* Reason 5 in the words of the second statement: no cell of the part has its centre in an area with a code. An accepted file has such a cell. *)
let (no_area_told @ total) (b : readable) (r : int) (c : {c : int | Says.on_part b r c && refused b (map_of b) === Some 5}) : {u : unit | not (Says.some_area b (map_of b).tehsils r c)} = ghost_ (
  let m = map_of b in names b m; refused_def b m; located_def b; Says.on_part_def b r c; free_part m 0 r c; own_told b r c)
let (some_area_told @ total) (b : accepted) : {t : place | Says.on_part b t.row_ t.col_ && Says.some_area b (map_of b).tehsils t.row_ t.col_} = parts b; let t = some_place b 0 in own_told b t.row_ t.col_; t
