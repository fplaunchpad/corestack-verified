(* The answers of question_spec.ml to section 5 are right by plain_answers.ml. *)
open Bigint
open Crop_spec
open First_laws
open Plain
open Plain_answers
open Read_laws

(* {1 The items of the predictions} *)

type place = {k : t | 1Z <= k}
let[@def transparent] choice (l : t list) : first = if number_at l 2Z = 0Z then Long else Sure
let[@def transparent] predictions (l : t list) (k : t) : prediction list = predictions_from l (9Z * k - 5Z) (number_at l 3Z - k + 1Z)
let[@def transparent] items (l : t list) : item option list = prediction_items (choice l) (number_at l 1Z) (predictions l 1Z)
let[@def transparent] is_used (l : t list) (k : t) : bool = item l k 1Z <> 0Z && item l k 4Z <> 0Z && item l k 2Z < item l k 3Z
let[@def transparent] own_season (l : t list) (k : t) : season = season_of (number_at l 1Z) (item l k 2Z) (item l k 3Z)
let[@def] says_of (l : t list) (k : t) : t list =
  [ item l k 4Z; item l k 5Z; item l k 6Z; item l k 7Z; item l k 8Z; item l k 9Z; (item l k 2Z + number_at l 1Z) / 86_400Z; (item l k 3Z + number_at l 1Z) / 86_400Z; (own_season l k).part ]
let[@def] used_item (l : t list) (k : t) : item option =
  if is_used l k then
    Some { key = 10_000Z * item l k 1Z + (own_season l k).year; r1 = (if number_at l 2Z = 0Z then (own_season l k).part else item l k 7Z); r2 = (if number_at l 2Z = 0Z then item l k 7Z else (own_season l k).part);
           r3 = 0Z - item l k 2Z; says = says_of l k }
  else None
let (here_is @ total) (l : t list) (k : place) :
    {u : unit | let p = prediction_at l (9Z * k - 5Z) in used_item l k === (if usable p then Some (prediction_item (choice l) (number_at l 1Z) p (season_of (number_at l 1Z) p.from p.upto)) else None)} =
  let p = prediction_at l (9Z * k - 5Z) in let shift = number_at l 1Z in
  prediction_at_def l (9Z * k - 5Z); usable_def p; let s = season_of shift p.from p.upto in prediction_item_def (choice l) shift p s; prediction_says_def shift p s; day_of_def shift p.from; day_of_def shift p.upto;
  item_def l k 1Z; item_def l k 2Z; item_def l k 3Z; item_def l k 4Z; item_def l k 5Z; item_def l k 6Z; item_def l k 7Z; item_def l k 8Z; item_def l k 9Z; used_item_def l k; says_of_def l k
let rec (item_is @ total) (l : t list) (m : place) (k : {k : t | m <= k && k <= number_at l 3Z}) :
    {u : unit | item_at (prediction_items (choice l) (number_at l 1Z) (predictions l m)) (k - m + 1Z) === used_item l k} =
  let shift = number_at l 1Z in let r = predictions l m in let i = prediction_items (choice l) shift r in
  predictions_from_def l (9Z * m - 5Z) (number_at l 3Z - m + 1Z); prediction_items_def (choice l) shift r; item_at_def i (k - m + 1Z);
  if m < k then item_is l (m + 1Z) k else here_is l k
[@@decreases k - m]
let rec (size_is @ total) (l : t list) (m : {m : place | m <= number_at l 3Z + 1Z}) : {u : unit | size (prediction_items (choice l) (number_at l 1Z) (predictions l m)) = number_at l 3Z - m + 1Z} =
  let r = predictions l m in let i = prediction_items (choice l) (number_at l 1Z) r in
  predictions_from_def l (9Z * m - 5Z) (number_at l 3Z - m + 1Z); prediction_items_def (choice l) (number_at l 1Z) r; size_def i; if m <= number_at l 3Z then size_is l (m + 1Z) else ()
[@@decreases number_at l 3Z + 1Z - m]
let[@def transparent] right (r : prediction list) : bool = Question_spec.fields_right r && Question_spec.times_right r && Question_spec.sures_right r
(* The part of a period that a crop year has is never far below 0. *)
let (part_low @ total) (shift : {v : t | inside (-50_400Z) v 50_400Z}) (start : t) (stop : {s : t | start < s && -2_208_988_800Z <= start && s <= 4_102_444_799Z}) : {u : unit | 0Z - 1_000_000_000_000_000_000Z <= (season_of shift start stop).part} =
  Year_laws.season_is start stop shift; let y = (season_of shift start stop).year in shared_def start stop shift y; july_def y; july_def (y + 1Z)
let rec (all_are_fair @ total) (first : first) (shift : {v : t | inside (-50_400Z) v 50_400Z}) (r : {r : prediction list | right r}) : {u : unit | all_fair (prediction_items first shift r)} =
  Question_spec.fields_right_def r; Question_spec.times_right_def r; Question_spec.sures_right_def r; prediction_items_def first shift r; all_fair_def (prediction_items first shift r);
  match r with [] -> () | p :: rest ->
    usable_def p; missing_def (); Question_spec.sure_right_def p.s1; Question_spec.right_or_missing_def 0Z p.s1 1_000_000_000_000_000_000Z; Question_spec.time_right_def p.from; Question_spec.time_right_def p.upto;
    let s = season_of shift p.from p.upto in (if usable p then part_low shift p.from p.upto else ()); let a = prediction_item first shift p s in prediction_item_def first shift p s; fair_def a; all_are_fair first shift rest

(* {1 Keys} *)

let (season_low @ total) (l : t list) (k : t) : {u : unit | let s = own_season l k in 1899Z <= s.year && s.year <= 2099Z} = Year_laws.season_is (item l k 2Z) (item l k 3Z) (number_at l 1Z)
let (year_of @ total) (l : t list) (k : t) (y : t) : {u : unit | is_crop_year (item l k 2Z) (item l k 3Z) (number_at l 1Z) y === ((own_season l k).year = y)} = Year_laws.year_is (item l k 2Z) (item l k 3Z) (number_at l 1Z) y
let (part_is @ total) (l : t list) (k : t) (y : t) : {u : unit | (own_season l k).year <> y || item_part l k y = (own_season l k).part} = item_part_def l k y; Year_laws.season_is (item l k 2Z) (item l k 3Z) (number_at l 1Z)
let rec (farm_low @ total) (l : t list) (m : {m : place | Question_spec.fields_right (predictions l m)}) (k : {k : t | m <= k && k <= number_at l 3Z}) : {u : unit | 0Z <= item l k 1Z} =
  let r = predictions l m in Question_spec.fields_right_def r; predictions_from_def l (9Z * m - 5Z) (number_at l 3Z - m + 1Z); prediction_at_def l (9Z * m - 5Z); item_def l k 1Z; if m < k then farm_low l (m + 1Z) k else ()
[@@decreases k - m]

let (split @ total) (farm : t) (y : {y : t | 0Z <= y && y < 10_000Z}) : {u : unit | let k = 10_000Z * farm + y in k / 10_000Z = farm && k mod 10_000Z = y} = ()
(* A prediction is of the farm and year [y] exactly when its item has their key. *)
let (key_is @ total) (l : t list) (farm : t) (y : {y : t | 1899Z <= y && y <= 2099Z}) (k : {k : place | k <= number_at l 3Z}) :
    {u : unit | is_of l farm y k === (farm <> 0Z && has_key (items l) (10_000Z * farm + y) k)} =
  item_is l 1Z k; is_of_def l farm y k; used_item_def l k; year_of l k y; season_low l k; split farm y;
  if is_used l k then split (item l k 1Z) (own_season l k).year else ()

(* {1 Which prediction is taken} *)

let rec (taken_right @ total) (l : t list) (farm : {f : t | f <> 0Z}) (y : {y : t | 1899Z <= y && y <= 2099Z}) (k : {k : place | k <= number_at l 3Z && is_of l farm y k}) (b : {b : item | used_item l k === Some b}) (j : place) :
    {u : unit | none_before (items l) (10_000Z * farm + y) b k j === no_stronger l farm y k j} =
  let key = 10_000Z * farm + y in let n = number_at l 3Z in none_before_def (items l) key b k j; no_stronger_def l farm y k j; size_is l 1Z;
  if j <= n then begin
    item_is l 1Z j; key_is l farm y j; stronger_def l y j k; is_of_def l farm y j; is_of_def l farm y k; used_item_def l j; used_item_def l k; part_is l j y; part_is l k y; year_of l j y; year_of l k y;
    (match used_item l j with None -> () | Some a -> beats_def a j b k); taken_right l farm y k b (j + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]
let rec (count_is @ total) (l : {l : t list | 0Z <= number_at l 3Z}) (farm : {f : t | f <> 0Z}) (y : {y : t | 1899Z <= y && y <= 2099Z}) (j : place) : {u : unit | how_many (items l) (10_000Z * farm + y) j = count_of l farm y j} =
  how_many_def (items l) (10_000Z * farm + y) j; count_of_def l farm y j; size_is l 1Z; if j <= number_at l 3Z then begin key_is l farm y j; count_is l farm y (j + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]

(* {1 The lines} *)

(* No item has a key without a farm or with a number behind it that is no crop year. *)
let[@def transparent] is_key (k : t) : bool = 10_000Z <= k && 1899Z <= k mod 10_000Z && k mod 10_000Z <= 2099Z
let rec (no_items @ total) (l : {l : t list | 0Z <= number_at l 3Z && Question_spec.fields_right (predictions l 1Z)}) (k : {k : t | not (is_key k)}) (j : place) : {u : unit | how_many (items l) k j = 0Z} =
  how_many_def (items l) k j; size_is l 1Z;
  if j <= number_at l 3Z then begin item_is l 1Z j; used_item_def l j; season_low l j; farm_low l 1Z j; (if is_used l j then split (item l j 1Z) (own_season l j).year else ()); no_items l k (j + 1Z) end else ()
[@@decreases let n = number_at l 3Z in if j <= n then n + 1Z - j else 0Z]
let[@def transparent] is_right (l : t list) : bool = 0Z <= number_at l 3Z && inside 0Z (number_at l 2Z) 1Z && inside (-50_400Z) (number_at l 1Z) 50_400Z && right (predictions l 1Z)
let (entry_is_1 @ total) (l : {l : t list | is_right l}) (k : t) : {u : unit | taken_from (items l) k 1Z (entry_of k (items l) 1Z)} =
  all_are_fair (choice l) (number_at l 1Z) (predictions l 1Z); entry_is (items l) k 1Z; from_place_def (items l) 1Z
let rec (skip @ total) (l : {l : t list | is_right l}) (k : t) (z : {z : t | k <= z}) (none : ((j : {j : t | k <= j && j < z}) -> {u : unit | not (is_key j)}) @ total) (stop : t) : {u : unit | lines (items l) k stop [] === lines (items l) z stop []} =
  lines_def (items l) k stop []; lines_def (items l) z stop [];
  if k < z then begin none k; no_items l k 1Z; entry_is_1 l k; taken_from_def (items l) k 1Z (entry_of k (items l) 1Z); skip l (k + 1Z) z (fun j -> none j) stop end else ()
[@@decreases z - k]

(* The nine numbers that are said about a prediction, one by one. *)
let (behind_nine @ total) (l : t list) (k : t) (r : t list) :
    {u : unit | before (says_of l k) r === item l k 4Z :: item l k 5Z :: item l k 6Z :: item l k 7Z :: item l k 8Z :: item l k 9Z :: (item l k 2Z + number_at l 1Z) / 86_400Z :: (item l k 3Z + number_at l 1Z) / 86_400Z :: (own_season l k).part :: r} =
  says_of_def l k; let shift = number_at l 1Z in before_def [] r;
  let v = [ (own_season l k).part ] in before_def v r; let v = (item l k 3Z + shift) / 86_400Z :: v in before_def v r; let v = (item l k 2Z + shift) / 86_400Z :: v in before_def v r;
  let v = item l k 9Z :: v in before_def v r; let v = item l k 8Z :: v in before_def v r; let v = item l k 7Z :: v in before_def v r;
  let v = item l k 6Z :: v in before_def v r; let v = item l k 5Z :: v in before_def v r; let v = item l k 4Z :: v in before_def v r
let (line_right @ total) (l : {l : t list | is_right l}) (a : t list) (farm : {f : t | 1Z <= f}) (y : {y : t | 1899Z <= y && y <= 2099Z}) (i : {i : t | 0Z <= i}) (e : {e : entry | entry_of (10_000Z * farm + y) (items l) 1Z === Some e})
    (more : {m : t list | rest_at a i === line (10_000Z * farm + y) e m}) : {u : unit | line_is l a farm y i && rest_at a (i + 13Z) === more && i + 13Z <= amount a && 1Z <= count_of l farm y 1Z} =
  let key = 10_000Z * farm + y in let k = e.place in
  entry_is_1 l key; taken_from_def (items l) key 1Z (Some e); count_is l farm y 1Z; size_is l 1Z; item_is l 1Z k; key_is l farm y k; taken_right l farm y k e.best 1Z; split farm y;
  line_def key e more; used_item_def l k; says_of_def l k; is_of_def l farm y k; part_is l k y; year_of l k y; line_is_def l a farm y i; is_day_def l (item l k 2Z) ((item l k 2Z + number_at l 1Z) / 86_400Z); is_day_def l (item l k 3Z) ((item l k 3Z + number_at l 1Z) / 86_400Z);
  behind_nine l k (e.many :: more);
  step a i; step a (i + 1Z); step a (i + 2Z); step a (i + 3Z); step a (i + 4Z); step a (i + 5Z); step a (i + 6Z); step a (i + 7Z); step a (i + 8Z); step a (i + 9Z); step a (i + 10Z); step a (i + 11Z); step a (i + 12Z)
let rec (lines_right @ total) (l : {l : t list | is_right l}) (a : t list) (farm : {f : t | 1Z <= f && f <= 1_000_000_001Z}) (y : {y : t | 1899Z <= y && y <= 2100Z})
    (i : {i : t | 1Z <= i && i <= amount a && rest_at a i === lines (items l) (10_000Z * farm + y) (no_key ()) []}) : {u : unit | lines_are l a farm y i} =
  let key = 10_000Z * farm + y in let stop = no_key () in no_key_def (); lines_are_def l a farm y i; lines_def (items l) key stop []; at_end a i;
  if 1_000_000_000Z < farm then ()
  else if 2099Z < y then begin
    skip l key (key + 9_799Z) (fun j -> let r = j - 10_000Z * farm in if r < 10_000Z then split farm r else split (farm + 1Z) (r - 10_000Z)) stop; lines_right l a (farm + 1Z) 1899Z i end
  else begin
    entry_is_1 l key; taken_from_def (items l) key 1Z (entry_of key (items l) 1Z); count_is l farm y 1Z;
    match entry_of key (items l) 1Z with
    | None -> lines_right l a farm (y + 1Z) i
    | Some e -> line_right l a farm y i e (lines (items l) (key + 1Z) stop []); lines_right l a farm (y + 1Z) (i + 13Z)
  end
[@@decreases (1_000_000_001Z - farm), (2100Z - y)]
let (crops_right @ total) (l : {l : t list | is_right l}) (a : {a : t list | 1Z <= amount a && rest_at a 1Z === lines (items l) 0Z (no_key ()) []}) : {u : unit | lines_are l a 1Z 1899Z 1Z} =
  skip l 0Z 11_899Z (fun j -> if j < 10_000Z then () else split 1Z (j - 10_000Z)) (no_key ()); lines_right l a 1Z 1899Z 1Z
