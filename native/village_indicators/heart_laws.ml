(* Section 2, the one way to treat what is missing, as laws about each figure of an answer.

   [honest]: the value is M exactly when there is a reason, so a missing figure is never a number, and a number never stands for a missing one.
   The laws on reasons say for each figure which reason comes first. In section 6 a row has no reason: its gram panchayat is M exactly in kind 3. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Row_laws

let[@def transparent] agree (a : bool) (b : bool) : bool = if a then b else not b
let[@def] honest (f : figure) : bool @ ghost = ghost_ ((f.v = m ()) === (f.reason <> 0Z))
let (unless_honest @ total) (why : t) (v : {v : t | why <> 0Z || v <> m ()}) : {u : unit | honest (unless why v) && (unless why v).reason = why} = let f = unless why v in unless_is why v; honest_def f

(* {1 The numbers of an answer} *)

(* A value and its reason, and so on to the end. *)
let[@def] rec all_honest (l : t list) : bool = match l with [] -> true | v :: reason :: rest -> agree (v = m ()) (reason <> 0Z) && all_honest rest | _ -> false
(* The same with k and n behind each figure. *)
let[@def] rec all_counted (l : t list) : bool = match l with [] -> true | v :: reason :: k :: n :: rest -> agree (v = m ()) (reason <> 0Z) && 0Z <= k && k <= n && (reason <> 0Z || 1Z <= k) && all_counted rest | _ -> false
(* Rows of a kind, a village and a gram panchayat. *)
let[@def] rec all_rows_honest (l : t list) : bool = match l with [] -> true | kind :: _ :: g :: rest -> agree (g = m ()) (kind = 3Z) && all_rows_honest rest | _ -> false
let[@def] says_missing (kind : t) (l : t list) : bool =
  if kind = 3Z then all_counted l
  else if kind = 4Z then all_honest l
  else if kind = 5Z then (match l with v :: reason :: _ :: _ :: rest -> all_honest [ v; reason ] && all_honest rest | _ -> false)
  else match l with _ :: _ :: rest -> all_rows_honest rest | _ -> false

let (put_honest @ total) (f : {f : figure | honest f}) (rest : {r : t list | all_honest r}) : {u : unit | all_honest (put f rest)} = put_def f rest; honest_def f; all_honest_def (put f rest)
let (counted_honest @ total) (f : {f : figure | honest f}) (k : {k : t | 0Z <= k && (f.reason <> 0Z || 1Z <= k)}) (n : {n : t | k <= n}) (rest : {r : t list | all_counted r}) : {u : unit | all_counted (counted f k n rest)} =
  counted_def f k n rest; honest_def f; all_counted_def (counted f k n rest)

let rec (knowns_told @ total) (l : t list) : {u : unit | 0Z <= knowns l} = knowns_def l; match l with [] -> () | why :: r -> one_if_def (why = 0Z); knowns_told r

(* {1 Section 3} *)

let[@def] sort_of (what : t) : topic = if what = 1Z || what = 2Z then Distances else if what = 3Z then Animals else People
(* The figure of a village is not below 0, so it is not M. *)
let (village_honest @ total) (what : t) (of_ : t) (layer : {l : layer | layer_right (sort_of what) l}) (v : t) : {u : unit | let f = of_village what of_ layer v in honest f && (f.reason <> 0Z || 0Z <= f.v)} =
  let sort = sort_of what in sort_of_def what; of_village_def what of_ layer v; number_right sort layer v 0Z; number_right sort layer v 1Z; number_right sort layer v 2Z; number_right sort layer v 3Z;
  first_missing_def [];
  if what = 1Z then begin
    let a = cell layer v 0Z in let b = cell layer v 1Z in let c = cell layer v 2Z in first_missing_def [ a; b; c ]; first_missing_def [ b; c ]; first_missing_def [ c ];
    let p = num a in let q = num b in let r = num c in smaller_def p q; smaller_def (smaller p q) r; larger_def p q; larger_def (larger p q) r;
    let x = if of_ = 1Z then smaller (smaller p q) r else larger (larger p q) r in figure_def [ a; b; c ] x; unless_is (first_missing [ a; b; c ]) x; unless_honest (first_missing [ a; b; c ]) x end
  else if what = 2Z then begin let o = cell layer v 3Z in first_missing_def [ o ]; figure_def [ o ] (num o); unless_is o.why (num o); unless_honest o.why (num o) end
  else if what = 3Z then begin
    let l = cell layer v 0Z in let s = cell layer v 1Z in first_missing_def [ l; s ]; first_missing_def [ s ]; let x = 3Z * num l + num s in let why = first_missing [ l; s ] in figure_def [ l; s ] x; unless_is why x; unless_honest why x end
  else begin let g = cell layer v 0Z in first_missing_def [ g ]; figure_def [ g ] (num g); unless_is g.why (num g); unless_honest g.why (num g) end

let rec (largest_up @ total) (what : t) (of_ : t) (layer : {l : layer | layer_right (sort_of what) l}) (l : t list) : {u : unit | match largest_known (of_villages what of_ layer l) with Some v -> 0Z <= v | None -> true} =
  of_villages_def what of_ layer l; largest_known_def (of_villages what of_ layer l);
  match l with [] -> () | v :: r -> village_honest what of_ layer v; largest_up what of_ layer r; (match largest_known (of_villages what of_ layer r) with Some w -> larger_def (of_village what of_ layer v).v w | None -> ())

(* Why a figure of a watershed is missing: the list, no village in it, and then the villages. *)
let[@def] why_over (over : t) (gaps : t) (list : cell) (l : figure list) : t =
  if list.why <> 0Z then list.why else match l with [] -> 5Z | f :: _ -> if over = 1Z then (if gaps = 1Z && 1Z <= knowns (reasons l) then 0Z else first_reason (reasons l)) else f.reason
let (over_told @ total) (what : t) (of_ : t) (over : t) (gaps : t) (list : cell) (layer : {l : layer | layer_right (sort_of what) l}) (vs : t list) (rest : t list) :
    {u : unit | let l = of_villages what of_ layer vs in let a = over_villages over gaps list l rest in
      (not (all_counted rest) || all_counted a)
      && (match a with v :: reason :: k :: n :: more -> reason = why_over over gaps list l && n = (if list.why <> 0Z then 0Z else length vs) && (over <> 1Z || list.why <> 0Z || k = knowns (reasons l)) && more === rest && agree (v = m ()) (reason <> 0Z) | _ -> false)} =
  let l = of_villages what of_ layer vs in let r = reasons l in over_villages_def over gaps list l rest; why_over_def over gaps list l; of_villages_def what of_ layer vs; reasons_def l; length_def r; knowns_def r; length_def vs;
  Village_laws.many_told what of_ layer vs; Village_laws.some_lost r; Village_laws.none_known l; Village_laws.length_up r; length_def []; gap_reason_def gaps r; one_if_def true; one_if_def false;
  let give (f : {f : figure | honest f}) (k : {k : t | 0Z <= k && (f.reason <> 0Z || 1Z <= k)}) (n : {n : t | k <= n}) : {u : unit | (not (all_counted rest) || all_counted (counted f k n rest)) && counted f k n rest === f.v :: f.reason :: k :: n :: rest && agree (f.v = m ()) (f.reason <> 0Z)} =
    counted_def f k n rest; honest_def f; if all_counted rest then counted_honest f k n rest else () in
  (match vs with [] -> () | _ :: more -> Village_laws.length_up more);
  if list.why <> 0Z then begin none_def list.why; honest_def (none list.why); give (none list.why) 0Z 0Z end
  else if over = 1Z then begin
    let why = gap_reason gaps r in let v = (match largest_known l with Some v -> v | None -> 0Z) in largest_up what of_ layer vs; unless_honest why v; give (unless why v) (knowns r) (length r) end
  else match vs with
    | [] -> none_def 5Z; honest_def (none 5Z); give (none 5Z) 0Z 0Z
    | v :: more -> let f = of_village what of_ layer v in village_honest what of_ layer v; one_if_def (f.reason = 0Z); Village_laws.length_up more; give f (one_if (f.reason = 0Z)) (length r)

(* The figures of the villages of a list. *)
let[@def] at_villages (what : t) (of_ : t) (layer : layer) (list : cell) : figure list = of_villages what of_ layer (villages (entries list))
(* The four figures of a watershed, each with its reason. *)
let (watershed_told @ total) (of_ : t) (over : t) (gaps : t) (c : cell) (d : {l : layer | layer_right Distances l}) (b : {l : layer | layer_right Animals l}) (g : {l : layer | layer_right People l}) (rest : t list) :
    {u : unit | match watershed of_ over gaps c d b g rest with
      | _ :: r1 :: _ :: _ :: _ :: r2 :: _ :: _ :: _ :: r3 :: _ :: _ :: _ :: r4 :: _ :: _ :: more ->
        r1 = why_over over gaps c (at_villages 1Z of_ d c) && r2 = why_over over gaps c (at_villages 2Z of_ d c) && r3 = why_over over gaps c (at_villages 3Z of_ b c) && r4 = why_over over gaps c (at_villages 4Z of_ g c) && more === rest
        && (not (all_counted rest) || all_counted (watershed of_ over gaps c d b g rest))
      | _ -> false} =
  watershed_def of_ over gaps c d b g rest; let vs = villages (entries c) in sort_of_def 1Z; sort_of_def 2Z; sort_of_def 3Z; sort_of_def 4Z;
  at_villages_def 1Z of_ d c; at_villages_def 2Z of_ d c; at_villages_def 3Z of_ b c; at_villages_def 4Z of_ g c;
  let r4 = over_villages over gaps c (of_villages 4Z of_ g vs) rest in let r3 = over_villages over gaps c (of_villages 3Z of_ b vs) r4 in let r2 = over_villages over gaps c (of_villages 2Z of_ d vs) r3 in
  over_told 4Z of_ over gaps c g vs rest; over_told 3Z of_ over gaps c b vs r4; over_told 2Z of_ over gaps c d vs r3; over_told 1Z of_ over gaps c d vs r2
let rec (watersheds_honest @ total) (of_ : t) (over : t) (gaps : t) (lists : layer) (d : {l : layer | layer_right Distances l}) (b : {l : layer | layer_right Animals l}) (g : {l : layer | layer_right People l}) (asked : t list) :
    {u : unit | all_counted (watersheds of_ over gaps lists d b g asked)} =
  watersheds_def of_ over gaps lists d b g asked; all_counted_def [];
  match asked with [] -> () | w :: rest -> watersheds_honest of_ over gaps lists d b g rest; watershed_told of_ over gaps (cell lists w 0Z) d b g (watersheds of_ over gaps lists d b g rest)

(* {1 Section 4} *)

let rec (key_up @ total) (l : line list) (v : t) : {u : unit | 0Z <= with_key l v} = with_key_def l v; match l with [] -> () | x :: r -> one_if_def (x.key = v); key_up r v
let rec (sector_up @ total) (l : line list) (s : value) : {u : unit | 0Z <= with_sector l s} = with_sector_def l s; match l with [] -> () | x :: r -> one_if_def (same_value (field x.fields 1Z) s); sector_up r s
let (feature_honest @ total) (there : bool) (v : {v : t | 0Z <= v}) : {u : unit | honest (feature there v) && (feature there v).reason = (if there then 0Z else 1Z)} = feature_def there v; unless_honest (if there then 0Z else 1Z) v
(* Each figure from here on has this reason. *)
let[@def] rec all_reason (why : t) (l : t list) : bool = match l with [] -> true | _ :: reason :: rest -> reason = why && all_reason why rest | _ -> false
let (put_reason @ total) (why : t) (f : {f : figure | honest f && f.reason = why}) (rest : {r : t list | all_honest r && all_reason why r}) : {u : unit | all_honest (put f rest) && all_reason why (put f rest)} =
  put_honest f rest; put_def f rest; all_reason_def why (put f rest)
let rec (sectors_honest @ total) (there : bool) (l : line list) (i : t) (s : t) : {u : unit | let f = sectors there l i s in all_honest f && all_reason (if there then 0Z else 1Z) f} =
  let why = if there then 0Z else 1Z in sectors_def there l i s; all_honest_def []; all_reason_def why [];
  if s < i then begin sector_up l Blank; let n = with_sector l Blank in feature_honest there n; put_reason why (feature there n) [] end
  else begin sector_up l (Num i); let n = with_sector l (Num i) in feature_honest there n; sectors_honest there l (i + 1Z) s; put_reason why (feature there n) (sectors there l (i + 1Z) s) end
[@@decreases if s < i then 0Z else s - i + 1Z]
let rec (flags_honest @ total) (there : bool) (l : line list) (v : t) (w : t) (rest : {r : t list | all_honest r && all_reason (if there then 0Z else 1Z) r}) :
    {u : unit | let f = flags there l v w rest in all_honest f && all_reason (if there then 0Z else 1Z) f} =
  let why = if there then 0Z else 1Z in flags_def there l v w rest;
  if w < v then () else begin
    let n = with_key l v in key_up l v; one_if_def (1Z <= n); feature_honest there n; feature_honest there (one_if (1Z <= n)); flags_honest there l (v + 1Z) w rest; let more = flags there l (v + 1Z) w rest in
    put_reason why (feature there n) more; put_reason why (feature there (one_if (1Z <= n))) (put (feature there n) more) end
[@@decreases if w < v then 0Z else w - v + 1Z]
let (features_honest @ total) (w : t) (s : t) (layer : layer) : {u : unit | let f = features w s layer in all_honest f && all_reason (if is_there layer then 0Z else 1Z) f} =
  features_def w s layer; let l = (match layer with Absent -> [] | Lines l -> full l) in let there = is_there layer in sectors_honest there (inside w l) 1Z s; flags_honest there l 1Z w (sectors there (inside w l) 1Z s)

(* {1 Section 5} *)

(* A quotient is not below what its dividend is not below. *)
let (nearest_over @ total) (a : t) (b : {b : t | 0Z < b}) (low : {k : t | k * b <= a}) : {u : unit | low <= nearest a b} =
  nearest_is a b; Plain.is_nearest_def a b (nearest a b); let r = nearest a b in if r < low then (let _ : {u : unit | r * b <= (low - 1Z) * b} = (let _ : {u : unit | 0Z <= (low - 1Z - r) * b} = () in ()) in ()) else ()
(* Why there is no height against the tehsil. *)
let[@def] why_relief (x : spot) : t = if x.hi.why <> 0Z then x.hi.why else if x.lo.why <> 0Z then x.lo.why else if num x.hi < num x.lo then 5Z else 0Z
let[@def] why_relative (mean : t) (x : spot) : t = if x.mean.why <> 0Z then x.mean.why else mean
(* The reasons of the two figures of each watershed, in turn. *)
let[@def] rec pairs_reason (mean : t) (l : spot list) (a : t list) : bool =
  match l, a with [], [] -> true | x :: l, _ :: r :: _ :: s :: a -> r = why_relief x && s = why_relative mean x && pairs_reason mean l a | _ -> false
let rec (heights_honest @ total) (l : word list) (s : {s : section_5 | Height_laws.fits l s}) (v : t) :
    {u : unit | let all = Height_laws.all_spots s in let why = why_mean s.gaps s.weigh all in let x = spots s.heights s.areas v s.w in let f = heights_of why (weighed s.weigh all) (weights s.weigh all) x in all_honest f && pairs_reason why x f} =
  let all = Height_laws.all_spots s in let why = why_mean s.gaps s.weigh all in let b = weighed s.weigh all in let d = weights s.weigh all in let x = spots s.heights s.areas v s.w in let f = heights_of why b d x in
  spots_def s.heights s.areas v s.w; heights_of_def why b d x; all_honest_def []; pairs_reason_def why x f;
  if s.w < v then () else begin
    let y = spot s.heights s.areas v in let rest = heights_of why b d (spots s.heights s.areas (v + 1Z) s.w) in heights_honest l s (v + 1Z);
    Height_laws.spot_told l s v; Height_laws.mean_told l s; Height_laws.all_spots_def s; Height_laws.sums_told l s 1Z s.w;
    let c = [ y.hi; y.lo ] in first_missing_def c; first_missing_def [ y.lo ]; first_missing_def []; relief_def y; let ok = num y.lo <= num y.hi in let rise = num y.hi - num y.lo in figure_if_def c ok rise; why_relief_def y;
    unless_honest (why_relief y) rise; unless_is (why_relief y) rise;
    relative_def why b d y; why_relative_def why y; let p = num y.mean * d - b in let r = why_relative why y in
    (if r = 0Z then begin Height_laws.times_between (num y.mean) d; nearest_over p d (-11_000_000Z) end else ()); unless_honest r (nearest p d);
    put_honest (relative why b d y) rest; put_honest (relief y) (put (relative why b d y) rest); put_def (relative why b d y) rest; put_def (relief y) (put (relative why b d y) rest) end
[@@decreases if s.w < v then 0Z else s.w - v + 1Z]
let (tehsil_honest @ total) (l : word list) (s : {s : section_5 | Height_laws.fits l s}) :
    {u : unit | let x = spots s.heights s.areas 1Z s.w in let a = relief_and_height s.gaps s.weigh x in
      says_missing 5Z a && (match a with _ :: r :: _ :: _ :: more -> r = why_mean s.gaps s.weigh x && pairs_reason r x more | _ -> false)} =
  let x = spots s.heights s.areas 1Z s.w in Height_laws.all_spots_def s; let a = relief_and_height s.gaps s.weigh x in relief_and_height_def s.gaps s.weigh x; let r = whys s.weigh x in let b = weighed s.weigh x in let d = weights s.weigh x in
  let why = why_mean s.gaps s.weigh x in let f = unless why (nearest b d) in Height_laws.mean_told l s; Height_laws.sums_told l s 1Z s.w; (if why = 0Z then nearest_over b d (-1_000_000Z) else ()); unless_honest why (nearest b d);
  counted_def f (knowns r) (length r) (heights_of why b d x); says_missing_def 5Z a; heights_honest l s 1Z; honest_def f; all_honest_def [ f.v; f.reason ]; all_honest_def []
(* The mean of the tehsil: the places first, in the order of [gaps], then a divisor of 0. *)
let (mean_reason @ total) (gaps : t) (weigh : t) (l : {l : spot list | match l with [] -> false | _ -> true}) :
    {u : unit | why_mean gaps weigh l = (let r = whys weigh l in let nothing = if weights weigh l = 0Z then 5Z else 0Z in if gaps = 1Z && 1Z <= knowns r then nothing else if first_reason r <> 0Z then first_reason r else nothing)} =
  let r = whys weigh l in why_mean_def gaps weigh l; gap_reason_def gaps r; whys_def weigh l; length_def r; (match r with [] -> () | _ :: more -> Village_laws.length_up more); knowns_told r

(* {1 Section 6} *)

let[@def] rec gone_in (l : pair list) : bool = match l with [] -> true | p :: rest -> p.gp = m () && gone_in rest
let[@def] rec known_in (l : pair list) : bool = match l with [] -> true | p :: rest -> 1Z <= p.gp && known_in rest
let[@def] row_honest (r : row) : bool = agree (r.at.gp = m ()) (r.kind = 3Z)
let[@def] rec rows_honest (l : row list) : bool = match l with [] -> true | r :: rest -> row_honest r && rows_honest rest
let rec (left_honest @ total) (covered : t list) (ours : t list) : {u : unit | gone_in (left_out covered ours)} = let l = left_out covered ours in left_out_def covered ours; gone_in_def l; match ours with [] -> () | _ :: r -> left_honest covered r
let rec (told_honest @ total) (l : {l : row list | rows_honest l}) : {u : unit | all_rows_honest (told l)} = told_def l; rows_honest_def l; all_rows_honest_def (told l); match l with [] -> () | r :: rest -> row_honest_def r; told_honest rest
let rec (insert_honest @ total) (r : {r : row | row_honest r}) (l : {l : row list | rows_honest l}) : {u : unit | rows_honest (insert r l)} =
  let f = insert r l in insert_def r l; rows_honest_def l; rows_honest_def f; rows_honest_def []; match l with [] -> () | _ :: rest -> insert_honest r rest
let rec (sorted_honest @ total) (l : {l : row list | rows_honest l}) : {u : unit | rows_honest (sorted l)} = sorted_def l; rows_honest_def l; match l with [] -> () | r :: rest -> sorted_honest rest; insert_honest r (sorted rest)
let rec (rows_left @ total) (l : {l : pair list | gone_in l}) : {u : unit | rows_honest (rows 3Z l [])} =
  let f = rows 3Z l [] in rows_def 3Z l []; gone_in_def l; rows_honest_def f; match l with [] -> () | p :: rest -> row_honest_def { kind = 3Z; at = p }; rows_left rest
let rec (rows_known @ total) (kind : {k : t | k <> 3Z}) (l : {l : pair list | known_in l}) (rest : {r : row list | rows_honest r}) : {u : unit | rows_honest (rows kind l rest)} =
  let f = rows kind l rest in rows_def kind l rest; known_in_def l; rows_honest_def f; match l with [] -> () | p :: more -> row_honest_def { kind; at = p }; rows_known kind more rest
let rec (pairs_known @ total) (l : line list) : {u : unit | known_in (pairs l)} = let f = pairs l in pairs_def l; known_in_def f; match l with [] -> () | _ :: r -> pairs_known r
let rec (ours_known @ total) (ours : t list) (l : {l : pair list | known_in l}) : {u : unit | known_in (ours_of ours l)} = let f = ours_of ours l in ours_of_def ours l; known_in_def l; known_in_def f; match l with [] -> () | _ :: r -> ours_known ours r
let rec (added_known @ total) (ours : t list) (gps : t list) (l : {l : pair list | known_in l}) : {u : unit | known_in (added ours gps l)} =
  let f = added ours gps l in added_def ours gps l; known_in_def l; known_in_def f; match l with [] -> () | _ :: r -> added_known ours gps r
let (panchayats_honest @ total) (list : t list) (source : line list) : {u : unit | says_missing 6Z (panchayats list source)} =
  let ours = numbered list in let l = pairs source in let one = ours_of ours l in let all = all_rows ours l in let left = left_out (villages_in one) ours in let more = added ours (gps_in one) l in
  panchayats_def list source; says_missing_def 6Z (panchayats list source); all_rows_def ours l; pairs_known source; ours_known ours l; added_known ours (gps_in one) l; left_honest (villages_in one) ours;
  rows_left left; rows_known 2Z more (rows 3Z left []); rows_known 1Z one (rows 2Z more (rows 3Z left [])); sorted_honest all; told_honest (sorted all)

(* {1 Every section} *)

let[@def] kind_of (q : question) : t = match q with Villages _ -> 3Z | Features _ -> 4Z | Heights _ -> 5Z | Panchayats _ -> 6Z
let (figures_honest @ total) (l : word list) (q : {q : question | read l === Some q && refusal q = 0Z}) : {u : unit | says_missing (kind_of q) (answer q)} =
  Place_laws.read_stands l; kind_of_def q; answer_def q; refusal_def q; says_missing_def (kind_of q) (answer q);
  match q with
  | Villages s -> watersheds_honest s.of_ s.over s.gaps s.lists s.distances s.animals s.people s.asked
  | Features s -> features_honest s.w s.s s.layer
  | Heights s -> Height_laws.fits_def l s; tehsil_honest l s
  | Panchayats s -> panchayats_honest s.ours s.source

(* {1 Laws that build.sh asks for} *)

let (village_reasons @ total) (of_ : t) (layer : layer) (v : t) :
    {u : unit | let c (j : t) = (cell layer v j).why in
      (of_village 1Z of_ layer v).reason = (if c 0Z <> 0Z then c 0Z else if c 1Z <> 0Z then c 1Z else c 2Z) && (of_village 2Z of_ layer v).reason = c 3Z && (of_village 3Z of_ layer v).reason = (if c 0Z <> 0Z then c 0Z else c 1Z) && (of_village 4Z of_ layer v).reason = c 0Z} =
  let a = cell layer v 0Z in let b = cell layer v 1Z in let c = cell layer v 2Z in let d = cell layer v 3Z in
  of_village_def 1Z of_ layer v; of_village_def 2Z of_ layer v; of_village_def 3Z of_ layer v; of_village_def 4Z of_ layer v;
  let p = num a in let q = num b in let r = num c in let x = if of_ = 1Z then smaller (smaller p q) r else larger (larger p q) r in
  figure_def [ a; b; c ] x; figure_def [ d ] (num d); figure_def [ a; b ] (3Z * p + q); figure_def [ a ] p; unless_is (first_missing [ a; b; c ]) x; unless_is (first_missing [ d ]) (num d); unless_is (first_missing [ a; b ]) (3Z * p + q); unless_is (first_missing [ a ]) p;
  first_missing_def [ a; b; c ]; first_missing_def [ b; c ]; first_missing_def [ c ]; first_missing_def [ d ]; first_missing_def [ a; b ]; first_missing_def [ b ]; first_missing_def [ a ]; first_missing_def []
let (some_spots @ total) (s : {s : section_5 | refusal (Heights s) = 0Z}) : {u : unit | match spots s.heights s.areas 1Z s.w with [] -> false | _ -> true} = refusal_def (Heights s); from_to_def 1Z s.w 100_000Z; spots_def s.heights s.areas 1Z s.w
