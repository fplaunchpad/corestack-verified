(* Section 2, one way to treat what is missing, as laws about each figure of the definition.

   [honest]: the value is M exactly when there is a reason, so a missing figure is never a number, and a number never stands for a missing one. It is proved for
   every figure of the sections 3, 4, 6, 7 and 8 from layers in the ranges of section 9.
   [rests_on]: a figure that names a missing cell is missing, with the reason of the first missing one in the order in which it names them.

   Figures that keep to both: the values of section 3, the sums of section 4 after a blank with [quiet] became 0, x times p of a place in section 6. These depart,
   as the rule says, and what they do is a law of its own: coverage in section 3, lists with gaps in the sections 6 and 8, and area and flags in section 7. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec

let[@def] honest (f : figure) : bool @ ghost = ghost_ ((f.v = m ()) === (f.why <> 0Z))
let[@def] rests_on (cells : figure list) (f : figure) : bool @ ghost = ghost_ (let why = first_missing cells in honest f && f.why = why)
let (missing_honest @ total) (why : {w : t | w <> 0Z}) : {u : unit | honest (missing why)} = missing_def why; honest_def (missing why)
let (known_honest @ total) (v : {v : t | v <> m ()}) : {u : unit | honest (known v)} = known_def v; honest_def (known v)

(* {1 Cells and reasons} *)

let (cell_honest @ total) (layer : layer) (key : t) (j : t) : {u : unit | let c = cell layer key j in honest c && (c.why = 0Z || c.why = 1Z || c.why = 2Z || c.why = 3Z || c.why = 4Z || c.why = 7Z)} =
  cell_def layer key j; missing_def 1Z; missing_def 7Z; missing_def 2Z; missing_def 3Z; missing_def 4Z; honest_def (cell layer key j);
  match layer with Absent -> () | Lines l -> (match found key j l with [] -> () | v :: _ -> known_def v)
let rec (found_line @ total) (key : t) (j : t) (l : line list) : {u : unit | has_line key l === not (found key j l === [])} = found_def key j l; has_line_def key l; match l with [] -> () | _ :: r -> found_line key j r
(* A number is matched when it has a line, also when the lines differ, and a number that is not has the reason of its state in each cell. *)
let (state_first @ total) (layer : layer) (key : t) (j : t) : {u : unit | let s = state layer key in let c = cell layer key j in if s = 0Z then c.why = 0Z || c.why = 3Z || c.why = 4Z else c.why = s && c.v = m ()} =
  state_def layer key; cell_def layer key j; missing_def 1Z; missing_def 7Z; missing_def 2Z; missing_def 3Z; missing_def 4Z; match layer with Absent -> () | Lines l -> found_line key j l; (match found key j l with [] -> () | v :: _ -> known_def v)

(* The first [i] figures are known. *)
let[@def] rec known_before (l : figure list) (i : t) : bool = i <= 0Z || (match l with [] -> true | c :: r -> c.why = 0Z && known_before r (i - 1Z))
let rec (count_up @ total) (l : figure list) : {u : unit | 0Z <= count l} = count_def l; match l with [] -> () | _ :: r -> count_up r
(* When a reason is found, it is that of some figure, and all before that one are known. *)
let rec (first_told @ total) (l : figure list) : {i : t | 0Z <= i && known_before l i && (if first_missing l = 0Z then i = count l else i < count l && (at l i).why = first_missing l)} =
  ghost_ (first_missing_def l; count_def l; at_def l 0Z; known_before_def l 0Z);
  match l with
  | [] -> 0Z
  | c :: r -> ghost_ (count_up r); if c.why <> 0Z then 0Z else begin let i = first_told r in ghost_ (at_def l (i + 1Z); known_before_def l (i + 1Z)); i + 1Z end

(* {1 A known cell is in its range} *)

let rec (field_right @ total) (kind : t) (which : t) (i : t) (f : {f : t list | fields_right kind which i f}) (j : {j : t | 0Z <= j && j < length f}) : {u : unit | fits (field_span kind which (i + j)) (field f j)} =
  fields_right_def kind which i f; length_def f; field_def f j; match f with [] -> () | _ :: r -> if j = 0Z then () else field_right kind which (i + 1Z) r (j - 1Z)
let rec (found_right @ total) (kind : t) (which : t) (n : t) (xs : {xs : line list | lines_right kind which xs && all_with n xs}) (key : t) (j : {j : t | 0Z <= j && j < n}) (w : t) : {u : unit | not (is_in w (found key j xs)) || fits (field_span kind which j) w} =
  lines_right_def kind which xs; all_with_def n xs; found_def key j xs; is_in_def w (found key j xs); match xs with [] -> () | x :: r -> field_right kind which 0Z x.fields j; found_right kind which n r key j w
(* The layer is in its ranges, and each line has [n] fields. *)
let[@def] is_fine (kind : t) (which : t) (n : t) (layer : layer) : bool = lines_right kind which (lines_in layer) && all_with n (lines_in layer)
let (cell_right @ total) (kind : t) (which : t) (n : t) (layer : {x : layer | is_fine kind which n x}) (key : t) (j : {j : t | 0Z <= j && j < n}) : {u : unit | let c = cell layer key j in c.why <> 0Z || fits (field_span kind which j) c.v} =
  is_fine_def kind which n layer; lines_in_def layer; cell_def layer key j; missing_def 1Z; missing_def 7Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match layer with Absent -> () | Lines xs -> (match found key j xs with [] -> () | v :: r -> found_right kind which n xs key j v; is_in_def v (v :: r); known_def v)

(* {1 Numbers that are not below 0} *)

let[@def] is_up (c : figure) : bool = c.why <> 0Z || 0Z <= c.v
let[@def] rec all_up (l : figure list) : bool = match l with [] -> true | c :: r -> is_up c && all_up r
let rec (sum_up @ total) (l : {l : figure list | all_up l}) : {u : unit | 0Z <= known_sum l && 0Z <= knowns l} = all_up_def l; known_sum_def l; knowns_def l; match l with [] -> () | c :: r -> is_up_def c; one_if_def (c.why = 0Z); sum_up r
let rec (knowns_up @ total) (l : figure list) : {u : unit | 0Z <= knowns l && knowns l <= count l && (knowns l = count l) === (first_missing l = 0Z)} =
  knowns_def l; count_def l; first_missing_def l; match l with [] -> () | c :: r -> one_if_def (c.why = 0Z); knowns_up r
let (nearest_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z <= nearest a b} = nearest_def a b
let rec (row_up @ total) (kind : {k : t | k = 4Z || k = 6Z}) (n : {n : t | n = (if kind = 4Z then 10Z else 4Z)}) (layer : {x : layer | is_fine kind 2Z n x}) (key : t) (j : {j : t | 0Z <= j}) : {u : unit | all_up (row layer key j n)} =
  row_def layer key j n; all_up_def (row layer key j n);
  if j < n then begin
    let c = cell layer key j in cell_right kind 2Z n layer key j; is_up_def c; field_span_def kind 2Z j; let s = field_span kind 2Z j in fits_def s c.v; from_to_def 0Z c.v 10_000_000Z; from_to_def 0Z c.v 1_000_000Z; from_to_def 0Z c.v 100_000_000Z; from_to_def 1Z c.v 3Z;
    cell_honest layer key j; honest_def c; row_up kind n layer key (j + 1Z) end else ()
[@@decreases if j < n then n - j else 0Z]
let rec (at_up @ total) (l : {l : figure list | all_up l}) (j : t) : {u : unit | is_up (at l j)} = all_up_def l; at_def l j; missing_def 4Z; is_up_def (missing 4Z); match l with [] -> () | _ :: r -> if j <= 0Z then () else at_up r (j - 1Z)

(* {1 Section 3} *)

(* Coverage departs: without records it is missing with reason 1, also when there is no row, and with records and no row there is no answer. *)
let (coverage_departs @ total) (there : bool) (part : {p : t | 0Z <= p}) (whole : {w : t | 0Z <= w}) : {u : unit | let f = coverage there part whole in honest f && f.why = (if not there then 1Z else if whole = 0Z then 5Z else 0Z)} =
  coverage_def there part whole; missing_honest 1Z; missing_honest 5Z; missing_def 1Z; missing_def 5Z; if there && whole <> 0Z then begin nearest_up (1_000_000Z * part) whole; let v = nearest (1_000_000Z * part) whole in known_honest v; known_def v end else ()

(* {1 Section 4} *)

(* With [quiet] a blank is 0, and no other missing count is: without a layer, without a line, and where lines differ it stays missing. *)
let (quiet_departs @ total) (quiet : t) (c : figure) : {u : unit | let d = hush quiet c in if quiet = 1Z && c.why = 4Z then d.v = 0Z && d.why = 0Z else d === c} = hush_def quiet c; known_def 0Z
let rec (hushed_up @ total) (quiet : t) (l : {l : figure list | all_up l}) : {u : unit | all_up (hushed quiet l)} = all_up_def l; hushed_def quiet l; all_up_def (hushed quiet l); match l with [] -> () | c :: r -> hush_def quiet c; known_def 0Z; is_up_def c; is_up_def (hush quiet c); hushed_up quiet r
let rec (part_up @ total) (l : {l : figure list | all_up l}) (j : t) (n : t) : {u : unit | all_up (part l j n)} = part_def l j n; all_up_def (part l j n); if j < n then begin at_up l j; part_up l (j + 1Z) n end else ()
[@@decreases if j < n then n - j else 0Z]
(* The sum of the counts from [j] up to and without [n]. *)
let (herd_keeps @ total) (quiet : t) (counts : {x : layer | is_fine 4Z 2Z 10Z x}) (village : t) (j : t) (n : t) : {u : unit | let l = part (hushed quiet (look counts 10Z village).cells) j n in rests_on l (total l)} =
  look_def counts 10Z village; row_up 4Z 10Z counts village 0Z; let c = row counts village 0Z 10Z in hushed_up quiet c; part_up (hushed quiet c) j n; let l = part (hushed quiet c) j n in
  sum_up l; total_def l; let why = first_missing l in rests_on_def l (total l); if why <> 0Z then begin missing_def why; missing_honest why end else begin known_def (known_sum l); known_honest (known_sum l) end

(* {1 Lists with gaps, sections 6 and 8} *)

(* Without a place there is no answer. With strict a missing place makes the figure missing, with the reason of the first. With skip it does only when none is
   known. *)
let (gaps_depart @ total) (gaps : t) (l : figure list) : {u : unit | let why = gap_reason gaps l in if count l = 0Z then why = 5Z else if gaps = 1Z && 1Z <= knowns l then why = 0Z else why = first_missing l && (gaps <> 1Z || why <> 0Z)} =
  gap_reason_def gaps l; knowns_up l
let rec (column_up @ total) (records : {x : layer | is_fine 6Z 2Z 4Z x}) (keys : t list) (j : t) : {u : unit | let l = looks records 4Z keys in all_up (column j l) && all_up (products l) && 0Z <= weights l} =
  let l = looks records 4Z keys in looks_def records 4Z keys; column_def j l; products_def l; weights_def l; all_up_def (column j l); all_up_def (products l);
  match keys with
  | [] -> ()
  | key :: r ->
    look_def records 4Z key; row_up 6Z 4Z records key 0Z; let c = (look records 4Z key).cells in at_up c j; at_up c 1Z; at_up c 2Z; let x = at c 1Z in let p = at c 2Z in is_up_def x; is_up_def p; product_def x p; missing_def x.why; missing_def p.why; known_def (x.v * p.v); is_up_def (product x p);
    let _ : {u : unit | x.why <> 0Z || p.why <> 0Z || 0Z <= x.v * p.v} = () in column_up records r j
(* x times p of a place rests on the two. *)
let (product_keeps @ total) (x : {x : figure | honest x && is_up x}) (p : {p : figure | honest p && is_up p}) : {u : unit | rests_on [ x; p ] (product x p)} =
  honest_def x; honest_def p; is_up_def x; is_up_def p; product_def x p; first_missing_def [ x; p ]; first_missing_def [ p ]; first_missing_def []; missing_def x.why; missing_def p.why; known_def (x.v * p.v); rests_on_def [ x; p ] (product x p); honest_def (product x p);
  let _ : {u : unit | x.why <> 0Z || p.why <> 0Z || 0Z <= x.v * p.v} = () in ()
(* The animals of a group, and the mean: when no person lives where both are known there is no answer. *)
let (group_departs @ total) (gaps : t) (weigh : t) (records : {x : layer | is_fine 6Z 2Z 4Z x}) (keys : t list) :
    {u : unit | let l = looks records 4Z keys in let a = column 0Z l in let x = if weigh = 1Z then products l else column 1Z l in let f = over (gap_reason gaps a) (known_sum a) in let g = mean gaps weigh l in
      honest f && f.why = gap_reason gaps a && honest g && g.why = (if gap_reason gaps x <> 0Z then gap_reason gaps x else if weigh = 1Z && weights l = 0Z then 5Z else 0Z)} =
  let l = looks records 4Z keys in let a = column 0Z l in let x = if weigh = 1Z then products l else column 1Z l in let w = gap_reason gaps a in let why = gap_reason gaps x in let f = over w (known_sum a) in let g = mean gaps weigh l in
  column_up records keys 0Z; column_up records keys 1Z; sum_up a; sum_up x; over_def w (known_sum a); mean_def gaps weigh l; missing_def w; missing_def why; missing_def 5Z; known_def (known_sum a); honest_def f; honest_def g; gaps_depart gaps x;
  let d = if weigh = 1Z then weights l else knowns x in knowns_up x; if why = 0Z && 0Z < d then begin nearest_up (known_sum x) d; known_def (nearest (known_sum x) d) end else ()

(* {1 Section 7} *)

(* The area is one of the two, and a flag looks at the area first, then at the limit, and at the label last: at or below the limit the label does not count. *)
let (area_departs @ total) (from : {f : t | 0Z <= f && f <= 3Z}) (column : bool) (s : shed) :
    {u : unit | area from column s === (if from = 0Z || (from = 2Z && s.own.why = 0Z) || (from = 3Z && column) then s.own else s.shape)} = area_def from column s
let (flag_departs @ total) (least : t) (area : {a : figure | honest a}) (label : {b : figure | honest b}) (yes : bool) :
    {u : unit | let f = flag least area label yes in honest f && f.why = (if area.why <> 0Z then area.why else if area.v <= least then 0Z else label.why) && (f.why <> 0Z || f.v = (if area.v > least && yes then 1Z else 0Z))} =
  let f = flag least area label yes in flag_def least area label yes; honest_def area; honest_def label; missing_def area.why; missing_def label.why; known_def 0Z; one_if_def yes; known_def (one_if yes); honest_def f

(* {1 Section 8} *)

let rec (heights_in @ total) (xs : {xs : line list | lines_right 8Z 1Z xs}) :
    {u : unit | let l = pixels xs in let a = lowest l in let b = highest l in let k = knowns l in 0Z <= k && - (100_000Z * k) <= known_sum l && (k = 0Z || (from_to (-100_000Z) a 1_000_000Z && from_to (-100_000Z) b 1_000_000Z)) && (k <> 0Z || (a = m () && b = m ()))} =
  let l = pixels xs in lines_right_def 8Z 1Z xs; pixels_def xs; lowest_def l; highest_def l; knowns_def l; known_sum_def l;
  match xs with
  | [] -> ()
  | x :: r ->
    heights_in r; pixel_def x.key; missing_def 4Z; known_def x.key; one_if_def ((pixel x.key).why = 0Z); key_span_def 8Z 1Z; let s = key_span 8Z 1Z in fits_def s x.key; from_to_def (-100_000Z) x.key 1_000_000Z;
    let p = pixels r in from_to_def (-100_000Z) (lowest p) 1_000_000Z; from_to_def (-100_000Z) (highest p) 1_000_000Z; from_to_def (-100_000Z) (lowest l) 1_000_000Z; from_to_def (-100_000Z) (highest l) 1_000_000Z
let (nearest_from @ total) (a : t) (b : {b : t | 0Z < b}) (c : {c : t | - (c * b) <= a}) : {u : unit | - c <= nearest a b} =
  let r = nearest a b in Cell_laws.nearest_is a b; Plain.is_nearest_def a b r; if r < - c then begin let _ : {u : unit | (r + c + 1Z) * b <= 0Z && (r + c + 1Z) * b = r * b + c * b + b} = () in () end else ()
let[@def] is_height (why : t) (f : figure) : bool @ ghost = ghost_ (honest f && f.why = why)
let (relief_departs @ total) (gaps : t) (xs : {xs : line list | lines_right 8Z 1Z xs}) :
    {u : unit | let l = pixels xs in let why = gap_reason gaps l in is_height why (over why (10Z * lowest l)) && is_height why (over why (10Z * highest l)) && is_height why (if why <> 0Z then missing why else known (nearest (10Z * known_sum l) (knowns l)))} =
  let l = pixels xs in let why = gap_reason gaps l in let a = 10Z * lowest l in let b = 10Z * highest l in let k = knowns l in let v = nearest (10Z * known_sum l) k in
  heights_in xs; gaps_depart gaps l; knowns_up l; over_def why a; over_def why b; missing_def why; known_def a; known_def b; known_def v; from_to_def (-100_000Z) (lowest l) 1_000_000Z; from_to_def (-100_000Z) (highest l) 1_000_000Z;
  (if why = 0Z then nearest_from (10Z * known_sum l) k 1_000_000Z else ());
  is_height_def why (over why a); is_height_def why (over why b); honest_def (over why a); honest_def (over why b); let f = if why <> 0Z then missing why else known v in is_height_def why f; honest_def f
