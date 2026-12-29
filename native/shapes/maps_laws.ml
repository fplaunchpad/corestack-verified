(* The second statement and the definition agree in sections 2 to 4. *)
open Bigint
open Shape_spec
open Map_spec
open Question_spec
open Plain
open Plain_laws
open Plain_maps

let rec (behind_nothing @ total) (l : t list) : {u : unit | behind l [] === l} = behind_def l []; match l with [] -> () | _ :: rest -> behind_nothing rest
let (perhaps_told @ total) (v : t option) (more : t list) : {u : unit | behind (perhaps v) more === maybe_written v more} =
  perhaps_def v; maybe_written_def v more; behind_def (perhaps v) more; match v with None -> behind_def [] more | Some v -> behind_def [ v ] more; behind_def [] more
let rec (behind_told @ total) (l : t list) (more : t list) : {u : unit | behind l more === numbers_written l more && numbers_count l = amount l} = behind_def l more; numbers_written_def l more; numbers_count_def l; amount_def l; match l with [] -> () | _ :: rest -> behind_told rest more
let (counted_told @ total) (l : t list) (more : t list) : {u : unit | behind (counted l) more === list_written l more} = counted_def l; behind_def (amount l :: l) more; list_written_def l more; behind_told l more

let rec (points_agree @ total) (fill : fill) (o : outline) (l : corner list) : {u : unit | points_in fill o l === points_there fill o l} =
  points_in_def fill o l; points_there_def fill o l; match l with [] -> () | c :: rest -> there_told fill o c.x c.y; bit_def (is_filled fill o c.x c.y); yes_def (is_there fill o c.x c.y); points_agree fill o rest
let (repair_agrees @ total) (fill : fill) (kx : t) (ky : t) (o : outline) (l : corner list) : {u : unit | repaired fill kx ky o l === repair_told fill kx ky o l} =
  repaired_def fill kx ky o l; repair_told_def fill kx ky o l; points_agree fill o l; area_of_def fill None kx ky o; area_of_def Odd (Some fill) kx ky o; area_of_def fill (Some Odd) kx ky o;
  square_cm_def kx ky fill None o; square_cm_def kx ky Odd (Some fill) o; square_cm_def kx ky fill (Some Odd) o; let same = Cell_spec.all_alike (Cell_spec.cells_of o) in bit_def same; yes_def same;
  let p = points_there fill o l in let a = square_cm kx ky fill None o in let b = square_cm kx ky Odd (Some fill) o in let c = square_cm kx ky fill (Some Odd) o in let d = yes same in
  behind_def [ a; b; c; d ] p; behind_def [ b; c; d ] p; behind_def [ c; d ] p; behind_def [ d ] p; behind_def [] p

let rec (column_told @ total) (l : shape list) : {u : unit | some_stored l === has_column l} = some_stored_def l; has_column_def l; match l with [] -> () | s :: rest -> is_measured_def s; column_told rest
let (verdict_told @ total) (source : source) (limit : t) (all : shape list) (s : shape) : {u : unit | let v = judged source (some_stored all) limit s in v.reason = why_out source limit all s && v.area === area_given source all s} =
  judged_def source (some_stored all) limit s; why_out_def source limit all s; area_given_def source all s; measure_def source all s; is_measured_def s; column_told all
let rec (left_told @ total) (source : source) (limit : t) (all : shape list) (i : t) (l : shape list) : {u : unit | remaining i (judged_all source (some_stored all) limit l) === numbers_left source limit all i l} =
  let v = judged_all source (some_stored all) limit l in judged_all_def source (some_stored all) limit l; remaining_def i v; numbers_left_def source limit all i l; match l with [] -> () | s :: rest -> verdict_told source limit all s; left_told source limit all (i + 1Z) rest
let rec (verdicts_told @ total) (source : source) (limit : t) (all : shape list) (l : shape list) : {u : unit | verdicts_written (judged_all source (some_stored all) limit l) === each_told source limit all l} =
  let v = judged_all source (some_stored all) limit l in judged_all_def source (some_stored all) limit l; verdicts_written_def v; each_told_def source limit all l;
  match l with [] -> () | s :: rest -> verdict_told source limit all s; verdicts_told source limit all rest; perhaps_told (area_given source all s) (each_told source limit all rest)
let (remain_agrees @ total) (source : source) (limit : t) (l : shape list) : {u : unit | (let v = judged_all source (some_stored l) limit l in list_written (remaining 1Z v) (verdicts_written v)) === remain_told source limit l} =
  remain_told_def source limit l; left_told source limit l 1Z l; verdicts_told source limit l l; counted_told (numbers_left source limit l 1Z l) (each_told source limit l l)

let rec (near_agrees @ total) (b : body) (l : edge list) (x : t) (y : t) : {u : unit | one_near b.kx b.ky b.grow 2Z l x y === some_near b l x y} = one_near_def b.kx b.ky b.grow 2Z l x y; some_near_def b l x y; match l with [] -> () | _ :: rest -> near_agrees b rest x y
let rec (enters_agrees @ total) (l : edge list) (q : box) : {u : unit | one_enters l q === some_enters l q} = one_enters_def l q; some_enters_def l q; match l with [] -> () | _ :: rest -> enters_agrees rest q
let (takes_agrees @ total) (b : body) (o : outline) (m : map) (r : t) (c : t) : {u : unit | takes b o m r c === is_taken b o (square_of m r c)} =
  let q = square_of m r c in takes_def b o m r c; is_taken_def b o q; square_of_def m r c; margin_def b; let x = q.west + q.east in let y = q.south + q.north in
  let _ : {u : unit | x = 2Z * m.x0 + (2Z * c + 1Z) * m.dx && y = 2Z * m.y0 - (2Z * r + 1Z) * m.dy && q.east = m.x0 + (c + 1Z) * m.dx && q.south = m.y0 - (r + 1Z) * m.dy} = () in
  odd_told (outline_times 2Z o) x y; near_agrees b (all_edges o) x y; enters_agrees (all_edges o) q
let[@def transparent] summed (l : t option list) (f : found) : bool @ ghost = ghost_ (f.best === greatest (known_ones l) && f.taken = amount l && f.known = amount (known_ones l))
let rec (above_told @ total) (l : t list) (v : t) : {u : unit | no_more_than v l === (match greatest l with None -> true | Some w -> w <= v) && (match l, greatest l with [], None -> true | _ :: _, Some _ -> true | _ -> false)} =
  no_more_than_def v l; greatest_def l; match l with [] -> () | w :: rest -> above_told rest v; above_told rest w
let (one_more @ total) (v : t option) (l : t option list) (f : {f : found | summed l f}) : {u : unit | summed (v :: l) (with_pixel true v f)} =
  with_pixel_def true v f; known_ones_def (v :: l); amount_def (v :: l); largest_of_def v f.best; match v with None -> () | Some w -> let k = known_ones l in greatest_def (w :: k); amount_def (w :: k); above_told k w
let rec (row_agrees @ total) (b : body) (o : outline) (m : map) (r : t) (c : t) (l : t option list) (more : t option list) (f : {f : found | summed more f}) : {u : unit | summed (taken_in_row b o m r c l more) (row_found b o m r c l f)} =
  taken_in_row_def b o m r c l more; row_found_def b o m r c l f;
  match l with [] -> () | v :: rest -> let k = taken_in_row b o m r (c + 1Z) rest more in let g = row_found b o m r (c + 1Z) rest f in row_agrees b o m r (c + 1Z) rest more f; takes_agrees b o m r c; with_pixel_def (takes b o m r c) v g; one_more v k g
let rec (rows_agree @ total) (b : body) (o : outline) (m : map) (r : t) (l : t option list list) : {u : unit | summed (taken_values b o m r l) (rows_found b o m r l)} =
  taken_values_def b o m r l; rows_found_def b o m r l; known_ones_def []; greatest_def []; amount_def (known_ones []); amount_def (taken_values b o m r []);
  match l with [] -> () | row :: rest -> rows_agree b o m (r + 1Z) rest; row_agrees b o m r 0Z row (taken_values b o m (r + 1Z) rest) (rows_found b o m (r + 1Z) rest)
let (map_agrees @ total) (b : body) (o : outline) (m : map) (more : t list) : {u : unit | found_written (map_found b o m) more === behind (map_told b o m) more} =
  let f = map_found b o m in map_found_def b o m; rows_agree b o m 0Z m.rows; map_told_def b o m; found_written_def f more; let last = [ f.taken; f.known ] in
  perhaps_told f.best last; perhaps_told f.best (f.taken :: f.known :: more); perhaps_def f.best; behind_def last more; behind_def [ f.known ] more; behind_def [] more;
  behind_def (perhaps f.best) last; behind_def (map_told b o m) more; maybe_written_def f.best last; maybe_written_def f.best (f.taken :: f.known :: more);
  match f.best with None -> () | Some v -> behind_def (v :: last) more
let (pixels_agree @ total) (b : body) (m : map) (n : map) (o : outline) : {u : unit | found_written (map_found b o m) (found_written (map_found b o n) []) === pixels_told b m n o} =
  pixels_told_def b m n o; map_agrees b o n []; behind_nothing (map_told b o n); map_agrees b o m (map_told b o n)
