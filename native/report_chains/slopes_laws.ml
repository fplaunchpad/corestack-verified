(* Section 2: the answer of slopes_spec.ml is right by slopes_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Steps_spec
open Slopes_spec
open Plain
open Grid_plain
open Slopes_plain
open Place_laws
open Rows_laws
open Grid_laws
open Steps_laws

(* {1 One use of the land}  The cells [c] are its shares in the [n] watersheds from place [p] on. *)

let[@def] rec are_uses (l : word list) (side : t) (k : t) (p : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (
  match c with [] -> n <= 0Z | x :: more -> 1Z <= n && x === over (use_gap l p side k) (use_share l p side k) && are_uses l side k (p + 34Z) (n - 1Z) more)
let (share_is @ total) (l : word list) (q : t) (c : {c : cell | is_at l q c}) : {u : unit | let d = read_as (number_at l 5Z) c in d === over (share_gap l q) (share_at l q) && d.why = share_gap l q && num d = share_at l q} =
  is_at_def l q c; num_is l q c; let absent = number_at l 5Z in read_as_def absent c; share_gap_def l q; share_at_def l q; let g = share_gap l q in over_def g (share_at l q); missing_def g; known_def (share_at l q); known_def 0Z; num_def c; num_def (known 0Z)
let rec (shares_are @ total) (l : word list) (side : t) (k : {k : t | k <> 4Z}) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | in_column l (p + 4Z + 2Z * k + 14Z * side) 34Z n c}) :
    {u : unit | are_uses l side k p n (all_read (number_at l 5Z) c)} =
  in_column_def l (p + 4Z + 2Z * k + 14Z * side) 34Z n c; all_read_def (number_at l 5Z) c; are_uses_def l side k p n (all_read (number_at l 5Z) c);
  match c with [] -> () | x :: more -> share_is l (p + 4Z + 2Z * k + 14Z * side) x; use_gap_def l p side k; use_share_def l p side k; shares_are l side k (p + 34Z) (n - 1Z) more
[@@decreases n]

(* {1 Farmland} *)

let[@def transparent] single_on (l : word list) (side : t) : t = if side = 0Z then 0Z else number_at l 6Z
let (farm_is @ total) (l : word list) (side : {s : t | s = 0Z || s = 1Z}) (p : t) (c : {c : cell list | in_column l (p + 12Z + 14Z * side) 2Z 4Z c && (number_at l 6Z = 0Z || number_at l 6Z = 1Z)}) :
    {u : unit | whole_of (crops_of (single_on l side) (all_read (number_at l 5Z) c)) === over (use_gap l p side 4Z) (use_share l p side 4Z)} =
  let q = crops_place p side in crops_place_def p side; let absent = number_at l 5Z in let single = single_on l side in
  use_gap_def l p side 4Z; use_share_def l p side 4Z; farm_gap_def l p side; farm_share_def l p side; is_second_in_def l side;
  in_column_def l q 2Z 4Z c; all_read_def absent c;
  match c with
  | [] -> ()
  | c1 :: r1 -> in_column_def l (q + 2Z) 2Z 3Z r1; all_read_def absent r1; share_is l q c1;
    (match r1 with
     | [] -> ()
     | c2 :: r2 -> in_column_def l (q + 4Z) 2Z 2Z r2; all_read_def absent r2; share_is l (q + 2Z) c2;
       (match r2 with
        | [] -> ()
        | c3 :: r3 -> in_column_def l (q + 6Z) 2Z 1Z r3; all_read_def absent r3; share_is l (q + 4Z) c3;
          (match r3 with
           | [] -> ()
           | c4 :: r4 -> in_column_def l (q + 8Z) 2Z 0Z r4; all_read_def absent r4; share_is l (q + 6Z) c4;
             let d1 = read_as absent c1 in let d2 = read_as absent c2 in let d3 = read_as absent c3 in let d4 = read_as absent c4 in
             let all = [ d1; d2; d3; d4 ] in crops_of_def single all;
             let rest = if single = 1Z then [ d3; d4 ] else [ d2; d3; d4 ] in whole_is d1 rest;
             first_missing_def (d1 :: rest); first_missing_def [ d2; d3; d4 ]; first_missing_def [ d3; d4 ]; first_missing_def [ d4 ]; first_missing_def [];
             sum_def (d1 :: rest); sum_def [ d2; d3; d4 ]; sum_def [ d3; d4 ]; sum_def [ d4 ]; sum_def [];
             let g1 = share_gap l q in let g2 = share_gap l (q + 2Z) in let g3 = share_gap l (q + 4Z) in let g4 = share_gap l (q + 6Z) in let g2' = if is_second_in l side then g2 else 0Z in
             or_else_def g3 g4; or_else_def g2' (or_else g3 g4); or_else_def g1 (or_else g2' (or_else g3 g4)))))
let rec (farms_are @ total) (l : {l : word list | number_at l 6Z = 0Z || number_at l 6Z = 1Z}) (side : {s : t | s = 0Z || s = 1Z}) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads l p c && count c = 17Z * n && column_fits 0Z 1_000_000Z 1Z 1Z 16Z 17Z n c}) : {u : unit | are_uses l side 4Z p n (farmland (number_at l 5Z) (single_on l side) (6Z + 7Z * side) n c)} =
  let absent = number_at l 5Z in let single = single_on l side in let first = 6Z + 7Z * side in let f = farmland absent single first n c in farmland_def absent single first n c; are_uses_def l side 4Z p n f; column_fits_def 0Z 1_000_000Z 1Z 1Z 16Z 17Z n c;
  if n = 0Z then () else begin
    inner 0Z 1_000_000Z 1Z 1Z 16Z c (first - 1Z) 4Z first; pick_is l p first 1Z 4Z c 0Z 1_000_000Z; farm_def absent single first c; farm_is l side p (pick first 1Z 4Z c);
    behind_reads l p 17Z c; farms_are l side (p + 34Z) (n - 1Z) (cells_behind 17Z c) end
[@@decreases n]
let rec (farms_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (a : {c : cell list | are_uses l 0Z 4Z p n c}) (b : {c : cell list | are_uses l 1Z 4Z p n c}) : {u : unit | is_written (put_farms a b) (farm_items l p n)} =
  are_uses_def l 0Z 4Z p n a; are_uses_def l 1Z 4Z p n b; put_farms_def a b; farm_items_def l p n; is_written_def [] [];
  match a, b with
  | x :: a, y :: b ->
    farms_put l (p + 34Z) (n - 1Z) a b; use_gap_def l p 0Z 4Z; use_share_def l p 0Z 4Z; use_gap_def l p 1Z 4Z; use_share_def l p 1Z 4Z; let r = put_farms a b in let i = farm_items l (p + 34Z) (n - 1Z) in
    whole_put (farm_gap l p 1Z) (farm_share l p 1Z) y r i; whole_put (farm_gap l p 0Z) (farm_share l p 0Z) x (put y r) (Figure (farm_gap l p 1Z, farm_share l p 1Z, 1Z) :: i)
  | _ -> ()
[@@decreases n]

(* {1 The weights}  The cells [c] are what the [n] watersheds from place [p] on weigh. *)

let[@def] rec are_weights (l : word list) (p : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (match c with [] -> n <= 0Z | x :: more -> 1Z <= n && x === over (weight_gap l p) (weight_at l p) && are_weights l (p + 34Z) (n - 1Z) more)
(* The three cells of a watershed as they stand in the line. *)
let (weight_is @ total) (l : word list) (p : t) (area : {c : cell | is_at l p c}) (plains : {c : cell | is_at l (p + 2Z) c}) (slopes : {c : cell | is_at l (p + 4Z) c}) (rest : cell list) :
    {u : unit | weight_of (number_at l 7Z) (area :: plains :: slopes :: rest) === over (weight_gap l p) (weight_at l p)} =
  let three = [ area; plains; slopes ] in weight_of_def (number_at l 7Z) (area :: plains :: slopes :: rest); is_at_def l p area; is_at_def l (p + 2Z) plains; is_at_def l (p + 4Z) slopes; num_is l p area; num_is l (p + 2Z) plains; num_is l (p + 4Z) slopes;
  first_missing_def three; first_missing_def [ plains; slopes ]; first_missing_def [ slopes ]; first_missing_def []; weight_gap_def l p; weight_at_def l p; or_else_def (why l (p + 2Z)) (why l (p + 4Z)); or_else_def (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)));
  over_def (weight_gap l p) (weight_at l p); missing_def (weight_gap l p); known_def (weight_at l p); num_def area; let g = first_missing three in over_def g (num area * (num plains + num slopes)); missing_def g; known_def (num area * (num plains + num slopes))
let rec (weights_are @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads l p c && count c = 17Z * n && column_fits 0Z 100_000_000_000_000Z 0Z 1Z 1Z 17Z n c && column_fits 0Z 1_000_000Z 1Z 1Z 16Z 17Z n c}) : {u : unit | are_weights l p n (weights_of (number_at l 7Z) n c)} =
  let whole = number_at l 7Z in weights_of_def whole n c; are_weights_def l p n (weights_of whole n c); column_fits_def 0Z 100_000_000_000_000Z 0Z 1Z 1Z 17Z n c; column_fits_def 0Z 1_000_000Z 1Z 1Z 16Z 17Z n c;
  if n = 0Z then () else begin
    inner 0Z 1_000_000Z 1Z 1Z 16Z c 0Z 2Z 1Z; pick_is l p 0Z 1Z 1Z c 0Z 100_000_000_000_000Z; pick_is l p 1Z 1Z 2Z c 0Z 1_000_000Z; let one = pick 0Z 1Z 1Z c in let two = pick 1Z 1Z 2Z c in pick_def 0Z 1Z 1Z c; pick_def 1Z 1Z 2Z c;
    in_column_def l p 2Z 1Z one; in_column_def l (p + 2Z) 2Z 2Z two; cells_behind_def 0Z c; cells_behind_def 1Z c; every_def 1Z 1Z c; count_def c;
    (match c with
     | area :: r ->
       cells_behind_def 0Z r; count_def r; every_def 1Z 2Z r; cells_behind_def 1Z r;
       (match r with
        | plains :: q -> cells_behind_def 0Z q; count_def q; every_def 1Z 1Z q; (match two with _ :: t2 -> in_column_def l (p + 4Z) 2Z 1Z t2 | [] -> ()); (match q with slopes :: rest -> weight_is l p area plains slopes rest | [] -> ())
        | [] -> ())
     | [] -> ());
    behind_reads l p 17Z c; weights_are l (p + 34Z) (n - 1Z) (cells_behind 17Z c) end
[@@decreases n]

(* {1 The means} *)

let rec (uses_sum @ total) (l : word list) (side : t) (k : t) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | are_uses l side k p n c}) (weights : {a : cell list | are_weights l p n a}) :
    {u : unit | let e = beside c weights in used_pairs e = land_used l side k p n && 0Z <= used_pairs e && first_gap_of e = land_lack l side k p n && y_sum e = land_all l side k p n && product_sum e = land_in_use l side k p n && (n = 0Z || (match e with [] -> false | _ :: _ -> true))} =
  let e = beside c weights in beside_def c weights; are_uses_def l side k p n c; are_weights_def l p n weights; used_pairs_def e; first_gap_of_def e; y_sum_def e; product_sum_def e;
  land_used_def l side k p n; land_lack_def l side k p n; land_all_def l side k p n; land_in_use_def l side k p n;
  match c, weights with
  | x :: c, y :: weights ->
    let h = { x; y } in gap_of_def h; let b = weight_gap l p in over_def b (weight_at l p); missing_def b; known_def (weight_at l p); num_def y; use_lack_def l p side k; let g = use_gap l p side k in let v = use_share l p side k in or_else_def g b; over_def g v; missing_def g; known_def v; num_def x;
    let s = use_lack l p side k in one_if_def (s = 0Z); flag_def (s = 0Z); or_else_def s (land_lack l side k (p + 34Z) (n - 1Z)); uses_sum l side k (p + 34Z) (n - 1Z) c weights
  | _ -> ()
[@@decreases n]
let[@def] is_use (l : word list) (side : t) (k : t) (c : cell list) : bool @ ghost = ghost_ (are_uses l side k 8Z (number_at l 2Z) c)
let (mean_put @ total) (l : {l : word list | 1Z <= number_at l 2Z}) (side : t) (k : t) (c : {c : cell list | is_use l side k c}) (weights : {a : cell list | are_weights l 8Z (number_at l 2Z) a}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (rounded 1Z (mean_of (number_at l 4Z) (beside c weights))) r) (use_item l side k :: items)} =
  let n = number_at l 2Z in let gaps = number_at l 4Z in let e = beside c weights in is_use_def l side k c; uses_sum l side k 8Z n c weights; use_item_def l side k; use_reason_def l side k; let m = mean_of gaps e in mean_of_def gaps e; why_pairs_def gaps e; no_answer_if_def (not (0Z < y_sum e)); no_answer_if_def (y_sum e <= 0Z);
  answered_is (why_pairs gaps e) (0Z < y_sum e) (product_sum e) (y_sum e); let all = land_all l side k 8Z n in rounded_put 1Z m (use_reason l side k) (land_in_use l side k 8Z n) all r items
let (used_put @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (side : t) (k : t) (c : {c : cell list | is_use l side k c}) (weights : {a : cell list | are_weights l 8Z (number_at l 2Z) a}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (Some (used_pairs (beside c weights)) :: r) (use_count l side k :: items)} =
  let n = number_at l 2Z in is_use_def l side k c; uses_sum l side k 8Z n c weights; use_count_def l side k; number_put (land_used l side k 8Z n) r items

(* The eight uses in the order of the answer: [c] are their shares. *)
let[@def] rec in_order (l : word list) (side : t) (k : t) (c : cell list list) : bool @ ghost = ghost_ (
  match c with [] -> side = 2Z && k = 1Z | x :: more -> is_use l side k x && (if k = 4Z then in_order l (side + 1Z) 1Z more else in_order l side (k + 1Z) more))
let[@def] rec means_of (l : word list) (side : t) (k : t) (c : cell list list) (rest : item list) : item list = match c with [] -> rest | _ :: more -> use_item l side k :: (if k = 4Z then means_of l (side + 1Z) 1Z more rest else means_of l side (k + 1Z) more rest)
let[@def] rec counts_of (l : word list) (side : t) (k : t) (c : cell list list) (rest : item list) : item list = match c with [] -> rest | _ :: more -> use_count l side k :: (if k = 4Z then counts_of l (side + 1Z) 1Z more rest else counts_of l side (k + 1Z) more rest)
let rec (means_put @ total) (l : {l : word list | 1Z <= number_at l 2Z}) (side : t) (k : t) (c : {c : cell list list | in_order l side k c}) (weights : {a : cell list | are_weights l 8Z (number_at l 2Z) a}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_means (number_at l 4Z) weights c r) (means_of l side k c items)} =
  in_order_def l side k c; put_means_def (number_at l 4Z) weights c r; means_of_def l side k c items;
  match c with
  | [] -> ()
  | x :: more ->
    let side' = if k = 4Z then side + 1Z else side in let k' = if k = 4Z then 1Z else k + 1Z in means_put l side' k' more weights r items; mean_put l side k x weights (put_means (number_at l 4Z) weights more r) (means_of l side' k' more items)
let rec (counts_put @ total) (l : {l : word list | 1Z <= number_at l 2Z}) (side : t) (k : t) (c : {c : cell list list | in_order l side k c}) (weights : {a : cell list | are_weights l 8Z (number_at l 2Z) a}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_used weights c r) (counts_of l side k c items)} =
  in_order_def l side k c; put_used_def weights c r; counts_of_def l side k c items;
  match c with
  | [] -> ()
  | x :: more -> let side' = if k = 4Z then side + 1Z else side in let k' = if k = 4Z then 1Z else k + 1Z in counts_put l side' k' more weights r items; used_put l side k x weights (put_used weights more r) (counts_of l side' k' more items)

(* {1 The answer} *)

let[@def] slopes_ready (l : word list) (c : cell list) : bool @ ghost = ghost_ (let n = number_at l 2Z in
  1Z <= n && (number_at l 6Z = 0Z || number_at l 6Z = 1Z) && reads l 8Z c && count c = 17Z * n && column_fits 0Z 100_000_000_000_000Z 0Z 1Z 1Z 17Z n c && column_fits 0Z 1_000_000Z 1Z 1Z 16Z 17Z n c)
let (share_ready @ total) (l : word list) (c : {c : cell list | slopes_ready l c}) (side : {s : t | s = 0Z || s = 1Z}) (k : {k : t | 1Z <= k && k <= 3Z}) (at : {a : t | a = k + 2Z + 7Z * side}) :
    {u : unit | is_use l side k (share_of (number_at l 5Z) at (number_at l 2Z) c)} =
  slopes_ready_def l c; let n = number_at l 2Z in one_column 0Z 1_000_000Z 1Z 1Z 16Z 17Z n c (at - 1Z) at; whole_column l 8Z at 17Z n c 0Z 1_000_000Z; share_of_def (number_at l 5Z) at n c; let s = share_of (number_at l 5Z) at n c in is_use_def l side k s;
  shares_are l side k 8Z n (pick at 17Z n c)
let (slopes_put @ total) (l : word list) (c : {c : cell list | slopes_ready l c}) : {u : unit | is_written (put_slopes (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 2Z) c) (slopes_items l)} =
  slopes_ready_def l c; let n = number_at l 2Z in let gaps = number_at l 4Z in let absent = number_at l 5Z in let single = number_at l 6Z in let whole = number_at l 7Z in put_slopes_def gaps absent single whole n c; slopes_items_def l;
  let weights = weights_of whole n c in weights_are l 8Z n c; let a = farmland absent 0Z 6Z n c in let b = farmland absent single 13Z n c in farms_are l 0Z 8Z n c; farms_are l 1Z 8Z n c;
  let s1 = share_of absent 3Z n c in let s2 = share_of absent 4Z n c in let s3 = share_of absent 5Z n c in let p1 = share_of absent 10Z n c in let p2 = share_of absent 11Z n c in let p3 = share_of absent 12Z n c in
  share_ready l c 0Z 1Z 3Z; share_ready l c 0Z 2Z 4Z; share_ready l c 0Z 3Z 5Z; share_ready l c 1Z 1Z 10Z; share_ready l c 1Z 2Z 11Z; share_ready l c 1Z 3Z 12Z; is_use_def l 0Z 4Z a; is_use_def l 1Z 4Z b;
  let l8 = [ b ] in let l7 = p3 :: l8 in let l6 = p2 :: l7 in let l5 = p1 :: l6 in let l4 = a :: l5 in let l3 = s3 :: l4 in let l2 = s2 :: l3 in let l1 = s1 :: l2 in
  in_order_def l 2Z 1Z []; in_order_def l 1Z 4Z l8; in_order_def l 1Z 3Z l7; in_order_def l 1Z 2Z l6; in_order_def l 1Z 1Z l5; in_order_def l 0Z 4Z l4; in_order_def l 0Z 3Z l3; in_order_def l 0Z 2Z l2; in_order_def l 0Z 1Z l1;
  let f = farm_items l 8Z n in let r = put_farms a b in farms_put l 8Z n a b; counts_put l 0Z 1Z l1 weights r f; means_put l 0Z 1Z l1 weights (put_used weights l1 r) (counts_of l 0Z 1Z l1 f);
  let open_all (items : item list) : {u : unit | means_of l 0Z 1Z l1 items === (use_item l 0Z 1Z :: use_item l 0Z 2Z :: use_item l 0Z 3Z :: use_item l 0Z 4Z :: use_item l 1Z 1Z :: use_item l 1Z 2Z :: use_item l 1Z 3Z :: use_item l 1Z 4Z :: items)} =
    means_of_def l 2Z 1Z [] items; means_of_def l 1Z 4Z l8 items; means_of_def l 1Z 3Z l7 items; means_of_def l 1Z 2Z l6 items; means_of_def l 1Z 1Z l5 items; means_of_def l 0Z 4Z l4 items; means_of_def l 0Z 3Z l3 items; means_of_def l 0Z 2Z l2 items; means_of_def l 0Z 1Z l1 items in
  counts_of_def l 2Z 1Z [] f; counts_of_def l 1Z 4Z l8 f; counts_of_def l 1Z 3Z l7 f; counts_of_def l 1Z 2Z l6 f; counts_of_def l 1Z 1Z l5 f; counts_of_def l 0Z 4Z l4 f; counts_of_def l 0Z 3Z l3 f; counts_of_def l 0Z 2Z l2 f; counts_of_def l 0Z 1Z l1 f;
  open_all (counts_of l 0Z 1Z l1 f)

let (slopes_told @ total) (l : word list) : {u : unit | let a = slopes_reply l in settled (grid_question l 8Z 17Z 0Z) (slopes_argument l) (once_size l) (slopes_range l) (slopes_says l a) a} =
  let a = slopes_reply l in settled_def (grid_question l 8Z 17Z 0Z) (slopes_argument l) (once_size l) (slopes_range l) (slopes_says l a) a;
  slopes_reply_def l; grid_question_def l 8Z 17Z 0Z; slopes_argument_def l; once_size_def l; slopes_range_def l; slopes_says_def l a; answer_is a; watershed_size_def l 17Z 0Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 8Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 17Z 0Z w y rest; has_no_years_def w y; outside_def 1Z w 100_000Z;
    argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1Z; argument_is l 7Z 0Z 1Z;
    if grid_question l 8Z 17Z 0Z && not (slopes_argument l) && not (once_size l) then begin
      let cells = cells_of rest in let high = 100_000_000_000_000Z in reads_all l 8Z (17Z * w); is_area_def 0Z 1Z 1Z 17Z w cells; bad_areas_def l 8Z 2Z 1Z 34Z;
      column_is l 8Z 0Z 1Z 1Z 17Z w cells 0Z high; column_is l 8Z 1Z 1Z 16Z 17Z w cells 0Z 1_000_000Z;
      if slopes_range l then () else begin slopes_ready_def l cells; slopes_put l cells; size_def a; size_up (tail a 1Z); tail_step a 0Z; written_shows a 1Z (slopes_items l) end end
    else ()
  | _ -> ()
let (slopes_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && slopes_says l a}) (b : {b : t option list | gives b 0Z 0Z && slopes_says l b}) : {u : unit | a === b} =
  slopes_says_def l a; slopes_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (slopes_items l)
