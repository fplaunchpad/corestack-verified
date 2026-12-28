(* The cells of a watershed as a list, and as places of the line: what the figures of all sections need of them. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws
open Cell_laws

(* {1 A row} *)

(* The cells are those of the fields from [j] on. *)
let[@def] rec is_row (v : view) (j : t) (l : cell list) : bool @ ghost = ghost_ (match l with [] -> true | c :: r -> is_cell v j c && is_row v (j + 1Z) r)
let rec (row_told @ total) (v : view) (layer : {x : layer | layer_stands v.l v.p v.f x}) (j : {j : t | 0Z <= j}) (n : {n : t | j <= n && n = (if v.f < 0Z then 1Z else v.f)}) :
    {u : unit | is_row v j (row layer v.key j n) && places (row layer v.key j n) = n - j} =
  row_def layer v.key j n; is_row_def v j (row layer v.key j n); places_def (row layer v.key j n); if j < n then begin cell_told v layer j; row_told v layer (j + 1Z) n end else ()
[@@decreases if j < n then n - j else 0Z]
let rec (places_up @ total) (l : cell list) : {u : unit | 0Z <= places l} = places_def l; match l with [] -> () | _ :: r -> places_up r
let rec (at_told @ total) (v : view) (j : t) (l : {l : cell list | is_row v j l}) (i : {i : t | 0Z <= i && i < places l}) : {u : unit | is_cell v (j + i) (at l i)} =
  is_row_def v j l; places_def l; at_def l i; match l with [] -> () | _ :: r -> if i = 0Z then () else at_told v (j + 1Z) r (i - 1Z)

(* {1 The number and the list of a cell} *)

let (number_is @ total) (v : view) (j : t) (c : {c : cell | is_cell v j c && not (v.f < 0Z)}) : {u : unit | c.why = why v j && (c.why <> 0Z || num c = seen v j)} =
  is_cell_def v j c; num_def c; seen_def v j; if c.why = 0Z then holds_def v.l v.f j (home v) c.value else ()
let (list_is @ total) (v : view) (c : {c : cell | is_cell v 0Z c && v.f < 0Z}) :
    {u : unit | c.why = why v 0Z && (c.why <> 0Z || (nums v.l (first_entry v) (entries c) && length (entries c) = seen v 0Z && end_entry v = first_entry v + length (entries c)))} =
  is_cell_def v 0Z c; entries_def c; seen_def v 0Z; first_entry_def v; end_entry_def v; if c.why = 0Z then holds_def v.l v.f 0Z (home v) c.value else ()

(* {1 Several cells} *)

let rec (first_is @ total) (v : view) (j : t) (l : {l : cell list | is_row v j l}) : {u : unit | first_missing l = first_why v j (j + places l)} =
  is_row_def v j l; first_missing_def l; places_def l; places_up l; first_why_def v j (j + places l); match l with [] -> () | c :: r -> places_up r; is_cell_def v j c; first_is v (j + 1Z) r
let rec (known_is @ total) (v : view) (j : t) (l : {l : cell list | is_row v j l && not (v.f < 0Z)}) : {u : unit | knowns l = known_count v j (j + places l) && known_sum l = known_total v j (j + places l)} =
  is_row_def v j l; knowns_def l; known_sum_def l; places_def l; places_up l; known_count_def v j (j + places l); known_total_def v j (j + places l); one_if_def true; one_if_def false;
  match l with [] -> () | c :: r -> places_up r; number_is v j c; known_is v (j + 1Z) r
let rec (count_up @ total) (v : view) (j : t) (stop : t) : {u : unit | 0Z <= known_count v j stop} = known_count_def v j stop; if j < stop then count_up v (j + 1Z) stop else ()
[@@decreases if j < stop then stop - j else 0Z]
let (gap_is @ total) (v : view) (gaps : t) (j : t) (l : {l : cell list | is_row v j l && not (v.f < 0Z)}) : {u : unit | gap_reason gaps l = why_years v gaps j (j + places l)} =
  gap_reason_def gaps l; why_years_def v gaps j (j + places l); first_is v j l; known_is v j l; places_up l; count_up v j (j + places l)

(* {1 What an accepted question says of a cell} *)

(* The value is in the range [high] of its field. *)
let rec (field_right @ total) (kind : t) (which : t) (i : t) (a : {a : value list | values_right kind which i a}) (j : {j : t | 0Z <= j}) : {u : unit | value_right (largest kind which (i + j)) (field a j)} =
  values_right_def kind which i a; field_def a j; value_right_def (largest kind which (i + j)) Blank; match a with [] -> () | _ :: r -> if j = 0Z then () else field_right kind which (i + 1Z) r (j - 1Z)
let rec (found_right @ total) (kind : t) (which : t) (xs : {xs : line list | lines_right kind which xs}) (key : t) (j : {j : t | 0Z <= j}) :
    {u : unit | match found key j xs with [] -> true | v :: _ -> value_right (largest kind which j) v} =
  lines_right_def kind which xs; found_def key j xs; match xs with [] -> () | x :: r -> field_right kind which 0Z x.fields j; found_right kind which r key j
let (cell_right @ total) (kind : t) (which : t) (layer : {x : layer | layer_right kind which x}) (key : t) (j : {j : t | 0Z <= j}) : {u : unit | value_right (largest kind which j) (cell layer key j).value} =
  layer_right_def kind which layer; cell_def layer key j; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z; value_right_def (largest kind which j) Blank;
  match layer with Absent -> () | Lines xs -> found_right kind which xs key j
(* So no number is below 0 where the field has a range. *)
let[@def] rec all_up (l : cell list) : bool = match l with [] -> true | c :: r -> 0Z <= num c && all_up r
let rec (row_up @ total) (kind : t) (which : t) (layer : {x : layer | layer_right kind which x}) (key : t) (j : {j : t | 0Z <= j}) (n : t)
    (high : (i : {i : t | 0Z <= i}) -> {u : unit | 0Z <= largest kind which i}) : {u : unit | all_up (row layer key j n)} =
  row_def layer key j n; all_up_def (row layer key j n);
  if j < n then begin
    let c = cell layer key j in cell_right kind which layer key j; high j; num_def c; let h = largest kind which j in value_right_def h c.value; number_right_def h (num c); from_to_def 0Z (num c) h; row_up kind which layer key (j + 1Z) n high end else ()
[@@decreases if j < n then n - j else 0Z]
let rec (up_at @ total) (l : {l : cell list | all_up l}) (i : t) : {u : unit | 0Z <= num (at l i)} =
  all_up_def l; at_def l i; missing_def 4Z; num_def (missing 4Z); match l with [] -> () | _ :: r -> if i <= 0Z then () else up_at r (i - 1Z)
let rec (sum_up @ total) (l : {l : cell list | all_up l}) : {u : unit | 0Z <= known_sum l && 0Z <= sum l} = all_up_def l; known_sum_def l; sum_def l; match l with [] -> () | _ :: r -> sum_up r

(* {1 The numbers of an answer} *)

(* The numbers [f] stand in [a] from place [o] on. *)
let[@def] rec outs (a : t list) (o : t) (f : t list) : bool = match f with [] -> true | v :: r -> out a o = v && outs a (o + 1Z) r
let (put_told @ total) (a : t list) (o : t) (f : figure) (rest : {rest : t list | outs a o (Rule_spec.put f rest)}) : {u : unit | out a o = f.v && out a (o + 1Z) = f.reason && outs a (o + 2Z) rest} =
  let l = Rule_spec.put f rest in Rule_spec.put_def f rest; outs_def a o l; match l with [] -> () | _ :: r -> outs_def a (o + 1Z) r

let (nearest_is @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | is_nearest p q (nearest p q)} =
  let r = nearest p q in nearest_def p q; is_nearest_def p q r; let _ : {u : unit | 2Z * p + q = 2Z * q * r + (2Z * p + q) mod (2Z * q)} = () in ()
(* A figure with this reason, and a quotient. *)
let (figure_is @ total) (a : t list) (o : t) (reason : t) (v : t) (f : {f : figure | f.reason = reason && f.v = (if reason = 0Z then v else gone ()) && out a o = f.v && out a (o + 1Z) = f.reason}) : {u : unit | is_figure a o reason v} = is_figure_def a o reason v
let (quotient_is @ total) (a : t list) (o : t) (reason : t) (p : t) (q : {q : t | reason <> 0Z || 0Z < q}) (f : {f : figure | f.reason = reason && f.v = (if reason = 0Z then nearest p q else gone ()) && out a o = f.v && out a (o + 1Z) = f.reason}) : {u : unit | is_quotient a o reason p q} =
  is_quotient_def a o reason p q; if reason = 0Z then nearest_is p q else ()
