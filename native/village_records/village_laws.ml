(* Section 4: the answer of the definition is right by plain.ml. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws
open Cell_laws

let rec (hushed_at @ total) (quiet : t) (l : figure list) (j : {j : t | 0Z <= j && j < count l}) : {u : unit | at (hushed quiet l) j === hush quiet (at l j)} =
  hushed_def quiet l; count_def l; at_def l j; at_def (hushed quiet l) j; match l with [] -> () | _ :: r -> if j = 0Z then () else hushed_at quiet r (j - 1Z)
(* The counts from [j] up to and without [n]. *)
let rec (part_is @ total) (v : view) (quiet : t) (c : {c : figure list | cells_are v 0Z c}) (j : {j : t | 0Z <= j}) (n : {n : t | n <= count c}) :
    {u : unit | let p = part (hushed quiet c) j n in first_missing p = why_herd v quiet j n && known_sum p = all_heads v j n} =
  let h = hushed quiet c in let p = part h j n in
  part_def h j n; first_missing_def p; known_sum_def p; why_herd_def v quiet j n; all_heads_def v j n;
  if j < n then begin at_told v 0Z c j; is_cell_def v j (at c j); hushed_at quiet c j; hush_def quiet (at c j); known_def 0Z; why_heads_def v quiet j; heads_def v j; part_is v quiet c (j + 1Z) n end else ()
[@@decreases if j < n then n - j else 0Z]
let rec (knowns_are @ total) (v : view) (j : t) (n : t) (c : {c : figure list | cells_are v j c && count c = n - j}) : {u : unit | knowns c = known_counts v j n} =
  cells_are_def v j c; count_def c; count_up c; knowns_def c; known_counts_def v j n; match c with [] -> () | x :: r -> count_up r; is_cell_def v j x; one_if_def (x.why = 0Z); knowns_are v (j + 1Z) n r
let (herd_part @ total) (v : view) (quiet : t) (c : {c : figure list | cells_are v 0Z c && count c = 10Z}) (j : {j : t | 0Z <= j}) (n : {n : t | n <= 10Z}) (a : t list) (o : t) (rest : {rest : t list | is_tail a o (put (total (part (hushed quiet c) j n)) rest)}) :
    {u : unit | herd_says v quiet j n a o && is_tail a (o + 2Z) rest} =
  let p = part (hushed quiet c) j n in part_is v quiet c j n; total_def p; missing_def (first_missing p); known_def (known_sum p); herd_says_def v quiet j n a o; figure_told a o (total p) rest (why_herd v quiet j n) (all_heads v j n)
let (village_told @ total) (v : view) (quiet : t) (x : {x : look | is_look v 10Z x}) (rest : t list) (a : t list) (o : {o : t | is_tail a o (herd quiet x rest)}) : {u : unit | village_says v quiet a o && is_tail a (o + 17Z) rest} =
  is_look_def v 10Z x; let c = x.cells in herd_def quiet x rest; village_says_def v quiet a o; let h = hushed quiet c in
  let r8 = knowns c :: rest in let r7 = put (total (part h 0Z 10Z)) r8 in let r6 = put (total (part h 4Z 10Z)) r7 in let r5 = put (total (part h 0Z 4Z)) r6 in let r4 = put (total (part h 8Z 10Z)) r5 in
  let r3 = put (total (part h 6Z 8Z)) r4 in let r2 = put (total (part h 4Z 6Z)) r3 in let r1 = put (total (part h 2Z 4Z)) r2 in
  herd_part v quiet c 0Z 2Z a o r1; herd_part v quiet c 2Z 4Z a (o + 2Z) r2; herd_part v quiet c 4Z 6Z a (o + 4Z) r3; herd_part v quiet c 6Z 8Z a (o + 6Z) r4; herd_part v quiet c 8Z 10Z a (o + 8Z) r5;
  herd_part v quiet c 0Z 4Z a (o + 10Z) r6; herd_part v quiet c 4Z 10Z a (o + 12Z) r7; herd_part v quiet c 0Z 10Z a (o + 14Z) r8; one_told a (o + 16Z) (knowns c) rest; knowns_are v 0Z 10Z c
let rec (villages_told @ total) (l : word list) (layer : {x : layer | layer_stands l (second l) 10Z x}) (i : t) (ks : {ks : t list | nums l i ks}) (a : t list) (o : {o : t | is_tail a o (herds (number_at l 1Z) (looks layer 10Z ks))}) :
    {u : unit | villages_say l i (i + length ks) a o} =
  let quiet = number_at l 1Z in
  nums_def l i ks; length_def ks; length_up ks; looks_def layer 10Z ks; herds_def quiet (looks layer 10Z ks); villages_say_def l i (i + length ks) a o;
  match ks with
  | [] -> is_tail_def a o []
  | k :: r ->
    length_up r; let v = { l; p = second l; f = 10Z; key = number_at l i } in kept_even v layer; look_told v 10Z layer;
    village_told v quiet (look layer 10Z k) (herds quiet (looks layer 10Z r)) a o; villages_told l layer (i + 1Z) r a (o + 17Z)
