(* Section 8: the answer of the definition is right by plain.ml. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws
open Cell_laws

(* What the heights [xs] from place [i] on give: how many are known, their sum, the first missing one, and the bounds. *)
let rec (pixels_are @ total) (l : word list) (i : t) (xs : {xs : line list | lines_stand l i 0Z xs}) :
    {u : unit | let p = pixels xs in let stop = i + how_many xs in
      count p = how_many xs && knowns p = known_heights l i stop && known_sum p = sum_of_heights l i stop && first_missing p = (if knowns p = count p then 0Z else 4Z) && 0Z <= knowns p && knowns p <= count p} =
  let p = pixels xs in let stop = i + how_many xs in
  lines_stand_def l i 0Z xs; how_many_def xs; many_up xs; pixels_def xs; count_def p; knowns_def p; known_sum_def p; first_missing_def p; known_heights_def l i stop; sum_of_heights_def l i stop;
  match xs with [] -> () | x :: r -> many_up r; line_stands_def l i 0Z x; first_field_def i 0Z; pixel_def x.key; missing_def 4Z; known_def x.key; one_if_def ((pixel x.key).why = 0Z); pixels_are l (i + 1Z) r

let rec (lower_still @ total) (l : word list) (i : t) (stop : t) (r : {r : t | none_lower l i stop r}) (s : {s : t | s <= r}) : {u : unit | none_lower l i stop s} =
  none_lower_def l i stop r; none_lower_def l i stop s; if i < stop then lower_still l (i + 1Z) stop r s else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (higher_still @ total) (l : word list) (i : t) (stop : t) (r : {r : t | none_higher l i stop r}) (s : {s : t | r <= s}) : {u : unit | none_higher l i stop s} =
  none_higher_def l i stop r; none_higher_def l i stop s; if i < stop then higher_still l (i + 1Z) stop r s else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (heights_up @ total) (l : word list) (i : t) (stop : t) : {u : unit | 0Z <= known_heights l i stop} = known_heights_def l i stop; if i < stop then heights_up l (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (none_known @ total) (l : word list) (i : t) (stop : {s : t | known_heights l i s = 0Z}) (r : t) : {u : unit | none_lower l i stop r && none_higher l i stop r} =
  none_lower_def l i stop r; none_higher_def l i stop r; known_heights_def l i stop; if i < stop then begin heights_up l (i + 1Z) stop; none_known l (i + 1Z) stop r end else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (bounds_are @ total) (l : word list) (i : t) (xs : {xs : line list | lines_stand l i 0Z xs}) :
    {u : unit | let p = pixels xs in let stop = i + how_many xs in let a = lowest p in let b = highest p in
      if known_heights l i stop = 0Z then a = m () && b = m () else a <> m () && b <> m () && some_height l i stop (10Z * a) && none_lower l i stop (10Z * a) && some_height l i stop (10Z * b) && none_higher l i stop (10Z * b)} =
  let p = pixels xs in let stop = i + how_many xs in let a = lowest p in let b = highest p in
  lines_stand_def l i 0Z xs; how_many_def xs; many_up xs; pixels_def xs; known_heights_def l i stop; lowest_def p; highest_def p; heights_up l i stop; heights_up l (i + 1Z) stop;
  some_height_def l i stop (10Z * a); none_lower_def l i stop (10Z * a); some_height_def l i stop (10Z * b); none_higher_def l i stop (10Z * b);
  match xs with
  | [] -> ()
  | x :: r ->
    many_up r; line_stands_def l i 0Z x; first_field_def i 0Z; pixel_def x.key; missing_def 4Z; known_def x.key; bounds_are l (i + 1Z) r;
    if known_heights l (i + 1Z) stop = 0Z then begin none_known l (i + 1Z) stop (10Z * a); none_known l (i + 1Z) stop (10Z * b) end
    else begin let c = lowest (pixels r) in let d = highest (pixels r) in (if a <= c then lower_still l (i + 1Z) stop (10Z * c) (10Z * a) else ()); (if d <= b then higher_still l (i + 1Z) stop (10Z * d) (10Z * b) else ()) end

let (heights_told @ total) (l : word list) (map : {x : layer | layer_stands l 5Z 0Z x && line_count l 5Z = how_many (lines_in x)}) (gaps : {g : t | g = number_at l 1Z}) (a : t list) (o : {o : t | o = 1Z && is_tail a o (relief gaps map)}) :
    {u : unit | heights_say l a} =
  layer_stands_def l 5Z 0Z map; lines_in_def map; how_many_def []; relief_def gaps map; heights_say_def l a; missing_def 1Z; known_heights_def l 7Z 7Z; sum_of_heights_def l 7Z 7Z;
  match map with
  | Absent ->
    let f = missing 1Z in let r3 = [ 0Z; 0Z ] in let r2 = put f r3 in let r1 = put f r2 in
    figure_told a 1Z f r1 1Z 0Z; figure_told a 3Z f r2 1Z 0Z; is_figure_def a 1Z 1Z 0Z; is_figure_def a 3Z 1Z 0Z; quotient_told a 5Z f r3 1Z (10Z * sum_of_heights l 7Z 7Z) (known_heights l 7Z 7Z); one_told a 7Z 0Z [ 0Z ]; one_told a 8Z 0Z []; is_tail_def a 9Z []
  | Lines xs ->
    let p = pixels xs in let n = how_many xs in let stop = 7Z + n in let why = gap_reason gaps p in let k = knowns p in pixels_are l 7Z xs; bounds_are l 7Z xs; gap_reason_def gaps p;
    let low = over why (10Z * lowest p) in let high = over why (10Z * highest p) in let mean = (if why <> 0Z then missing why else known (nearest (10Z * known_sum p) k)) in
    over_def why (10Z * lowest p); over_def why (10Z * highest p); missing_def why; known_def (10Z * lowest p); known_def (10Z * highest p); known_def (nearest (10Z * known_sum p) k);
    let r3 = [ k; count p ] in let r2 = put mean r3 in let r1 = put high r2 in
    figure_told a 1Z low r1 why (10Z * lowest p); figure_told a 3Z high r2 why (10Z * highest p); is_figure_def a 1Z why (10Z * lowest p); is_figure_def a 3Z why (10Z * highest p);
    quotient_told a 5Z mean r3 why (10Z * sum_of_heights l 7Z stop) k; one_told a 7Z k [ count p ]; one_told a 8Z (count p) []; is_tail_def a 9Z []
