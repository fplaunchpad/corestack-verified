(* The second statement, sections 5 to 7: the numbers of the answer. *)
open Bigint
open Shape_spec
open Meet_spec
open Census_spec
open Plain
open Plain_maps

(* {1 Two outlines meet} *)

let[@def] rec shares_with (e : edge) (l : edge list) : bool = match l with [] -> false | f :: rest -> if share_point e f then true else shares_with e rest
let[@def] rec some_shared (k : edge list) (l : edge list) : bool = match k with [] -> false | e :: rest -> if shares_with e l then true else some_shared rest l
let[@def] rec on_some_edge (l : edge list) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> if on_edge e x y then true else on_some_edge rest x y
let[@def] is_of (o : outline) (x : t) (y : t) : bool = by_odd o x y || on_some_edge (all_edges o) x y
let[@def] rec some_corner_of (l : edge list) (o : outline) : bool = match l with [] -> false | e :: rest -> if is_of o e.a.x e.a.y then true else some_corner_of rest o
let[@def] do_meet (how : meet) (o : outline) (p : outline) : bool =
  match how with Area -> Cell_spec.share_area o p | Touch -> some_shared (all_edges o) (all_edges p) || some_corner_of (all_edges p) o || some_corner_of (all_edges o) p

(* {1 Section 5} *)

let[@def] rec names_met (how : meet) (o : outline) (l : place list) : t list option list = match l with [] -> [] | p :: rest -> let later = names_met how o rest in if do_meet how o p.land_ then p.name :: later else later
let[@def] text_or_empty (n : t list option) : t list = match n with None -> [] | Some n -> n
(* Each text with a low line behind it. *)
let[@def] rec with_lines (l : t list option list) (more : t list) : t list = match l with [] -> more | n :: rest -> behind (text_or_empty n) (95Z :: with_lines rest more)
let[@def] identified (l : t list option list) (i : t) : t list = let number = Text_order.decimal i [] in if amount l = 0Z then 95Z :: number else with_lines l number
let[@def] rec without_name_ (l : t list option list) : t = match l with [] -> 0Z | n :: rest -> without_name_ rest + (match n with None -> 1Z | Some _ -> 0Z)
let[@def] rec after_first (l : t list list) : t list = match l with [] -> [] | n :: rest -> 44Z :: 32Z :: behind n (after_first rest)
let[@def] in_a_row (l : t list list) : t list = match l with [] -> [] | n :: rest -> behind n (after_first rest)
(* The characters that are written with a letter behind a \, and this letter. *)
type short = { sign : t; letter : t }
let[@def] shorts (u : unit) : short list = [ { sign = 34Z; letter = 34Z }; { sign = 92Z; letter = 92Z }; { sign = 8Z; letter = 98Z }; { sign = 9Z; letter = 116Z }; { sign = 10Z; letter = 110Z }; { sign = 12Z; letter = 102Z }; { sign = 13Z; letter = 114Z } ]
let[@def] rec letter_for (l : short list) (c : t) : t option = match l with [] -> None | s :: rest -> if s.sign = c then Some s.letter else letter_for rest c
let[@def] one_quoted (c : t) : t list = match letter_for (shorts ()) c with Some d -> [ 92Z; d ] | None -> if 32Z <= c then [ c ] else [ 92Z; 117Z; 48Z; 48Z; Text_order.hex (c / 16Z); Text_order.hex (c mod 16Z) ]
let[@def] rec chars_quoted (n : t list) : t list = match n with [] -> [ 34Z ] | c :: rest -> behind (one_quoted c) (chars_quoted rest)
let[@def] rec more_quoted (l : t list list) : t list = match l with [] -> [ 93Z ] | n :: rest -> 44Z :: 34Z :: behind (chars_quoted n) (more_quoted rest)
let[@def] in_brackets (l : t list list) : t list = 91Z :: (match l with [] -> [ 93Z ] | n :: rest -> 34Z :: behind (chars_quoted n) (more_quoted rest))
let[@def] villages_told (l : t list option list) : t list =
  let names = Text_order.in_order l in
  behind [ 1Z; amount l; without_name_ l; amount names ] (behind (if amount names = 0Z then [ -1Z ] else counted (in_a_row names)) (counted (in_brackets names)))
let[@def] body_told (how : meet) (w : place list) (v : place list option) (o : outline) (i : t) : t list =
  let l = names_met how o w in behind (counted (identified l i)) (amount l :: (match v with None -> [ 0Z ] | Some v -> villages_told (names_met how o v)))
let[@def] rec places_told (how : meet) (w : place list) (v : place list option) (l : outline list) (i : t) : t list = match l with [] -> [] | o :: rest -> behind (body_told how w v o i) (places_told how w v rest (i + 1Z))

(* {1 Section 6} *)

let[@def] rec one_close (reach : t) (p : point) (l : edge list) : bool = match l with [] -> false | e :: rest -> if is_near p.pkx p.pky reach 1Z e p.px p.py then true else one_close reach p rest
let[@def] is_close (reach : t) (p : point) (o : outline) : bool = is_of o p.px p.py || one_close reach p (all_edges o)
(* [k] comes before [j]: a lower rank, or the same and a smaller difference. *)
let[@def] comes_before (k : key option) (j : key) : bool = match k with None -> false | Some k -> k.rank < j.rank || (k.rank = j.rank && k.far < j.far)
let[@def] rec none_before (j : key) (l : key option list) : bool = match l with [] -> true | k :: rest -> if comes_before k j then false else none_before j rest
(* The place, from [i] on, of the first key that no key of the whole list comes before, and 0 when there is no key. *)
let[@def] rec first_best (all : key option list) (i : t) (l : key option list) : t = match l with [] -> 0Z | k :: rest -> (match k with Some j -> if none_before j all then i else first_best all (i + 1Z) rest | None -> first_best all (i + 1Z) rest)
let[@def] between_sizes (a : t) (b : t) : t = most (a - b) (b - a)
let[@def] rec keys_of_waters (c : census) (p : point) (l : water list) : key option list =
  match l with [] -> [] | w :: rest -> (if is_close c.reach p w.land_ then Some { rank = 0Z; far = between_sizes w.size_ (match p.psize with None -> 0Z | Some s -> s) } else None) :: keys_of_waters c p rest
let[@def] rec keys_there (l : key option list) : t = match l with [] -> 0Z | k :: rest -> keys_there rest + (match k with None -> 0Z | Some _ -> 1Z)
let[@def] chosen_by (c : census) (p : point) : t =
  let l = keys_of_waters c p c.waters in
  if (match p.psize with None -> true | Some _ -> false) && (match c.noarea with Only -> true | Zero -> false) && keys_there l <> 1Z then 0Z else first_best l 1Z l
let[@def] rec all_chosen (c : census) (l : point list) : t list = match l with [] -> [] | p :: rest -> chosen_by c p :: all_chosen c rest
(* A point without a size comes last with `only`, and counts as size 0 with `zero`. With `first` all are equal. *)
let[@def] key_of_point (c : census) (w : water) (p : point) : key =
  match c.keep with First -> { rank = 0Z; far = 0Z } | Closest -> (match p.psize, c.noarea with None, Only -> { rank = 1Z; far = 0Z } | None, Zero -> { rank = 0Z; far = between_sizes w.size_ 0Z } | Some s, _ -> { rank = 0Z; far = between_sizes w.size_ s })
let[@def] rec keys_of_points (c : census) (w : water) (b : t) (l : point list) (chosen : t list) : key option list =
  match l, chosen with p :: rest, k :: later -> (if k = b then Some (key_of_point c w p) else None) :: keys_of_points c w b rest later | _ -> []
let[@def] rec all_kept (c : census) (b : t) (l : water list) (chosen : t list) : t list =
  match l with [] -> [] | w :: rest -> let k = keys_of_points c w b c.points chosen in first_best k 1Z k :: all_kept c (b + 1Z) rest chosen
let[@def] is_uid (n : t list) : bool = equal_texts n [ 117Z; 105Z; 100Z ]
let[@def] rec added_columns (own : t list list) (l : t list list) : t list list = match l with [] -> [] | n :: rest -> let later = added_columns own rest in if is_uid n || named n own then later else n :: later
let[@def] rec one_after (a : t list list) (b : t list list) : t list list = match a with [] -> b | n :: rest -> n :: one_after rest b
let[@def] rec value_under (n : t list) (names : t list list) (values : t list option list) : t list option = match names, values with m :: names, v :: values -> if equal_texts n m then v else value_under n names values | _ -> None
let[@def] rec point_with (l : point list) (i : t) : point option = match l with [] -> None | p :: rest -> if i = 1Z then Some p else point_with rest (i - 1Z)
let[@def] census_value (c : census) (p : point option) (n : t list) : t list option = if is_uid n then None else (match p with None -> None | Some p -> value_under n c.census_columns p.fields)
let[@def] text_told (n : t list option) : t list = match n with None -> [ -1Z ] | Some n -> counted n
let[@def] rec row_told (c : census) (w : water) (p : point option) (l : t list list) (more : t list) : t list =
  match l with [] -> more | n :: rest -> behind (text_told (match census_value c p n with Some v -> Some v | None -> value_under n c.columns w.own)) (row_told c w p rest more)
let[@def] rec rows_told (c : census) (columns : t list list) (l : water list) (keeps : t list) : t list = match l, keeps with w :: rest, k :: later -> row_told c w (point_with c.points k) columns (rows_told c columns rest later) | _ -> []
let[@def] rec texts_told (l : t list list) (more : t list) : t list = match l with [] -> more | n :: rest -> behind (counted n) (texts_told rest more)
let[@def] records_told (c : census) : t list =
  let chosen = all_chosen c c.points in let keeps = all_kept c 1Z c.waters chosen in let columns = one_after c.columns (added_columns c.columns c.census_columns) in
  behind (counted chosen) (behind (counted keeps) (amount columns :: texts_told columns (rows_told c columns c.waters keeps)))

(* {1 Section 7}  A body is its number from 1, and a pond minus its number. *)

let[@def] rec tied_to (l : pair list) (i : t) (j : t) : bool = match l with [] -> false | p :: rest -> if p.body = i && p.pond = 0Z - j then true else tied_to rest i j
let[@def] rec in_group (g : t list) (v : t) : bool = match g with [] -> false | w :: rest -> if v = w then true else in_group rest v
(* No body before number [i] is in the group, seen from body [k] on. *)
let[@def] rec none_lower (g : t list) (k : t) (i : t) : bool = if i <= k then true else if in_group g k then false else none_lower g (k + 1Z) i
[@@decreases if i <= k then 0Z else i - k]
let[@def] rec bodies_in (g : t list) (i : t) (n : t) : t list = if n < i then [] else let later = bodies_in g (i + 1Z) n in if in_group g i then i :: later else later
[@@decreases if n < i then 0Z else n - i + 1Z]
let[@def] rec ponds_in (g : t list) (j : t) (n : t) : t list = if n < j then [] else let later = ponds_in g (j + 1Z) n in if in_group g (0Z - j) then j :: later else later
[@@decreases if n < j then 0Z else n - j + 1Z]
let[@def] rec ponds_tied (l : pair list) (i : t) (j : t) (n : t) : t list = if n < j then [] else let later = ponds_tied l i (j + 1Z) n in if tied_to l i j then j :: later else later
[@@decreases if n < j then 0Z else n - j + 1Z]
let[@def] rec tied_at_all (l : pair list) (j : t) : bool = match l with [] -> false | p :: rest -> if p.pond = 0Z - j then true else tied_at_all rest j
let[@def] rec free_ponds (l : pair list) (j : t) (n : t) : line list = if n < j then [] else let later = free_ponds l (j + 1Z) n in if tied_at_all l j then later else { bodies = []; ponds = [ j ] } :: later
[@@decreases if n < j then 0Z else n - j + 1Z]
let[@def] rec group_lines (l : pair list) (i : t) (nb : t) (np : t) : line list =
  if nb < i then free_ponds l 1Z np
  else let g = tied [ i ] l in let later = group_lines l (i + 1Z) nb np in if none_lower g 1Z i then { bodies = bodies_in g 1Z nb; ponds = ponds_in g 1Z np } :: later else later
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let[@def] rec body_lines (l : pair list) (i : t) (nb : t) (np : t) : line list = if nb < i then free_ponds l 1Z np else { bodies = [ i ]; ponds = ponds_tied l i 1Z np } :: body_lines l (i + 1Z) nb np
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let[@def] rec outline_with (l : outline list) (i : t) : outline = match l with [] -> [] | o :: rest -> if i = 1Z then o else outline_with rest (i - 1Z)
let[@def] rec parts_then (o : outline) (more : outline) : outline = match o with [] -> more | p :: rest -> p :: parts_then rest more
let[@def] rec outlines_with (l : outline list) (numbers : t list) (more : outline) : outline = match numbers with [] -> more | i :: rest -> parts_then (outline_with l i) (outlines_with l rest more)
let[@def] rec corners_told (r : ring) (more : t list) : t list = match r with [] -> more | c :: rest -> c.x :: c.y :: corners_told rest more
let[@def] rec rings_told (p : part) (more : t list) : t list = match p with [] -> more | r :: rest -> amount r :: corners_told r (rings_told rest more)
let[@def] rec parts_told (o : outline) (more : t list) : t list = match o with [] -> more | p :: rest -> amount p :: rings_told p (parts_told rest more)
let[@def] rec each_line (b : outline list) (p : outline list) (l : line list) (more : t list) : t list =
  match l with [] -> more | k :: rest ->
    let o = outlines_with b k.bodies (outlines_with p k.ponds []) in behind (counted k.bodies) (behind (counted k.ponds) (amount o :: parts_told o (each_line b p rest more)))
let[@def] rec times_there (l : line list) (j : t) : t = match l with [] -> 0Z | k :: rest -> times_there rest j + (if in_group k.ponds j then 1Z else 0Z)
let[@def] rec in_two_lines (l : line list) (j : t) (n : t) : t list = if n < j then [] else let later = in_two_lines l (j + 1Z) n in if times_there l j < 2Z then later else j :: later
[@@decreases if n < j then 0Z else n - j + 1Z]
let[@def] merge_told (how : meet) (join : join) (b : outline list) (p : outline list) : t list =
  let l = pairs how b 1Z p in let k = (match join with Groups -> group_lines l 1Z (amount b) (amount p) | Each_body -> body_lines l 1Z (amount b) (amount p)) in
  amount k :: each_line b p k (counted (in_two_lines k 1Z (amount p)))

(* {1 A question}  0 and the numbers of the answer, or the reason alone. *)
let[@def] told (q : Question_spec.question) : t list =
  match q with
  | Question_spec.Repair (fill, kx, ky, o, l) -> repair_told fill kx ky o l
  | Question_spec.Remain (source, limit, l) -> remain_told source limit l
  | Question_spec.Pixels (b, m, n, o) -> pixels_told b m n o
  | Question_spec.Places (how, l, w, v) -> places_told how w v l 0Z
  | Question_spec.Records c -> records_told c
  | Question_spec.Merge (how, join, b, p) -> merge_told how join b p
let[@def] said (q : Question_spec.question) : t list = let k = refused_with q in if k = 0Z then 0Z :: told q else [ k ]
