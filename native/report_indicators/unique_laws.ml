(* The second statement fixes the numbers of an answer: two lists of numbers that it takes for one line are the same, and at most one reason of refusal
   fits a line. Nothing of the definition is used. *)
open Bigint
open Plain
open Names_plain

(* {1 Lists by their places} *)

(* The numbers at the places from [i] up to and without [stop] are the same. *)
let[@def] rec same_from (a : t list) (b : t list) (i : t) (stop : t) : bool = stop <= i || (out a i = out b i && same_from a b (i + 1Z) stop)
[@@decreases if i < stop then stop - i else 0Z]
let rec (size_0 @ total) (l : t list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: r -> size_0 r
let rec (shifted @ total) (x : t) (y : t) (a : t list) (b : t list) (i : {i : t | 0Z <= i}) (stop : {s : t | same_from (x :: a) (y :: b) (i + 1Z) (s + 1Z)}) : {u : unit | same_from a b i stop} =
  same_from_def (x :: a) (y :: b) (i + 1Z) (stop + 1Z); same_from_def a b i stop; out_def (x :: a) (i + 1Z); out_def (y :: b) (i + 1Z);
  if i < stop then shifted x y a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]
let rec (same_list @ total) (a : t list) (b : {b : t list | size a = size b && same_from a b 0Z (size a)}) : {u : unit | a === b} =
  size_def a; size_def b; same_from_def a b 0Z (size a); out_def a 0Z; out_def b 0Z;
  match a, b with [], [] -> () | x :: a, y :: b -> size_0 a; size_0 b; shifted x y a b 0Z (size a); same_list a b | [], _ :: r -> size_0 r | _ :: r, [] -> size_0 r
let rec (longer @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | i <= s && same_from a b i s && out a s = out b s}) : {u : unit | same_from a b i (stop + 1Z)} =
  same_from_def a b i stop; same_from_def a b i (stop + 1Z); same_from_def a b (stop + 1Z) (stop + 1Z); if i < stop then longer a b (i + 1Z) stop else ()
[@@decreases if i < stop then stop - i else 0Z]

(* {1 Figures} *)

let (apart @ total) (r : t) (s : {s : t | r < s}) (q : {q : t | 0Z < q}) : {u : unit | r * q + q <= s * q} = let _ : {u : unit | s * q = r * q + (s - r) * q && q <= (s - r) * q} = () in ()
let (one_nearest @ total) (p : t) (q : t) (r : {r : t | is_nearest p q r}) (s : {s : t | is_nearest p q s}) : {u : unit | r = s} =
  is_nearest_def p q r; is_nearest_def p q s; if r < s then apart r s q else if s < r then apart s r q else ()
(* The two lists are the same in front of place [o], and then in front of [o + 2]. *)
let (one_figure @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (reason : t) (v : {v : t | is_figure a o reason v && is_figure b o reason v}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  is_figure_def a o reason v; is_figure_def b o reason v; longer a b 0Z o; longer a b 0Z (o + 1Z)
let (one_quotient @ total) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o}) (reason : t) (p : t) (q : {q : t | is_quotient a o reason p q && is_quotient b o reason p q}) : {u : unit | same_from a b 0Z (o + 2Z)} =
  is_quotient_def a o reason p q; is_quotient_def b o reason p q; (if reason = 0Z then one_nearest p q (out a o) (out b o) else ()); longer a b 0Z o; longer a b 0Z (o + 1Z)

(* {1 One watershed, and all} *)

let (one_block @ total) (l : t option list) (w : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && block_says l w a o && block_says l w b o}) : {u : unit | same_from a b 0Z (o + block (number_at l 0Z)) && 0Z <= block (number_at l 0Z)} =
  let kind = number_at l 0Z in block_says_def l w a o; block_says_def l w b o; block_def kind;
  let x = { l; p = first_layer l; f = first_shape kind (number_at l 5Z); key = w } in let y = { l; p = second_layer l; f = second_shape kind; key = w } in
  if kind = 2Z then one_figure a b o (why x 0Z) (seen x 0Z)
  else if kind = 3Z then begin
    worse_says_def l x y a o; worse_says_def l x y b o; let lost = seen x 0Z + seen x 1Z in let fewer = seen y 0Z + seen y 1Z + seen y 2Z in let is_less = number_at l 1Z = 1Z in
    one_figure a b o (or_else (first_why x 0Z 2Z) (first_why y 0Z 3Z)) (fewer + lost);
    one_figure a b (o + 2Z) (or_else (first_why x 0Z 2Z) (if is_less then first_why y 0Z 3Z else why y 3Z)) (if lost <= number_at l 2Z || (if is_less then fewer else seen y 3Z) <= number_at l 2Z then 0Z else 1Z) end
  else if kind = 4Z then begin
    trees_say_def l x y a o; trees_say_def l x y b o; one_figure a b o (why x 0Z) (seen x 0Z); one_figure a b (o + 2Z) (why y 0Z) (seen y 0Z); one_figure a b (o + 4Z) (why y 1Z) (seen y 1Z);
    one_quotient a b (o + 6Z) (why y 0Z) (number_at l 1Z * seen y 0Z) 100Z end
  else if kind = 6Z then begin
    shares_say_def l x y a o; shares_say_def l x y b o; let n = number_at l 5Z in let area = seen x 0Z in let k = known_count x 1Z (n + 1Z) in
    one_quotient a b o (if why x 0Z <> 0Z then why x 0Z else if area = 0Z then 5Z else why_years x (number_at l 1Z) 1Z (n + 1Z)) (10_000Z * known_total x 1Z (n + 1Z)) (k * area);
    longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z);
    one_quotient a b (o + 4Z) (or_else (why x 0Z) (or_else (why y 0Z) (if area = 0Z then 5Z else 0Z))) (10_000Z * seen y 0Z) area end
  else if kind = 7Z then begin
    upstream_says_def l x y a o; upstream_says_def l x y b o; one_figure a b o (why_list x) (last_ones l x.key (first_entry x) (end_entry x));
    if number_at l 1Z = 1Z && why y 0Z = 4Z then one_figure a b (o + 2Z) 0Z 0Z else one_figure a b (o + 2Z) (why y 0Z) (seen y 0Z) end
  else if kind = 8Z then begin
    nutrient_says_def l x y a o; nutrient_says_def l x y b o;
    let t = number_at l 2Z in let i = last_low x (number_at l 1Z) t 11Z in let below = seen x (i - 1Z) in let above = seen x i in
    let missing = first_why x 0Z 11Z in let falls = if some_fall x 1Z then 5Z else 0Z in let reason = or_else missing falls in
    let whole = if i = 0Z || i = 11Z then 1Z else above - below in let parts = if i = 0Z then 0Z else if i = 11Z then 100Z else stair i * (above - t) + stair (i + 1Z) * (t - below) in
    one_quotient a b o reason (100Z * parts) whole; one_figure a b (o + 2Z) reason (stair i); one_figure a b (o + 4Z) reason (stair (i + 1Z)); one_quotient a b (o + 6Z) (or_else missing (or_else (why y 0Z) falls)) (parts * seen y 0Z) (100Z * whole) end
  else if kind = 9Z then begin
    loss_says_def l x y a o; loss_says_def l x y b o; let k = known_count x 0Z 3Z in let all = known_total x 0Z 3Z in let reason = why_years x (number_at l 1Z) 0Z 3Z in let nothing = if all = 0Z then 5Z else 0Z in
    one_quotient a b o reason all k; longer a b 0Z (o + 2Z); longer a b 0Z (o + 3Z);
    one_quotient a b (o + 4Z) (or_else reason (or_else (why y 0Z) nothing)) (10_000Z * (k * seen y 0Z)) all; one_quotient a b (o + 6Z) (or_else reason (or_else (why y 1Z) nothing)) (10_000Z * (k * seen y 1Z)) all end
  else if kind = 10Z then begin streams_say_def l x a o; streams_say_def l x b o; one_figure a b o (why_list x) (added l (first_entry x) (end_entry x)) end
  else if kind = 11Z then begin
    ever_says_def l x a o; ever_says_def l x b o; let e = number_at l 2Z in let y = year_back l x e (if number_at l 1Z = 1Z then 2000Z else e) in
    (if y = 0Z then one_figure a b o (why x 0Z) (10_000Z * seen x 0Z) else one_figure a b o 0Z (seen x (turn_of l y 0Z (number_at l 5Z) + 1Z))); longer a b 0Z (o + 2Z) end
  else begin
    weeks_say_def l x a o; weeks_say_def l x b o; let i = first_entry x in let stop = end_entry x in let reason = or_else (why x 0Z) (if stop <= i then 5Z else 0Z) in
    one_figure a b o reason (within l i stop 0Z 0Z); one_figure a b (o + 2Z) reason (within l i stop 1Z 1Z); one_figure a b (o + 4Z) reason (within l i stop 2Z 2Z); one_figure a b (o + 6Z) reason (within l i stop 3Z 3Z);
    one_figure a b (o + 8Z) reason (stop - i - within l i stop 0Z 3Z) end
let rec (one_blocks @ total) (l : t option list) (i : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && blocks_say l i a o && blocks_say l i b o}) : {u : unit | a === b} =
  blocks_say_def l i a o; blocks_say_def l i b o; if number_at l 4Z <= i then same_list a b else begin one_block l (number_at l (6Z + i)) a b o; one_blocks l (i + 1Z) a b (o + block (number_at l 0Z)) end
[@@decreases if i < number_at l 4Z then number_at l 4Z - i else 0Z]

(* {1 The other questions} *)

let rec (one_reading @ total) (l : t option list) (i : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && reads_say l i a o && reads_say l i b o}) : {u : unit | a === b} =
  reads_say_def l i a o; reads_say_def l i b o; if amount l <= i then same_list a b else begin longer a b 0Z o; one_reading l (i + 2Z) a b (o + 1Z) end
[@@decreases if i < amount l then amount l - i else 0Z]
let rec (one_writing @ total) (l : t option list) (i : t) (a : t list) (b : t list) (o : {o : t | 0Z <= o && same_from a b 0Z o && writes_say l i a o && writes_say l i b o}) : {u : unit | a === b} =
  writes_say_def l i a o; writes_say_def l i b o; if amount l <= i then same_list a b else begin longer a b 0Z o; longer a b 0Z (o + 1Z); one_writing l (i + 1Z) a b (o + 2Z) end
[@@decreases if i < amount l then amount l - i else 0Z]

let (one_answer @ total) (l : t option list) (a : {a : t list | answer_says l a}) (b : {b : t list | answer_says l b}) : {u : unit | a === b} = ghost_ (
  answer_says_def l a; answer_says_def l b; same_from_def a b 0Z 0Z; longer a b 0Z 0Z; let kind = number_at l 0Z in
  if kind = 5Z then begin
    name_says_def l a; name_says_def l b; let table = number_at l 1Z in
    let code = if table = 1Z then aquifer_code l else if table = 2Z then groundwater_code l else if table = 3Z then drainage_code l else texture_code l in
    one_figure a b 1Z (if reads_as l [] || reads_as l (no_ (32Z :: data_ [])) then 4Z else if code < 0Z then 6Z else 0Z) code; same_list a b end
  else if kind = 51Z then begin landform_says_def l a; landform_says_def l b end
  else if kind = 21Z then one_reading l (3Z + number_at l 1Z) a b 1Z
  else if kind = 22Z then one_writing l 4Z a b 1Z
  else one_blocks l 0Z a b 1Z)

(* At most one reason fits. *)
let rec (none_at @ total) (l : t option list) (from : t) (last : {n : t | none_holds l from n}) (k : {k : t | from <= k && k <= last}) : {u : unit | not (wrong l k)} =
  none_holds_def l from last; if k = from then () else none_at l (from + 1Z) last k
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (one_reason @ total) (l : t option list) (v : {v : t | is_refused l v}) (w : {w : t | is_refused l w}) : {u : unit | v = w} =
  is_refused_def l v; is_refused_def l w; if v < w then none_at l 11Z (w - 1Z) v else if w < v then none_at l 11Z (v - 1Z) w else ()
(* And none fits an accepted line. *)
let (not_both @ total) (l : t option list) (v : {v : t | is_refused l v}) : {u : unit | not (is_accepted l)} = is_refused_def l v; is_accepted_def l; if is_accepted l then none_at l 11Z 14Z v else ()
