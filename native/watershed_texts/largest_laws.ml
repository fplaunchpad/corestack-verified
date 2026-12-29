(* Section 6: the answer of largest_spec.ml is right by largest_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Largest_spec
open Plain
open Largest_plain
open Place_laws
open Sorting

(* {1 Counts in a list of features, which do not change when it is put in order} *)

let[@def] rec before_count (g : feature) (l : feature list) : t = match l with [] -> 0Z | f :: rest -> before_count g rest + (if is_before f g then 1Z else 0Z)
(* Another one has the same area and comes later. *)
let[@def] rec some_same (g : feature) (l : feature list) : bool = match l with [] -> false | f :: rest -> (f.area = g.area && g.place < f.place) || some_same g rest
let rec (how_many_up @ total) (l : feature list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> how_many_up r

let rec (insert_counts @ total) (f : feature) (l : {l : feature list | not (is_in f l)}) (g : feature) :
    {u : unit | let r = insert f l in how_many r = 1Z + how_many l && before_count g r = before_count g (f :: l) && some_same g r === some_same g (f :: l)} =
  let r = insert f l in insert_def f l; is_in_def f l; how_many_def l; how_many_def r; before_count_def g l; before_count_def g r; before_count_def g (f :: l); some_same_def g l; some_same_def g r; some_same_def g (f :: l);
  match l with
  | [] -> how_many_def []; before_count_def g []; some_same_def g []
  | h :: rest -> insert_counts f rest g; before_count_def g (f :: rest); some_same_def g (f :: rest)
(* All stand at place [i] of the list or later. *)
let[@def] rec from_place (i : t) (l : feature list) : bool = match l with [] -> true | f :: rest -> i <= f.place && from_place i rest
let rec (not_there @ total) (f : feature) (i : {i : t | f.place < i}) (l : {l : feature list | from_place i l}) : {u : unit | not (is_in f l)} =
  from_place_def i l; is_in_def f l; match l with [] -> () | g :: rest -> same_def f g; not_there f i rest
let rec (later_place @ total) (i : t) (j : {j : t | j <= i}) (l : {l : feature list | from_place i l}) : {u : unit | from_place j l} =
  from_place_def i l; from_place_def j l; match l with [] -> () | _ :: rest -> later_place i j rest
let rec (large_from @ total) (least_ : t) (i : t) (c : cell list) : {u : unit | from_place i (large least_ i c)} =
  let r = large least_ i c in large_def least_ i c; from_place_def i r; match c with [] -> () | _ :: rest -> large_from least_ (i + 1Z) rest; later_place (i + 1Z) i (large least_ (i + 1Z) rest)
let rec (order_counts @ total) (least_ : t) (i : t) (c : cell list) (g : feature) :
    {u : unit | let l = large least_ i c in let r = in_order l in how_many r = how_many l && before_count g r = before_count g l && some_same g r === some_same g l} =
  let l = large least_ i c in large_def least_ i c; in_order_def l; how_many_def l; before_count_def g l; some_same_def g l;
  match c with
  | [] -> ()
  | x :: rest ->
    let more = large least_ (i + 1Z) rest in order_counts least_ (i + 1Z) rest g;
    (match x.v with
     | Some area -> if least_ <= area then begin
         let f = { area; place = i } in large_from least_ (i + 1Z) rest; not_there f (i + 1Z) more; order_told more f; let s = in_order more in insert_counts f s g; before_count_def g (f :: s); some_same_def g (f :: s) end else ()
     | None -> ())

(* {1 The list and the places} *)

(* Of a large feature that stands in the list from number [i] on. *)
let rec (large_is @ total) (l : word list) (least_ : {v : t | v = number_at l 1Z}) (i : t) (c : {c : cell list | stand l (3Z + 2Z * i) c}) (g : feature) :
    {u : unit | let r = large least_ i c in how_many r = large_count l (3Z + 2Z * i) (3Z + 2Z * i + 2Z * count c)
      && (not (is_in g r) || (i <= g.place && g.place < i + count c && is_large l (3Z + 2Z * g.place) && number_at l (3Z + 2Z * g.place) = g.area))} =
  let p = 3Z + 2Z * i in let stop = p + 2Z * count c in let r = large least_ i c in
  large_def least_ i c; stand_def l p c; count_def c; count_up c; how_many_def r; large_count_def l p stop; is_in_def g r;
  match c with
  | [] -> ()
  | x :: rest -> count_up rest; is_at_def l p x; is_large_def l p; large_is l least_ (i + 1Z) rest g; (match x.v with Some area -> same_def g { area; place = i } | None -> ())
let rec (counts_are @ total) (l : word list) (least_ : {v : t | v = number_at l 1Z}) (i : t) (c : {c : cell list | stand l (3Z + 2Z * i) c}) (g : {g : feature | least_ <= g.area && g.area = number_at l (3Z + 2Z * g.place)}) :
    {u : unit | let r = large least_ i c in let p = 3Z + 2Z * i in let stop = p + 2Z * count c in let q = 3Z + 2Z * g.place in before_count g r = ahead l q p stop && some_same g r === same_behind l q p stop} =
  let p = 3Z + 2Z * i in let stop = p + 2Z * count c in let r = large least_ i c in let q = 3Z + 2Z * g.place in
  large_def least_ i c; stand_def l p c; count_def c; count_up c; before_count_def g r; some_same_def g r; ahead_def l q p stop; same_behind_def l q p stop; is_ahead_def l p q;
  match c with
  | [] -> ()
  | x :: rest -> count_up rest; is_at_def l p x; counts_are l least_ (i + 1Z) rest g; (match x.v with Some area -> is_before_def { area; place = i } g | None -> ())

(* {1 The list in its order} *)

let rec (none_before @ total) (f : feature) (l : {l : feature list | rising (f :: l)}) : {u : unit | before_count f l = 0Z} =
  rising_def (f :: l); before_count_def f l; match l with [] -> () | g :: rest -> one_of f g; rising_def l; rising_def (f :: rest); (match rest with [] -> () | h :: _ -> through f g h); none_before f rest
(* A later one with the same area: then the next one has it as well. *)
let rec (next_same @ total) (f : feature) (l : {l : feature list | rising (f :: l)}) : {u : unit | some_same f l === (match l with [] -> false | g :: _ -> f.area = g.area)} =
  rising_def (f :: l); some_same_def f l;
  match l with [] -> () | g :: rest -> is_before_def f g; rising_def l; rising_def (f :: rest); (match rest with [] -> some_same_def f [] | h :: _ -> through f g h; is_before_def g h); next_same f rest

let[@def] rec nth (l : feature list) (n : t) : feature = match l with [] -> { area = 0Z; place = 0Z } | f :: rest -> if n <= 1Z then f else nth rest (n - 1Z)
let rec (nth_in @ total) (l : feature list) (n : {n : t | 1Z <= n && n <= how_many l}) : {u : unit | is_in (nth l n) l} =
  nth_def l n; how_many_def l; let f = nth l n in is_in_def f l; match l with [] -> () | g :: rest -> same_def f g; if n <= 1Z then () else nth_in rest (n - 1Z)
let rec (nth_counts @ total) (l : {l : feature list | rising l}) (n : {n : t | 1Z <= n && n <= how_many l}) : {u : unit | let f = nth l n in before_count f l = n - 1Z && is_cut n l === some_same f l} =
  nth_def l n; how_many_def l; rising_def l; is_cut_def n l; let f = nth l n in before_count_def f l; some_same_def f l;
  match l with
  | [] -> ()
  | g :: rest -> if n <= 1Z then begin one_of f g; none_before f rest; next_same f rest end else begin nth_counts rest (n - 1Z); nth_in rest (n - 1Z); least g rest f; is_before_def g f end
let rec (cut_short @ total) (l : feature list) (n : {n : t | n <= 0Z || how_many l <= n}) : {u : unit | not (is_cut n l)} =
  is_cut_def n l; how_many_def l; match l with [] -> () | _ :: rest -> how_many_def []; how_many_up rest; cut_short rest (n - 1Z); (match rest with [] -> () | _ :: more -> how_many_def rest; how_many_up more)

let rec (places_are @ total) (l : feature list) (n : t) (a : t option list) (o : {o : t | 0Z <= o && tail a o === first_places n l}) (k : {k : t | 1Z <= k && k <= n && k <= how_many l}) :
    {u : unit | out a (o + k - 1Z) === Some (nth l k).place} =
  first_places_def n l; how_many_def l; nth_def l k; tail_step a o; match l with [] -> () | _ :: rest -> if k <= 1Z then () else places_are rest (n - 1Z) a (o + 1Z) (k - 1Z)
[@@decreases if k <= 0Z then 0Z else k]
let rec (places_size @ total) (l : feature list) (n : {n : t | 0Z <= n}) : {u : unit | size (first_places n l) = smaller n (how_many l)} =
  first_places_def n l; how_many_def l; how_many_up l; smaller_def n (how_many l); size_def (first_places n l);
  match l with [] -> () | _ :: rest -> how_many_up rest; if n <= 0Z then () else begin places_size rest (n - 1Z); smaller_def (n - 1Z) (how_many rest) end

(* {1 The answer} *)

type found = { l : word list; c : cell list; s : feature list }
let[@def] is_found (x : found) : bool @ ghost = ghost_ (
  stand x.l 5Z x.c && count x.c = number_at x.l 4Z && amount x.l = 5Z + 2Z * count x.c && x.s === in_order (large (number_at x.l 1Z) 1Z x.c))
let (chosen_is @ total) (x : {x : found | is_found x}) (k : {k : t | 1Z <= k && k <= how_many x.s}) :
    {u : unit | let f = nth x.s k in is_chosen x.l k f.place && is_cut k x.s === same_behind x.l (3Z + 2Z * f.place) 5Z (amount x.l)} =
  is_found_def x; let l = x.l in let least_ = number_at l 1Z in let f = nth x.s k in let r = large least_ 1Z x.c in
  order_rises r; nth_counts x.s k; nth_in x.s k; order_told r f; large_is l least_ 1Z x.c f; is_large_def l (3Z + 2Z * f.place); counts_are l least_ 1Z x.c f; order_counts least_ 1Z x.c f; is_chosen_def l k f.place
let rec (chosen_told @ total) (x : {x : found | is_found x}) (n : t) (a : {a : t option list | tail a 9Z === first_places n x.s}) (j : {j : t | 1Z <= j}) (last : {k : t | k <= n && k <= how_many x.s}) :
    {u : unit | chosen_say x.l a j last} =
  chosen_say_def x.l a j last; if last < j then () else begin places_are x.s n a 9Z j; is_none_def a (8Z + j); value_def a (8Z + j); chosen_is x j; chosen_told x n a (j + 1Z) last end
[@@decreases if last < j then 0Z else last - j + 1Z]

let (features_told @ total) (x : {x : found | is_found x}) (a : {a : t option list | tail a 1Z === chosen (number_at x.l 2Z) x.c x.s && number_at x.l 3Z <> 0Z && 0Z <= number_at x.l 2Z}) : {u : unit | largest_says x.l a} =
  is_found_def x; let l = x.l in let n = number_at l 2Z in let least_ = number_at l 1Z in let c = x.c in let s = x.s in let stop = amount l in
  chosen_def n c s; largest_says_def l a; let places = first_places n s in let v4 = one_if (is_cut n s) in let r4 = put (known v4) places in let r3 = put (known (count c - knowns c)) r4 in let r2 = put (known (how_many s)) r3 in
  put_told a 1Z (known (count c)) r2; put_told a 3Z (known (how_many s)) r3; put_told a 5Z (known (count c - knowns c)) r4; put_told a 7Z (known v4) places; put_def (known v4) places; tail_size a 7Z; size_def (tail a 7Z); size_def (Some (known v4).why :: places);
  let g = nth s 1Z in order_counts least_ 1Z c g; large_is l least_ 1Z c g; folds_are l 5Z c;
  how_many_up s; let all = how_many s in places_size s n; let last = smaller n all in smaller_def n all; chosen_told x n a 1Z last;
  over_def 0Z (count c); over_def 0Z all; over_def 0Z (count c - knowns c); over_def 0Z v4; over_told a 1Z 0Z (count c); over_told a 3Z 0Z all; over_told a 5Z 0Z (count c - knowns c); over_told a 7Z 0Z v4;
  let behind = same_behind l (3Z + 2Z * value a (8Z + last)) 5Z stop in flag_is (1Z <= last && behind); flag_is (is_cut n s);
  (if 1Z <= last then begin places_are s n a 9Z last; value_def a (8Z + last); chosen_is x last end else ());
  if n <= 0Z || all < n then begin cut_short s n; cut_short s all end else ()

let (largest_told @ total) (l : word list) :
    {u : unit | let a = largest_reply l in settled (largest_question l) (largest_argument l) (largest_size l) (largest_range l) (largest_says l a) a} =
  let a = largest_reply l in
  settled_def (largest_question l) (largest_argument l) (largest_size l) (largest_range l) (largest_says l a) a;
  largest_reply_def l; largest_question_def l; largest_argument_def l; largest_size_def l; largest_range_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z;
  match l with
  | _ :: least_ :: top :: there :: n :: rest ->
    word_is l 3Z; word_is l 4Z; amount_rest l 5Z; amount_up rest; argument_is l 1Z 0Z 100_000_000_000_000Z; argument_is l 2Z 0Z 1_000_000Z;
    if largest_question l then begin
      let n = number_at l 4Z in let c = cells_of rest in cells_are l 5Z n 0Z 100_000_000_000_000Z;
      if largest_argument l || largest_size l || largest_range l then () else begin
        if number_at l 3Z = 0Z then begin
          largest_says_def l a; no_features_def (); missing_def 1Z; let f = missing 1Z in let r4 = put f [] in let r3 = put f r4 in let r2 = put f r3 in
          put_told a 1Z f r2; put_told a 3Z f r3; put_told a 5Z f r4; put_told a 7Z f []; tail_size a 7Z; put_def f []; size_def (tail a 7Z); size_def [ Some f.why ];
          over_def 1Z 0Z; over_told a 1Z 1Z 0Z; over_told a 3Z 1Z 0Z; over_told a 5Z 1Z 0Z; over_told a 7Z 1Z 0Z
        end else begin let x = { l; c; s = in_order (large (number_at l 1Z) 1Z c) } in is_found_def x; features_told x a end end
    end else ()
  | _ -> ()

(* {1 No other answer} *)

(* Of two different cells one is in front of the other, and then it has fewer in front of itself. *)
let rec (ahead_more @ total) (l : word list) (q : t) (r : {r : t | why l r = 0Z && is_ahead l r q}) (p : t) (stop : t) :
    {u : unit | ahead l r p stop <= ahead l q p stop && (not (p <= r && r < stop && (r - p) mod 2Z = 0Z) || ahead l r p stop < ahead l q p stop)} =
  ahead_def l q p stop; ahead_def l r p stop; if stop <= p then () else begin is_ahead_def l p q; is_ahead_def l p r; is_ahead_def l r q; ahead_more l q r (p + 2Z) stop end
[@@decreases if p < stop then stop - p else 0Z]
let (chosen_one @ total) (l : {l : word list | largest_question l}) (j : t) (x : {x : t | is_chosen l j x}) (y : {y : t | is_chosen l j y}) : {u : unit | x = y} =
  largest_question_def l; is_chosen_def l j x; is_chosen_def l j y; let q = 3Z + 2Z * x in let r = 3Z + 2Z * y in is_large_def l q; is_large_def l r; is_ahead_def l r q; is_ahead_def l q r;
  if is_ahead l r q then ahead_more l q r 5Z (amount l) else if is_ahead l q r then ahead_more l r q 5Z (amount l) else ()
let rec (chosen_same @ total) (l : {l : word list | largest_question l}) (a : t option list) (b : t option list) (j : {j : t | 1Z <= j && same_before a b (8Z + j)})
    (last : {k : t | j - 1Z <= k && chosen_say l a j k && chosen_say l b j k}) : {u : unit | same_before a b (9Z + last)} =
  chosen_say_def l a j last; chosen_say_def l b j last;
  if last < j then () else begin
    let o = 8Z + j in chosen_one l j (value a o) (value b o); is_none_def a o; is_none_def b o; value_def a o; value_def b o; same_before_def a b (o + 1Z); chosen_same l a b (j + 1Z) last end
[@@decreases if last < j then 0Z else last - j + 1Z]
let rec (large_up @ total) (l : word list) (p : t) (stop : t) : {u : unit | 0Z <= large_count l p stop} = large_count_def l p stop; if stop <= p then () else large_up l (p + 2Z) stop
[@@decreases if p < stop then stop - p else 0Z]
(* From place 9 on both are alike by themselves. *)
let rec (chosen_apart @ total) (l : {l : word list | largest_question l}) (a : t option list) (b : t option list) (j : {j : t | 1Z <= j}) (last : {k : t | j <= k && chosen_say l a j k && chosen_say l b j k}) :
    {u : unit | value a (8Z + last) = value b (8Z + last)} =
  chosen_say_def l a j last; chosen_say_def l b j last; if last = j then chosen_one l j (value a (8Z + j)) (value b (8Z + j)) else chosen_apart l a b (j + 1Z) last
[@@decreases if last < j then 0Z else last - j + 1Z]
let (largest_one @ total) (l : {l : word list | largest_question l && not (largest_argument l)}) (a : {a : t option list | gives a 0Z 0Z && largest_says l a}) (b : {b : t option list | gives b 0Z 0Z && largest_says l b}) : {u : unit | a === b} =
  largest_says_def l a; largest_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z;
  largest_argument_def l; argument_is l 2Z 0Z 1_000_000Z;
  let stop = amount l in let all = large_count l 5Z stop in let last = smaller (number_at l 2Z) all in smaller_def (number_at l 2Z) all; large_up l 5Z stop;
  if number_at l 3Z = 0Z then begin figure_more a b 1Z 1Z 0Z; figure_more a b 3Z 1Z 0Z; figure_more a b 5Z 1Z 0Z; figure_more a b 7Z 1Z 0Z; same_list a b end
  else begin
    (if 1Z <= last then chosen_apart l a b 1Z last else ());
    figure_more a b 1Z 0Z (number_at l 4Z); figure_more a b 3Z 0Z all; figure_more a b 5Z 0Z (number_at l 4Z - known_count l 5Z stop);
    figure_more a b 7Z 0Z (flag (1Z <= last && same_behind l (3Z + 2Z * value a (8Z + last)) 5Z stop)); chosen_same l a b 1Z last; same_list a b end
