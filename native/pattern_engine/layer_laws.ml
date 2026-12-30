(* The villages of a watershed and their amounts: layers_spec.ml finds in the lines that were read what patterns_plain.ml says of places. *)
open Bigint
open Word_spec
open Cell_spec
open Layers_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Reduce_spec
open Plain
open Pattern_plain
open Lines_plain
open Patterns_plain
open Place_laws
open Stand_laws

let (alike_is @ total) (l : word list) (p : t) (q : t) : {u : unit | same_word (word_at l p) (word_at l q) === alike l p q} = same_word_def (word_at l p) (word_at l q); alike_def l p q; word_is l p; word_is l q
let (alike_self @ total) (l : word list) (p : t) : {u : unit | alike l p p} = alike_def l p p

(* {1 The lists of villages} *)

let rec (entries_alike @ total) (l : word list) (p : t) (q : t) (a : {a : word list | Latest_laws.words_stand l p a}) (b : {b : word list | Latest_laws.words_stand l q b && words a = words b}) : {u : unit | same_entries a b === all_alike l p q (words a)} =
  Latest_laws.words_stand_def l p a; Latest_laws.words_stand_def l q b; words_def a; words_def b; same_entries_def a b; all_alike_def l p q (words a);
  match a, b with [], [] -> () | _ :: a, _ :: b -> amount_up a; amount_up b; alike_is l p q; entries_alike l (p + 1Z) (q + 1Z) a b | [], _ :: b -> amount_up b | _ :: a, [] -> amount_up a
let rec (longer @ total) (a : word list) (b : {b : word list | words a <> words b}) : {u : unit | not (same_entries a b)} = words_def a; words_def b; same_entries_def a b; match a, b with _ :: a, _ :: b -> longer a b | _ -> ()
let (bags_alike @ total) (l : word list) (p : t) (q : t) (a : {a : bag | is_bag l p a}) (b : {b : bag | is_bag l q b}) : {u : unit | same_bag a b === same_lists l p q} =
  is_bag_def l p a; is_bag_def l q b; same_bag_def a b; same_lists_def l p q; alike_def l (p + 1Z) (q + 1Z); word_is l (p + 1Z); word_is l (q + 1Z); all_alike_def l (p + 2Z) (q + 2Z) 0Z;
  match a, b with Full x, Full y -> if words x = words y then entries_alike l (p + 2Z) (q + 2Z) x y else longer x y | _ -> ()
let rec (all_self @ total) (l : word list) (p : t) (n : t) : {u : unit | all_alike l p p n} = all_alike_def l p p n; if n <= 0Z then () else begin alike_self l p; all_self l (p + 1Z) (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let (list_self @ total) (l : word list) (p : t) : {u : unit | same_lists l p p} = same_lists_def l p p; alike_self l (p + 1Z); all_self l (p + 2Z) (number_at l (p + 1Z))

(* The lists of watershed [k] among the lines from place [p] on. *)
let rec (home_is @ total) (l : word list) (k : {k : t | 1Z <= k}) (p : {p : t | 0Z <= p}) (x : {x : list_line list | list_lines_here l p x}) :
    {u : unit | let h = list_home l k p (how_many_list_lines x) in 0Z <= how_many_list_lines x && (match bags_at k x with [] -> h = -1Z | b :: _ -> 0Z <= h && is_bag l h b)} =
  list_lines_here_def l p x; how_many_list_lines_def x; bags_at_def k x; list_home_def l k p (how_many_list_lines x);
  match x with
  | [] -> ()
  | c :: more -> is_list_line_def l p c; is_bag_def l p c.bag; is_key_def k c.watershed; word_is l p; word_is l (p + 1Z); list_end_def l p; home_is l k (list_end l p) more
let rec (others_are @ total) (l : word list) (k : {k : t | 1Z <= k}) (q : t) (b : {b : bag | is_bag l q b}) (p : t) (x : {x : list_line list | list_lines_here l p x}) :
    {u : unit | all_same_bags b (bags_at k x) === not (other_list l k q p (how_many_list_lines x)) && 0Z <= how_many_list_lines x} =
  let y = bags_at k x in list_lines_here_def l p x; how_many_list_lines_def x; bags_at_def k x; other_list_def l k q p (how_many_list_lines x); all_same_bags_def b y;
  match x with
  | [] -> ()
  | c :: more -> is_list_line_def l p c; is_key_def k c.watershed; word_is l p; bags_alike l q p b c.bag; others_are l k q b (list_end l p) more
let (list_is @ total) (l : word list) (x : {x : lists | lists_here l (lists_at l) x && 0Z <= lists_at l}) (k : {k : t | 1Z <= k}) :
    {u : unit | let q = home_of l k in match list_at x k with
      | Unlisted r -> r <> 0Z && list_why l k = r
      | Listed a -> list_why l k = 0Z && 0Z <= words a && list_end l q = q + 2Z + words a && Latest_laws.words_stand l (q + 2Z) a} =
  lists_here_def l (lists_at l) x; list_at_def x k; list_why_def l k; home_of_def l k; how_many_lists_def l; let q = home_of l k in list_end_def l q; word_is l (q + 1Z);
  match x with
  | No_lists -> ()
  | Lists y -> let p = lists_at l + 2Z in home_is l k p y;
    (match bags_at k y with [] -> () | b :: rest -> others_are l k q b p y; is_bag_def l q b; all_same_bags_def b (b :: rest); list_self l q; bags_alike l q q b b)

(* {1 The amount of a village} *)

let rec (value_home_is @ total) (l : word list) (k : {k : t | 1Z <= k}) (p : {p : t | 0Z <= p}) (x : {x : value_line list | value_lines_here l p x}) :
    {u : unit | let h = value_home l k p (how_many_value_lines x) in 0Z <= how_many_value_lines x && (match amounts_at k x with [] -> h = -1Z | v :: _ -> 0Z <= h && v === word_at l (h + 1Z))} =
  value_lines_here_def l p x; how_many_value_lines_def x; amounts_at_def k x; value_home_def l k p (how_many_value_lines x);
  match x with [] -> () | c :: more -> is_key_def k c.village; word_is l p; value_home_is l k (p + 2Z) more
let rec (other_values_are @ total) (l : word list) (k : {k : t | 1Z <= k}) (q : t) (p : t) (x : {x : value_line list | value_lines_here l p x}) :
    {u : unit | all_same_words (word_at l (q + 1Z)) (amounts_at k x) === not (other_value l k q p (how_many_value_lines x)) && 0Z <= how_many_value_lines x} =
  let y = amounts_at k x in value_lines_here_def l p x; how_many_value_lines_def x; amounts_at_def k x; other_value_def l k q p (how_many_value_lines x); all_same_words_def (word_at l (q + 1Z)) y;
  match x with [] -> () | c :: more -> is_key_def k c.village; word_is l p; alike_is l (q + 1Z) (p + 1Z); other_values_are l k q (p + 2Z) more
let (amount_is @ total) (l : word list) (p : {p : t | 0Z <= p}) (x : {x : values | is_values l p x}) (k : {k : t | 1Z <= k}) :
    {u : unit | let c = amount_of x k in c.why = amount_why l p k && (c.why <> 0Z || num c = number_at l (amount_place l p k))} =
  is_values_def l p x; amount_of_def x k; amount_why_def l p k; amount_place_def l p k; let c = amount_of x k in num_def c; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match x with
  | No_layer -> ()
  | Layer y ->
    value_home_is l k (p + 2Z) y; let q = value_home l k (p + 2Z) (how_many_value_lines y) in
    (match amounts_at k y with
     | [] -> ()
     | v :: rest -> other_values_are l k q (p + 2Z) y; all_same_words_def v (v :: rest); alike_self l (q + 1Z); alike_is l (q + 1Z) (q + 1Z); word_is l (q + 1Z); argument_is l (q + 1Z) 1Z 1Z; known_def (number v))

let rec (layer_there @ total) (l : word list) (p : {p : t | 0Z <= p}) (x : {x : values list | layers_here l p x}) (v : {v : t | 1Z <= v && v <= how_many_layers x}) : {u : unit | let q = layers_end l p (v - 1Z) in 0Z <= q && is_values l q (values_at x v)} =
  layers_here_def l p x; how_many_layers_def x; values_at_def x v; layers_end_def l p (v - 1Z);
  match x with
  | [] -> ()
  | c :: more -> if v = 1Z then () else begin is_values_def l p c; layer_end_def l p; (match c with No_layer -> () | Layer y -> value_home_is l 1Z (p + 2Z) y); layer_there l (layer_end l p) more (v - 1Z) end

(* {1 The villages that fulfil a condition}  Its words stand at place [c]. *)

type asked_at = { l : word list; c : t; p : t; op : t; limit : Pattern_spec.fraction; x : values }
let[@def] is_asked_at (q : asked_at) : bool @ ghost = ghost_ (
  0Z <= q.p && is_values q.l q.p q.x && 1Z <= q.op && q.op <= 6Z && q.op = number_at q.l (q.c + 1Z) && q.limit.Pattern_spec.up = number_at q.l (q.c + 2Z) && q.limit.Pattern_spec.down = number_at q.l (q.c + 3Z))
let[@def] passes (q : asked_at) (v : t) : bool = amount_why q.l q.p v = 0Z && fulfils q.l q.c (number_at q.l (amount_place q.l q.p v)) 1Z
let (compared @ total) (q : {q : asked_at | is_asked_at q}) (top : t) (under : t) : {u : unit | Pattern_spec.compares q.op { Pattern_spec.up = top; down = under } q.limit === fulfils q.l q.c top under} =
  is_asked_at_def q; Pattern_spec.compares_def q.op { Pattern_spec.up = top; down = under } q.limit; fulfils_def q.l q.c top under; holds_is q.op (top * q.limit.Pattern_spec.down) (q.limit.Pattern_spec.up * under)
let (village_is @ total) (q : {q : asked_at | is_asked_at q}) (v : {v : t | 1Z <= v}) :
    {u : unit | let e = as_value (exactly (amount_of q.x v)) in e.Pattern_spec.r = amount_why q.l q.p v && (match e.Pattern_spec.f with Some f -> Pattern_spec.compares q.op f q.limit === passes q v | None -> not (passes q v))} =
  is_asked_at_def q; amount_is q.l q.p q.x v; let c = amount_of q.x v in exactly_def c; as_value_def (exactly c); passes_def q v; compared q (num c) 1Z
(* Villages that were met before and do not pass, or whose amounts are known. *)
let[@def] rec none_passes (q : asked_at) (l : t list) : bool @ ghost = ghost_ (match l with [] -> true | v :: more -> not (passes q v) && none_passes q more)
let[@def] rec all_known (q : asked_at) (l : t list) : bool @ ghost = ghost_ (match l with [] -> true | v :: more -> amount_why q.l q.p v = 0Z && all_known q more)
let rec (met_before @ total) (q : asked_at) (v : t) (l : {l : t list | seen_in v l}) : {u : unit | (not (none_passes q l) || not (passes q v)) && (not (all_known q l) || amount_why q.l q.p v = 0Z)} =
  seen_in_def v l; none_passes_def q l; all_known_def q l; match l with [] -> () | w :: more -> if v = w then () else met_before q v more
let rec (some_village @ total) (q : {q : asked_at | is_asked_at q}) (seen : {s : t list | none_passes q s}) (i : t) (a : {a : word list | Latest_laws.words_stand q.l i a}) :
    {u : unit | Pattern_spec.some_holds q.op q.limit (amounts_of q.x (different seen a)) === one_fulfils q.l q.c q.p i (i + words a)} =
  Latest_laws.words_stand_def q.l i a; words_def a; different_def seen a; let d = different seen a in let e = amounts_of q.x d in amounts_of_def q.x d; Pattern_spec.some_holds_def q.op q.limit e; one_fulfils_def q.l q.c q.p i (i + words a);
  match a with
  | [] -> ()
  | w :: more ->
    amount_up more; argument_is q.l i 1Z 1Z; let v = number w in passes_def q v;
    if v < 1Z then some_village q seen (i + 1Z) more
    else if seen_in v seen then begin met_before q v seen; some_village q seen (i + 1Z) more end
    else begin village_is q v; if passes q v then () else begin none_passes_def q (v :: seen); some_village q (v :: seen) (i + 1Z) more end end
let rec (first_village @ total) (q : {q : asked_at | is_asked_at q}) (seen : {s : t list | all_known q s}) (i : t) (a : {a : word list | Latest_laws.words_stand q.l i a}) :
    {u : unit | Pattern_spec.first_unknown (amounts_of q.x (different seen a)) = first_silent q.l q.p i (i + words a)} =
  Latest_laws.words_stand_def q.l i a; words_def a; different_def seen a; let d = different seen a in let e = amounts_of q.x d in amounts_of_def q.x d; Pattern_spec.first_unknown_def e; first_silent_def q.l q.p i (i + words a);
  match a with
  | [] -> ()
  | w :: more ->
    amount_up more; argument_is q.l i 1Z 1Z; let v = number w in let later = first_silent q.l q.p (i + 1Z) (i + words a) in or_else_def (amount_why q.l q.p v) later; or_else_def 0Z later;
    if v < 1Z then first_village q seen (i + 1Z) more
    else if seen_in v seen then begin met_before q v seen; first_village q seen (i + 1Z) more end
    else begin village_is q v; if amount_why q.l q.p v = 0Z then begin all_known_def q (v :: seen); first_village q (v :: seen) (i + 1Z) more end else () end
