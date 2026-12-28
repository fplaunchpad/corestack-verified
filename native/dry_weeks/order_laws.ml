(* The order of the causes, and the two lists of an answer: what rule_spec.ml puts in order is what plain.ml says of the answer. *)
open Bigint
open Rule_spec
open Plain
open Place_laws
open Window_laws

(* {1 The order as one number}  The smaller number comes first. *)

let[@def] rank (all : cause list) (c : cause) : t =
  (((-4Z * times c all - c.cls) * 10Z + trigger_place c) * 4Z + level_place c.of_vci) * 16Z + 4Z * level_place c.of_mai + level_place c.of_sown
type good = {c : cause | is_good c}
let (rank_is @ total) (all : cause list) (a : good) (b : good) :
    {u : unit | before all a b === (rank all a < rank all b) && same_cause a b === (rank all a = rank all b) && before all a b === goes_first (traits_from a) (times a all) (traits_from b) (times b all)} =
  is_good_def a; is_good_def b; rank_def all a; rank_def all b; before_def all a b; same_cause_def a b; trigger_place_def a; trigger_place_def b;
  level_place_def a.of_vci; level_place_def a.of_mai; level_place_def a.of_sown; level_place_def b.of_vci; level_place_def b.of_mai; level_place_def b.of_sown;
  let x = traits_from a in let y = traits_from b in
  traits_from_def a; traits_from_def b; goes_first_def x (times a all) y (times b all); trigger_turn_def x; trigger_turn_def y;
  level_turn_def x.t_vci; level_turn_def x.t_mai; level_turn_def x.t_sown; level_turn_def y.t_vci; level_turn_def y.t_mai; level_turn_def y.t_sown
let rec (times_same @ total) (a : cause) (b : {b : cause | same_cause a b}) (l : cause list) : {u : unit | times a l = times b l} =
  times_def a l; times_def b l; match l with [] -> () | c :: rest -> same_cause_def a b; same_cause_def a c; same_cause_def b c; times_same a b rest

(* {1 Lists in order} *)

let[@def] rec has (c : cause) (l : cause list) : bool = match l with [] -> false | d :: rest -> same_cause c d || has c rest
(* Each is good, comes before the next, and is among [all]. *)
let[@def] rec ordered (all : cause list) (l : cause list) : bool =
  match l with [] -> true | c :: rest -> is_good c && 1Z <= times c all && (match rest with [] -> true | d :: _ -> rank all c < rank all d) && ordered all rest

(* Nothing in the list comes before its first. *)
let rec (above @ total) (all : cause list) (c : cause) (rest : {r : cause list | ordered all (c :: r)}) (x : {x : good | has x rest}) : {u : unit | rank all c < rank all x} =
  ordered_def all (c :: rest); has_def x rest; ordered_def all rest;
  match rest with [] -> () | d :: more -> if same_cause x d then rank_is all x d else above all d more x
let (not_above @ total) (all : cause list) (c : cause) (rest : {r : cause list | ordered all (c :: r)}) (x : {x : good | rank all x <= rank all c}) : {u : unit | not (has x rest)} =
  if has x rest then above all c rest x else ()

let rec (put_in_is @ total) (all : cause list) (c : {c : good | 1Z <= times c all}) (l : {l : cause list | ordered all l}) (x : good) :
    {u : unit | let r = put_in all c l in ordered all r && has x r === (same_cause x c || has x l) && size r = size l + (if has c l then 0Z else 1Z)
      && (match r, l with [], _ -> false | d :: _, [] -> d === c | d :: _, e :: _ -> d === c || d === e)} =
  let r = put_in all c l in
  put_in_def all c l; ordered_def all l; ordered_def all r; has_def x r; has_def x l; has_def c l; size_def l; size_def r;
  match l with
  | [] -> ordered_def all []; has_def x []; size_def []
  | d :: rest ->
    rank_is all c d; rank_is all x c; rank_is all x d;
    if same_cause c d then ()
    else if before all c d then not_above all d rest c
    else begin put_in_is all c rest x; let s = put_in all c rest in size_def s; ordered_def all s end

(* {1 The causes of the line in order} *)

let rec (later_fewer @ total) (l : t list) (second : bool) (x : traits) (w : t) (v : {v : t | w <= v}) : {u : unit | windows_with l second x v <= windows_with l second x w} =
  windows_with_def l second x w; windows_with_def l second x v; (if w < v then windows_with_def l second x (w + 1Z) else ());
  if w < v && w <= 40Z then later_fewer l second x (w + 1Z) v else ()
[@@decreases if w <= 40Z then 41Z - w else 0Z]

(* A season with its windows, and one of the two lists. *)
type season_list = { line : t list; onset_ : t; area : t; kind : kind; ws : window list }
let[@def] is_list (x : season_list) : bool = is_season x.line x.onset_ x.area && from_week x.line 19Z x.ws
let[@def] all_of (x : season_list) : cause list = causes x.kind x.onset_ x.area 19Z x.ws

let rec (in_order_is @ total) (s : {s : season_list | is_list s}) (w : t) (ws : {r : window list | from_week s.line w r}) (x : good) :
    {u : unit | let part = causes s.kind s.onset_ s.area w ws in let r = in_order (all_of s) part in ordered (all_of s) r && has x r === (1Z <= times x part) && size r = last_ones s.line (second_of s.kind) w} =
  let l = s.line in let onset = s.onset_ in let area = s.area in let kind = s.kind in let second = second_of kind in let all = all_of s in
  let part = causes kind onset area w ws in
  is_list_def s; all_of_def s; causes_def kind onset area w ws; in_order_def all part; from_week_def l w ws; how_many_def ws; times_def x part; last_ones_def l second w; second_of_def kind;
  one_if_def true; one_if_def false; ordered_def all []; has_def x []; size_def [];
  match ws with
  | [] -> ()
  | y :: rest ->
    let d = cause_of area y in let later = causes kind onset area (w + 1Z) rest in
    window_is l onset area w y rest; belongs_def l second w; of_kind_def kind d.cls; in_order_is s (w + 1Z) rest x;
    causes_are l onset area kind (w + 1Z) rest x;
    if counts onset w y && of_kind kind d.cls then begin
      in_order_is s (w + 1Z) rest d; causes_are l onset area kind (w + 1Z) rest d; causes_are l onset area kind w ws d; causes_are l onset area kind 19Z s.ws d;
      later_fewer l second (traits_from d) 19Z w; times_def d part; same_cause_def d d;
      put_in_is all d (in_order all later) x
    end else ()

(* {1 The first [n] of them} *)

let rec (size_up @ total) (l : cause list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: rest -> size_up rest
let[@def] rec last_of (c : cause) (l : cause list) : cause = match l with [] -> c | d :: rest -> last_of d rest
let rec (first_is @ total) (all : cause list) (n : {n : t | 0Z <= n}) (l : {l : cause list | ordered all l}) :
    {u : unit | let g = first n l in ordered all g && size g = (if size l <= n then size l else n) && (match g, l with [], _ -> n = 0Z || size l = 0Z | c :: _, d :: _ -> c === d | _ -> false)} =
  let g = first n l in first_def n l; ordered_def all l; ordered_def all g; size_def g; size_def l; size_up l;
  match l with [] -> () | _ :: rest -> size_up rest; if n <= 0Z then () else begin first_is all (n - 1Z) rest; ordered_def all rest end
[@@decreases n]
(* What is not given comes after the last that is. *)
let rec (left_out @ total) (all : cause list) (n : {n : t | 1Z <= n}) (l : {l : cause list | ordered all l}) (x : {x : good | has x l && not (has x (first n l))}) :
    {u : unit | match first n l with [] -> false | c :: rest -> size (first n l) = n && rank all (last_of c rest) < rank all x} =
  let g = first n l in first_def n l; ordered_def all l; has_def x l; has_def x g; size_def g; size_def [];
  match l with
  | [] -> ()
  | c :: rest ->
    last_of_def c (first (n - 1Z) rest);
    if n = 1Z then begin first_def 0Z rest; above all c rest x; last_of_def c [] end else left_out all (n - 1Z) rest x
[@@decreases n]

let rec (last_good @ total) (all : cause list) (c : cause) (l : {l : cause list | ordered all (c :: l)}) : {u : unit | is_good (last_of c l)} =
  ordered_def all (c :: l); last_of_def c l; match l with [] -> () | d :: rest -> last_good all d rest

(* {1 The numbers of a list in the answer} *)

(* Eight numbers from place [q] on. *)
let (entry_is @ total) (a : t list) (q : {q : t | 0Z <= q}) (all : cause list) (c : cause) (rest : cause list) (onto : {o : t list | rest_at a q === cause_numbers all (c :: rest) o}) :
    {u : unit | traits_at a q === traits_from c && number_at a (q + 7Z) = times c all && rest_at a (q + 8Z) === cause_numbers all rest onto && some_at a (q + 7Z)} =
  cause_numbers_def all (c :: rest) onto; traits_at_def a q; some_at_def a (q + 7Z); traits_from_def c;
  step a q; step a (q + 1Z); step a (q + 2Z); step a (q + 3Z); step a (q + 4Z); step a (q + 5Z); step a (q + 6Z); step a (q + 7Z)

let rec (given_are @ total) (s : {s : season_list | is_list s}) (a : t list) (p : {p : t | 0Z <= p}) (given : t) (j : {j : t | 0Z <= j && some_at a (entry p j - 1Z)}) (g : {g : cause list | ordered (all_of s) g && size g = given - j})
    (onto : {o : t list | rest_at a (entry p j) === cause_numbers (all_of s) g o}) (x : cause) :
    {u : unit | causes_say s.line a (second_of s.kind) p given j && rest_at a (entry p given) === onto && some_at a (entry p given - 1Z) && is_given a p given (traits_from x) j === has x g
      && (match g with [] -> true | c :: rest -> traits_at a (entry p (given - 1Z)) === traits_from (last_of c rest) && number_at a (entry p (given - 1Z) + 7Z) = times (last_of c rest) (all_of s))} =
  let l = s.line in let second = second_of s.kind in let all = all_of s in
  causes_say_def l a second p given j; is_given_def a p given (traits_from x) j; has_def x g; size_def g; ordered_def all g; entry_def p j; entry_def p (j + 1Z); entry_def p given; entry_def p (given - 1Z); size_up g;
  is_list_def s; all_of_def s;
  match g with
  | [] -> cause_numbers_def all [] onto
  | c :: rest ->
    entry_is a (entry p j) all c rest onto; size_up rest; last_of_def c rest; alike_is x c; causes_are l s.onset_ s.area s.kind 19Z s.ws c;
    given_are s a p given (j + 1Z) rest onto x;
    (match rest with [] -> size_def [] | d :: more -> size_def rest; size_up more; ordered_def all rest; rank_is all c d; entry_is a (entry p (j + 1Z)) all d more onto)
[@@decreases if j < given then given - j else 0Z]

(* The window of week [w] has a cause that is given, or one after the last. *)
let rec (none_is_left_out @ total) (s : {s : season_list | is_list s}) (a : t list) (p : {p : t | 0Z <= p && some_at a (entry p 0Z - 1Z)}) (top : {n : t | 1Z <= n && number_at s.line 6Z = n})
    (onto : {o : t list | rest_at a (entry p 0Z) === cause_numbers (all_of s) (first top (in_order (all_of s) (all_of s))) o}) (w : t) (ws : {r : window list | from_week s.line w r}) :
    {u : unit | none_left_out s.line a (second_of s.kind) p (size (first top (in_order (all_of s) (all_of s)))) w} =
  let l = s.line in let second = second_of s.kind in let all = all_of s in let r = in_order all all in let g = first top r in let given = size g in
  none_left_out_def l a second p given w; from_week_def l w ws; how_many_def ws; is_list_def s; all_of_def s;
  match ws with
  | [] -> ()
  | y :: rest ->
    let x = cause_of s.area y in
    window_is l s.onset_ s.area w y rest; none_is_left_out s a p top onto (w + 1Z) rest;
    if belongs l second w then begin
      belongs_def l second w;
      in_order_is s 19Z s.ws x; first_is all top r; causes_are l s.onset_ s.area s.kind 19Z s.ws x; causes_are l s.onset_ s.area s.kind w ws x; later_fewer l second (traits_from x) 19Z w;
      windows_with_def l second (traits_from x) w; causes_are l s.onset_ s.area s.kind (w + 1Z) rest x; alike_def (traits_from x) (traits_from x);
      given_are s a p given 0Z g onto x;
      if has x g then () else begin left_out all top r x; match g with [] -> () | c :: more -> last_good all c more; rank_is all (last_of c more) x end
    end else ()

(* A list that begins at place [p]. *)
let (list_is @ total) (s : {s : season_list | is_list s}) (a : t list) (p : {p : t | 0Z <= p}) (top : {n : t | 1Z <= n && number_at s.line 6Z = n}) (onto : {o : t list | rest_at a p === list_numbers top (all_of s) o}) :
    {u : unit | list_says s.line a (second_of s.kind) p && rest_at a (entry p (number_at a (p + 2Z))) === onto && some_at a (entry p (number_at a (p + 2Z)) - 1Z) && 0Z <= number_at a (p + 2Z)} =
  let l = s.line in let second = second_of s.kind in let all = all_of s in let r = in_order all all in let g = first top r in
  list_numbers_def top all onto; list_says_def l a second p; step a p; step a (p + 1Z); step a (p + 2Z); entry_def p 0Z; some_at_def a (p + 2Z);
  is_list_def s; all_of_def s;
  let any = { cls = 1Z; is_dry = 1Z; is_scanty = 0Z; is_low = 0Z; of_vci = 0Z; of_mai = 0Z; of_sown = 0Z } in is_good_def any;
  in_order_is s 19Z s.ws any; first_is all top r; size_up g; causes_are l s.onset_ s.area s.kind 19Z s.ws any; given_are s a p (size g) 0Z g onto any; none_is_left_out s a p top onto 19Z s.ws
