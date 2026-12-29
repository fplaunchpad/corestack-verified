(* Section 10, the answer: the cuts grow, the label of each value says whether it is wanted, no two neighbours are alike, and no other list of cuts does this. *)
open Bigint
open Basic_spec
open Profile_spec
open Plain
open Plain_laws
open Plain_profile
open Profile_laws

(* {1 Growing lists} *)

let[@def] rec growing (l : t list) : bool = match l with [] -> true | v :: rest -> (match rest with [] -> true | w :: _ -> v < w) && growing rest
let[@def] rec all_above (p : t) (l : t list) : bool = match l with [] -> true | v :: rest -> p < v && all_above p rest
let rec (above_more @ total) (p : t) (q : {q : t | q <= p}) (l : {l : t list | all_above p l}) : {u : unit | all_above q l} = all_above_def p l; all_above_def q l; match l with [] -> () | _ :: rest -> above_more p q rest
let rec (grown_above @ total) (v : t) (l : {l : t list | growing (v :: l)}) : {u : unit | all_above v l && growing l} =
  growing_def (v :: l); all_above_def v l; match l with [] -> () | w :: rest -> grown_above w rest; above_more w v rest
let rec (above_in @ total) (p : t) (l : {l : t list | all_above p l}) (v : t) : {u : unit | not (is_in v l) || p < v} = all_above_def p l; is_in_def v l; match l with [] -> () | _ :: rest -> above_in p rest v
let (grow_front @ total) (v : t) (l : {l : t list | growing l && all_above v l}) : {u : unit | growing (v :: l)} = growing_def (v :: l); all_above_def v l
(* No number of the list is behind [x] and up to [y]. *)
let[@def] rec none_in (x : t) (y : t) (l : t list) : bool = match l with [] -> true | v :: rest -> (v <= x || y < v) && none_in x y rest
let rec (placed_told @ total) (v : t) (l : {l : t list | growing l}) (p : t) (x : t) (y : t) :
    {u : unit | let m = placed v l in growing m && all_above p m === (p < v && all_above p l) && none_in x y m === ((v <= x || y < v) && none_in x y l) && amount m <= amount l + 1Z} =
  placed_def v l; let m = placed v l in growing_def l; growing_def m; all_above_def p l; all_above_def p m; none_in_def x y l; none_in_def x y m; amount_def l; amount_def m;
  match l with [] -> growing_def []; all_above_def p []; none_in_def x y []; amount_def ([] : t list) | w :: rest ->
    if v < w then begin if p < v then (grown_above w rest; if p < w then above_more w p rest else ()) else () end
    else if v = w then () else begin placed_told v rest p x y; grown_above w rest; placed_told v rest w x y; grow_front w (placed v rest) end
let rec (limits_told @ total) (l : form list) (p : t) (x : t) (y : {y : t | x <= y}) :
    {u : unit | let m = limits l in growing m && amount m <= 2Z * amount l && (not (none_in x y m) || is_wanted l x === is_wanted l y) && (not (all_above p m) || is_wanted l p === wanted_below l)} =
  limits_def l; growing_def []; amount_def l; is_wanted_def l x; is_wanted_def l y; is_wanted_def l p; wanted_below_def l; amount_def ([] : t list);
  match l with [] -> () | f :: rest -> limits_told rest p x y; wants_def f x; wants_def f y; wants_def f p; let more = limits rest in
    match f with Below a | From a -> placed_told a more p x y | Span (a, b) -> placed_told b more p x y; placed_told a (placed b more) p x y | Alone _ | Unread -> ()

(* {1 Labels} *)

(* The label of [x], where [now] is that of the values below the first cut, and it changes at each. *)
let[@def] rec label_at (now : bool) (cuts : t list) (x : t) : bool = match cuts with [] -> now | c :: rest -> if x < c then now else label_at (not now) rest x
let (label_below @ total) (now : bool) (cuts : t list) (x : {x : t | all_above x cuts}) : {u : unit | label_at now cuts x === now} = label_at_def now cuts x; all_above_def x cuts
(* The label changes exactly at the cuts. *)
let rec (cut_changes @ total) (now : bool) (cuts : {l : t list | growing l}) (x : t) : {u : unit | is_in x cuts === not (label_at now cuts x === label_at now cuts (x - 1Z))} =
  is_in_def x cuts; label_at_def now cuts x; label_at_def now cuts (x - 1Z);
  match cuts with [] -> () | c :: rest -> grown_above c rest; cut_changes (not now) rest x; if x = c then begin above_more c (x - 1Z) rest; label_below (not now) rest x end else if x < c then above_in c rest x else ()
(* Every limit is up to [p] or in [l]. *)
let[@def] rec covered (all : t list) (p : t) (l : t list) : bool = match all with [] -> true | e :: rest -> (e <= p || is_in e l) && covered rest p l
let rec (covered_next @ total) (all : t list) (p : t) (v : t) (l : {l : t list | covered all p (v :: l) && p < v}) : {u : unit | covered all v l} =
  covered_def all p (v :: l); covered_def all v l; match all with [] -> () | e :: rest -> is_in_def e (v :: l); covered_next rest p v l
let rec (covered_none @ total) (all : t list) (p : t) (l : {l : t list | covered all p l}) (y : {y : t | all_above y l}) : {u : unit | none_in p y all} =
  covered_def all p l; none_in_def p y all; match all with [] -> () | e :: rest -> above_in y l e; covered_none rest p l y
let rec (covered_more @ total) (all : t list) (p : t) (v : t) (l : {l : t list | covered all p l}) : {u : unit | covered all p (v :: l)} =
  covered_def all p l; covered_def all p (v :: l); match all with [] -> () | e :: rest -> is_in_def e (v :: l); covered_more rest p v l
let rec (covered_all @ total) (all : t list) (p : t) : {u : unit | covered all p all} =
  covered_def all p all; match all with [] -> () | e :: rest -> is_in_def e all; covered_all rest p; covered_more rest p e rest

let rec (changes_told @ total) (l : form list) (now : bool) (later : {m : t list | growing m}) (p : {p : t | all_above p later && now === is_wanted l p && covered (limits l) p later}) (x : t) :
    {u : unit | let c = changes l now later in growing c && all_above p c && amount c <= amount later && (x < p || label_at now c x === is_wanted l x)} =
  changes_def l now later; growing_def []; all_above_def p later; amount_def later; let c = changes l now later in label_at_def now c x; all_above_def p c;
  (if x < p then () else begin if all_above x later then begin covered_none (limits l) p later x; limits_told l p p x end else () end);
  match later with [] -> all_above_def x [] | v :: rest ->
    let next = is_wanted l v in grown_above v rest; covered_next (limits l) p v rest; changes_told l next rest v x; above_more v p (changes l next rest); all_above_def x later;
    (if x < v then begin above_more v x rest end else ());
    if (if now then next else not next) then begin if x < v then begin above_more v x c; label_below now c x end else () end
    else begin grow_front v (changes l next rest); amount_def c end
(* A number that is below all of a list, and not above [x]. *)
let rec (some_below @ total) (l : t list) (x : t) : {p : t | p <= x && all_above p l} =
  ghost_ (all_above_def x l); match l with [] -> x | v :: rest -> let p = some_below rest x in let q = if p < v then p else v - 1Z in ghost_ (above_more p q rest; all_above_def q l); q

let[@def] profile_cuts (l : form list) : t list = changes l (wanted_below l) (limits l)
(* The cuts grow, and the label of each value says whether it is wanted. *)
let (labels_right @ total) (l : form list) (x : t) : {u : unit | growing (profile_cuts l) && amount (profile_cuts l) <= 2Z * amount l && label_at (wanted_below l) (profile_cuts l) x === is_wanted l x} =
  let m = limits l in let p = some_below m x in profile_cuts_def l; limits_told l p p p; covered_all m p; changes_told l (wanted_below l) m p x
let (change_is @ total) (l : form list) (x : t) : {u : unit | is_in x (profile_cuts l) === not (is_wanted l x === is_wanted l (x - 1Z))} =
  labels_right l x; labels_right l (x - 1Z); cut_changes (wanted_below l) (profile_cuts l) x

(* {1 No other list of cuts} *)

let rec (same_members @ total) (a : {l : t list | growing l}) (b : {l : t list | growing l}) (differs : (x : t) -> {u : unit | is_in x a === is_in x b}) : {u : unit | a === b} =
  match a, b with
  | [], [] -> ()
  | v :: _, [] -> differs v; is_in_def v a; is_in_def v []
  | [], w :: _ -> differs w; is_in_def w b; is_in_def w []
  | v :: r, w :: s ->
    grown_above v r; grown_above w s; differs v; differs w; is_in_def v a; is_in_def w b; is_in_def v b; is_in_def w a; above_in v r w; above_in w s v;
    let next (x : t) : {u : unit | is_in x r === is_in x s} = differs x; is_in_def x a; is_in_def x b; above_in v r x; above_in w s x in same_members r s next
(* A growing list of cuts, with a label below the first, that gives each value the label that says whether it is wanted, is that of the answer. *)
let (cuts_only @ total) (l : form list) (now : bool) (cuts : {c : t list | growing c}) (right : (x : t) -> {u : unit | label_at now cuts x === is_wanted l x}) : {u : unit | cuts === profile_cuts l && now === wanted_below l} =
  labels_right l 0Z; let c = profile_cuts l in
  let same (x : t) : {u : unit | is_in x cuts === is_in x c} = cut_changes now cuts x; change_is l x; right x; right (x - 1Z) in
  same_members cuts c same;
  let p = some_below cuts 0Z in right p; labels_right l p; label_below now cuts p; label_below (wanted_below l) (profile_cuts l) p

(* {1 The second statement} *)

let (holds_is @ total) (f : form) (x : t) : {u : unit | holds_value f x === wants f x} = holds_value_def f x; wants_def f x; is_range_def f; lower_limit_def f; upper_limit_def f
let rec (some_holds_is @ total) (l : form list) (x : t) : {u : unit | some_holds l x === is_wanted l x} = some_holds_def l x; is_wanted_def l x; match l with [] -> () | f :: rest -> holds_is f x; some_holds_is rest x
let (is_change_is @ total) (l : form list) (x : t) : {u : unit | is_change l x === is_in x (profile_cuts l)} = is_change_def l x; some_holds_is l x; some_holds_is l (x - 1Z); change_is l x

let[@def transparent] behind_past (past : t option) (v : t) : bool = match past with None -> true | Some p -> p < v
let[@def transparent] at_most_maybe (r : t option) (v : t) : bool = match r with None -> false | Some c -> c <= v
let (better_told @ total) (l : form list) (past : t option) (v : t option) (best : t option) :
    {u : unit | let r = better l past v best in (match best with None -> true | Some b -> at_most_maybe r b) && (match v with None -> true | Some v -> not (is_change l v && behind_past past v) || at_most_maybe r v)
      && (r === best || (match r with None -> false | Some c -> is_change l c && behind_past past c))} = better_def l past v best
let rec (placed_in @ total) (v : t) (l : t list) (x : t) : {u : unit | is_in x (placed v l) === (x = v || is_in x l)} =
  placed_def v l; is_in_def x l; is_in_def x (placed v l); is_in_def x []; match l with [] -> () | w :: rest -> placed_in v rest x
let rec (is_limit_in @ total) (l : form list) (v : t) : {u : unit | is_in v (limits l) === (match l with [] -> false | f :: rest -> lower_limit f === Some v || upper_limit f === Some v || is_in v (limits rest))} =
  limits_def l; is_in_def v []; match l with [] -> () | f :: rest -> lower_limit_def f; upper_limit_def f; is_limit_in rest v; let more = limits rest in
    match f with Below a | From a -> placed_in a more v | Span (a, b) -> placed_in b more v; placed_in a (placed b more) v | Alone _ | Unread -> ()
let rec (next_told @ total) (all : form list) (past : t option) (l : form list) (v : t) :
    {u : unit | let r = next_change all past l in (not (is_in v (limits l) && is_change all v && behind_past past v) || at_most_maybe r v) && (match r with None -> true | Some c -> is_change all c && behind_past past c)} =
  next_change_def all past l; is_limit_in l v;
  match l with [] -> () | f :: rest ->
    next_told all past rest v; let a = next_change all past rest in let b = better all past (upper_limit f) a in better_told all past (upper_limit f) a; better_told all past (lower_limit f) b
let rec (in_changes @ total) (l : form list) (now : bool) (m : t list) (x : t) : {u : unit | not (is_in x (changes l now m)) || is_in x m} =
  changes_def l now m; is_in_def x m; is_in_def x (changes l now m); match m with [] -> () | v :: rest -> let next = is_wanted l v in in_changes l now rest x; in_changes l next rest x
let (cut_is_limit @ total) (l : form list) (x : t) : {u : unit | not (is_in x (profile_cuts l)) || is_in x (limits l)} = profile_cuts_def l; in_changes l (wanted_below l) (limits l) x
(* [d] are the cuts of [c] behind [past]. *)
let[@def] rec suffix (c : t list) (past : t option) (d : t list) : bool @ ghost =
  ghost_ (match past with None -> c === d | Some p -> (match c with [] -> d === [] | v :: rest -> if v <= p then suffix rest past d else c === d))
let rec (suffix_told @ total) (c : {c : t list | growing c}) (past : t option) (d : {d : t list | suffix c past d}) (x : t) :
    {u : unit | growing d && (match past with None -> true | Some p -> all_above p d) && is_in x d === (is_in x c && behind_past past x) && amount d <= amount c} =
  ghost_ (suffix_def c past d); is_in_def x c; amount_def c; growing_def [];
  match past with None -> () | Some p ->
    (match c with [] -> all_above_def p [] | v :: rest -> grown_above v rest; if v <= p then suffix_told rest past d x else begin above_more v p rest; all_above_def p c; above_in v rest x end)
let rec (suffix_next @ total) (c : {c : t list | growing c}) (past : t option) (v : t) (d : {d : t list | suffix c past (v :: d)}) : {u : unit | suffix c (Some v) d} =
  ghost_ (suffix_def c past (v :: d); suffix_def c (Some v) d);
  match c with [] -> () | w :: rest ->
    grown_above w rest;
    match past with
    | None -> ghost_ (suffix_def rest (Some v) d); all_above_def v rest; ()
    | Some p -> if w <= p then begin suffix_next rest past v d; suffix_told c past (v :: d) v; is_in_def v (v :: d) end else begin ghost_ (suffix_def rest (Some v) d); all_above_def v rest end
let rec (cuts_are @ total) (l : form list) (past : t option) (d : {d : t list | suffix (profile_cuts l) past d}) (n : {n : t | amount d <= n}) : {u : unit | cuts_behind l past n === d} =
  let c = profile_cuts l in labels_right l 0Z; suffix_told c past d 0Z; cuts_behind_def l past n; amount_def d; amount_is d; let r = next_change l past l in
  match d with
  | [] -> next_told l past l 0Z; (match r with None -> () | Some v -> is_change_is l v; suffix_told c past d v; is_in_def v [])
  | v :: rest ->
    amount_is rest; next_told l past l v; suffix_told c past d v; is_in_def v d; is_change_is l v; cut_is_limit l v; suffix_next c past v rest; cuts_are l (Some v) rest (n - 1Z);
    (match r with None -> () | Some w -> is_change_is l w; suffix_told c past d w; is_in_def w d; grown_above v rest; above_in v rest w)
[@@decreases if n <= 0Z then 0Z else n]
let rec (labels_are @ total) (l : form list) (now : bool) (m : t list) : {u : unit | let c = changes l now m in labels_of now c === one_if now :: labels_from l c} =
  changes_def l now m; let c = changes l now m in labels_of_def now c; labels_from_def l c;
  match m with [] -> () | v :: rest -> let next = is_wanted l v in labels_are l now rest; labels_are l next rest; some_holds_is l v; yes_is next
let (profile_told @ total) (text : letters) : {u : unit | profile_said text === profile_answer (forms (pieces text))} =
  profile_said_def text; profile_forms text; let l = forms (pieces text) in profile_answer_def l; let c = profile_cuts l in profile_cuts_def l; let now = wanted_below l in
  cuts_said_def l; suffix_def c None c; labels_right l 0Z; amount_is l; cuts_are l None c (2Z * amount l); labels_are l now (limits l); counted_is c (one_if now :: labels_from l c); label_at_def now c 0Z; some_holds_is l 0Z; yes_is now;
  match c with [] -> () | v :: rest -> labels_right l (v - 1Z); label_at_def now c (v - 1Z); some_holds_is l (v - 1Z)
