(* What [entry_of] and [with_more] of crop_spec.ml mean, item by item. An item is named by its place in the list, from 1. *)
open Bigint
open Crop_spec

let[@def] rec size (l : item option list) : t = match l with [] -> 0Z | _ :: rest -> size rest + 1Z
let rec (size_0 @ total) (l : item option list) : {o : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: rest -> size_0 rest
let[@def] rec item_at (l : item option list) (j : t) : item option = match l with [] -> None | a :: rest -> if j <= 1Z then a else item_at rest (j - 1Z)
let[@def] rec from_place (l : item option list) (j : t) : item option list = if j <= 1Z then l else match l with [] -> [] | _ :: rest -> from_place rest (j - 1Z)
let rec (from_step @ total) (l : item option list) (j : {j : t | 1Z <= j}) :
    {o : unit | match from_place l j with [] -> size l < j && item_at l j === None | a :: rest -> j <= size l && a === item_at l j && from_place l (j + 1Z) === rest} =
  from_place_def l j; from_place_def l (j + 1Z); item_at_def l j; size_def l; size_0 l;
  match l with [] -> () | _ :: rest -> size_0 rest; if j <= 1Z then from_place_def rest 1Z else from_step rest (j - 1Z)

(* {1 Which of two items comes first}  All numbers are at least the one for missing, so the larger number does. *)

let[@def] fair (a : item) : bool = missing () <= a.r1 && missing () <= a.r2 && missing () <= a.r3
let[@def] rec all_fair (l : item option list) : bool = match l with [] -> true | None :: rest -> all_fair rest | Some a :: rest -> fair a && all_fair rest
let rec (fair_at @ total) (l : {l : item option list | all_fair l}) (j : t) : {o : unit | match item_at l j with None -> true | Some a -> fair a} =
  all_fair_def l; item_at_def l j; match l with [] -> () | _ :: rest -> if j <= 1Z then () else fair_at rest (j - 1Z)
(* The item [a] at place [j] comes before the item [b] at place [k]. *)
let[@def] beats (a : item) (j : t) (b : item) (k : t) : bool =
  b.r1 < a.r1 || (a.r1 = b.r1 && (b.r2 < a.r2 || (a.r2 = b.r2 && (b.r3 < a.r3 || (a.r3 = b.r3 && j < k)))))
let (goes_first_is @ total) (a : {a : item | fair a}) (j : t) (b : {b : item | fair b}) (k : {k : t | j < k}) : {o : unit | goes_first a b === beats a j b k && goes_first a b === not (beats b k a j)} =
  goes_first_def a b; beats_def a j b k; beats_def b k a j; fair_def a; fair_def b; missing_def (); larger_def a.r1 b.r1; larger_def a.r2 b.r2; larger_def a.r3 b.r3
let (over_two @ total) (a : item) (i : t) (b : item) (j : t) (c : item) (k : {k : t | beats a i b j && not (beats c k b j)}) : {o : unit | not (beats c k a i)} = beats_def a i b j; beats_def c k b j; beats_def c k a i
let (one_beats @ total) (a : item) (j : t) (b : item) (k : {k : t | j <> k}) : {o : unit | beats a j b k === not (beats b k a j)} = beats_def a j b k; beats_def b k a j

(* {1 The items of a key from a place on} *)

let[@def transparent] has_key (l : item option list) (k : t) (j : t) : bool = match item_at l j with None -> false | Some a -> a.key = k
(* No item of the key at the places [j] to the end comes before the item at place [p]. *)
let[@def] rec none_before (l : item option list) (k : t) (b : item) (p : t) (j : t) : bool =
  if j <= size l then (match item_at l j with None -> true | Some a -> a.key <> k || j = p || not (beats a j b p)) && none_before l k b p (j + 1Z) else true
[@@decreases if j <= size l then size l + 1Z - j else 0Z]
let[@def] rec how_many (l : item option list) (k : t) (j : t) : t = if j <= size l then how_many l k (j + 1Z) + (if has_key l k j then 1Z else 0Z) else 0Z
[@@decreases if j <= size l then size l + 1Z - j else 0Z]
let rec (how_many_0 @ total) (l : item option list) (k : t) (j : t) : {o : unit | 0Z <= how_many l k j} = how_many_def l k j; if j <= size l then how_many_0 l k (j + 1Z) else ()
[@@decreases if j <= size l then size l + 1Z - j else 0Z]
let rec (still_none @ total) (l : item option list) (k : t) (a : item) (i : t) (b : item) (p : {p : t | beats a i b p}) (j : {j : t | none_before l k b p j && p < j || none_before l k b p j && j <= p && has_key l k p && item_at l p === Some b}) :
    {o : unit | none_before l k a i j} =
  none_before_def l k b p j; none_before_def l k a i j;
  if j <= size l then begin
    (match item_at l j with None -> () | Some c -> if j = p then (beats_def a i b p; beats_def b p a i) else if c.key <> k then () else over_two a i b p c j);
    still_none l k a i b p (j + 1Z) end else ()
[@@decreases if j <= size l then size l + 1Z - j else 0Z]

let rec (nothing_before @ total) (l : item option list) (k : t) (b : item) (p : t) (j : {j : t | how_many l k j = 0Z}) : {o : unit | none_before l k b p j} =
  how_many_def l k j; none_before_def l k b p j; if j <= size l then begin how_many_0 l k (j + 1Z); nothing_before l k b p (j + 1Z) end else ()
[@@decreases if j <= size l then size l + 1Z - j else 0Z]

(* The item that is taken for a key, among those from [i] on. *)
let[@def] taken_from (l : item option list) (k : t) (i : t) (e : entry option) : bool @ ghost = ghost_ (
  match e with
  | None -> how_many l k i = 0Z
  | Some e -> i <= e.place && e.place <= size l && item_at l e.place === Some e.best && e.best.key = k && none_before l k e.best e.place i && e.many = how_many l k i && 1Z <= e.many)
let rec (entry_is @ total) (l : {l : item option list | all_fair l}) (k : t) (i : {i : t | 1Z <= i}) : {o : unit | taken_from l k i (entry_of k (from_place l i) i)} =
  let r = from_place l i in let e = entry_of k r i in
  from_step l i; entry_of_def k r i; how_many_def l k i; taken_from_def l k i e;
  match r with
  | [] -> ()
  | a :: rest ->
    let later = entry_of k rest (i + 1Z) in
    entry_is l k (i + 1Z); taken_from_def l k (i + 1Z) later; fair_at l i; how_many_0 l k (i + 1Z);
    (match later with Some f -> none_before_def l k f.best f.place i; fair_at l f.place | None -> ());
    (match a with
     | None -> ()
     | Some a ->
       if a.key = k then begin
         with_item_def i a later; none_before_def l k a i i;
         match later with
         | None -> nothing_before l k a i (i + 1Z)
         | Some f -> goes_first_is a i f.best f.place; if goes_first a f.best then still_none l k a i f.best f.place (i + 1Z) else ()
       end else ())
[@@decreases let r = size l in if i <= r then r + 1Z - i else 0Z]

(* {1 The item that is taken is the one that no other of its key comes before} *)

let rec (not_before @ total) (l : item option list) (k : t) (b : item) (p : t) (from : t) (j : {j : t | none_before l k b p from && from <= j && j <= size l && j <> p}) (a : {a : item | item_at l j === Some a && a.key = k}) : {o : unit | not (beats a j b p)} =
  none_before_def l k b p from; if from = j then () else not_before l k b p (from + 1Z) j a
[@@decreases j - from]
let rec (is_there @ total) (l : item option list) (k : t) (i : t) (j : {j : t | i <= j && j <= size l && has_key l k j}) : {o : unit | 1Z <= how_many l k i} =
  how_many_def l k i; how_many_0 l k (i + 1Z); if i = j then () else is_there l k (i + 1Z) j
[@@decreases j - i]
let (taken_is @ total) (l : {l : item option list | all_fair l}) (j : {j : t | 1Z <= j && j <= size l}) (a : {a : item | item_at l j === Some a}) :
    {o : unit | match entry_of a.key l 1Z with None -> false | Some e -> (e.place = j) === none_before l a.key a j 1Z && (e.place <> j || e.best === a)} =
  let k = a.key in let e = entry_of k l 1Z in entry_is l k 1Z; from_place_def l 1Z; taken_from_def l k 1Z e; is_there l k 1Z j;
  match e with None -> () | Some e -> if e.place = j then () else begin
    not_before l k e.best e.place 1Z j a; one_beats a j e.best e.place; if none_before l k a j 1Z then not_before l k a j 1Z e.place e.best else () end

(* {1 Keys that come more than once}  Each is counted at its last item but one by [with_more], and at its second item here. *)

(* The items with the key at the places from [i] up to and without [j]. *)
let[@def] rec so_far (l : item option list) (k : t) (i : t) (j : t) : t = if i < j then so_far l k i (j - 1Z) + (if has_key l k (j - 1Z) then 1Z else 0Z) else 0Z
[@@decreases if i < j then j - i else 0Z]
let[@def] rec seconds (l : item option list) (i : t) (j : t) : t =
  if j <= size l then seconds l i (j + 1Z) + (match item_at l j with None -> 0Z | Some a -> if so_far l a.key i j = 1Z then 1Z else 0Z) else 0Z
[@@decreases if j <= size l then size l + 1Z - j else 0Z]
let rec (so_far_0 @ total) (l : item option list) (k : t) (i : t) (j : t) : {o : unit | 0Z <= so_far l k i j} = so_far_def l k i j; if i < j then so_far_0 l k i (j - 1Z) else ()
[@@decreases if i < j then j - i else 0Z]
let rec (one_sooner @ total) (l : item option list) (k : t) (i : t) (j : {j : t | i < j}) : {o : unit | so_far l k i j = so_far l k (i + 1Z) j + (if has_key l k i then 1Z else 0Z)} =
  so_far_def l k i j; so_far_def l k (i + 1Z) j; so_far_def l k i i; if j = i + 1Z then () else one_sooner l k i (j - 1Z)
[@@decreases j - i]
(* What it changes when the count begins one place later. *)
let rec (seconds_shift @ total) (l : item option list) (i : t) (j : {j : t | i < j}) :
    {o : unit | seconds l i j = seconds l (i + 1Z) j + (match item_at l i with None -> 0Z | Some a ->
        let c = so_far l a.key (i + 1Z) j in let m = how_many l a.key j in (if c = 0Z && 1Z <= m then 1Z else 0Z) - (if c <= 1Z && 2Z <= c + m then 1Z else 0Z))} =
  seconds_def l i j; seconds_def l (i + 1Z) j;
  (match item_at l i with None -> () | Some a -> how_many_def l a.key j; how_many_0 l a.key (j + 1Z); so_far_0 l a.key (i + 1Z) j; so_far_def l a.key (i + 1Z) (j + 1Z));
  if j <= size l then begin (match item_at l j with None -> () | Some b -> one_sooner l b.key i j); seconds_shift l i (j + 1Z) end else ()
[@@decreases if j <= size l then size l + 1Z - j else 0Z]
let rec (with_more_is @ total) (l : {l : item option list | all_fair l}) (i : {i : t | 1Z <= i}) : {o : unit | with_more (from_place l i) = seconds l i i} =
  let r = from_place l i in from_step l i; with_more_def r; seconds_def l i i;
  match r with [] -> () | a :: rest ->
    with_more_is l (i + 1Z); seconds_shift l i (i + 1Z);
    (match a with None -> () | Some a ->
      so_far_def l a.key i i; so_far_def l a.key (i + 1Z) (i + 1Z); entry_is l a.key (i + 1Z); taken_from_def l a.key (i + 1Z) (entry_of a.key rest (i + 1Z)); Picks.many_same a.key rest (i + 1Z) 1Z; how_many_0 l a.key (i + 1Z))
[@@decreases let r = size l in if i <= r then r + 1Z - i else 0Z]
