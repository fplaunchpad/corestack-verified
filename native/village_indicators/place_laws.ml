(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and each part of the question stands at the place that is said here.
   The words from place [i] on are [rest_at l i]. *)
open Bigint
open Cell_spec
open Question_spec
open Plain

let[@def] rec rest_at (l : word list) (i : t) : word list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : word list) : {u : unit | 0Z <= amount l && words l = amount l} = amount_def l; words_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (step @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with
      | [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z && not (odd_at l i)
      | w :: r -> i < amount l && number_at l i = number w && odd_at l i === is_odd w && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; odd_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | w :: r -> amount_up r; number_def w; is_odd_def w; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let rec (amount_rest @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (rest_at l i) = amount l - i} =
  rest_at_def l i; amount_def l; match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then () else amount_rest r (i - 1Z)

(* {1 Words, numbers and values from a place on} *)

let[@def] rec stand (l : word list) (i : t) (a : word list) : bool @ ghost = ghost_ (
  match a with [] -> true | w :: r -> number_at l i = number w && odd_at l i === is_odd w && stand l (i + 1Z) r)
let[@def] rec nums (l : word list) (i : t) (a : t list) : bool = match a with [] -> true | v :: r -> number_at l i = v && nums l (i + 1Z) r
let[@def] rec vals (l : word list) (i : t) (a : value list) : bool @ ghost = ghost_ (
  match a with [] -> true | v :: r -> v === (if number_at l i = gone () then Blank else Num (number_at l i)) && vals l (i + 1Z) r)
let[@def] rec many (a : value list) : t = match a with [] -> 0Z | _ :: r -> 1Z + many r

let rec (split_is @ total) (n : {n : t | 0Z <= n}) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) :
    {u : unit | match split n (rest_at l i) with Short -> amount l < i + n | Split (a, b) -> i + n <= amount l && b === rest_at l (i + n) && stand l i a && words a = n} =
  let r = rest_at l i in split_def n r; step l i; stand_def l i []; words_def [];
  if n = 0Z then () else
    match r with [] -> () | w :: rest ->
      split_is (n - 1Z) l (i + 1Z);
      (match split (n - 1Z) rest with Split (a, _) -> stand_def l i (w :: a); words_def (w :: a) | Short -> ())
[@@decreases n]
let rec (stand_is @ total) (l : word list) (i : t) (a : {a : word list | stand l i a}) :
    {u : unit | nums l i (numbers a) && length (numbers a) = words a && vals l i (values_of a) && many (values_of a) = words a && some_odd a === some_odd_word l i (i + words a)} =
  let n = words a in stand_def l i a; numbers_def a; values_of_def a; words_def a; amount_up a; some_odd_def a; nums_def l i (numbers a); vals_def l i (values_of a); many_def (values_of a);
  length_def (numbers a); some_odd_word_def l i (i + n);
  match a with [] -> () | w :: r -> amount_up r; value_of_def w; stand_is l (i + 1Z) r

(* {1 Lines and layers} *)

let[@def] line_stands (l : word list) (p : t) (f : t) (x : line) : bool @ ghost = ghost_ (
  x.key = number_at l p && x.odd === some_odd_word l p (behind_line l p f)
  && (if f < 0Z then
        (match x.fields with
         | [ Blank ] -> number_at l (p + 1Z) = gone ()
         | [ Entries e ] -> 0Z <= number_at l (p + 1Z) && length e = number_at l (p + 1Z) && nums l (p + 2Z) e
         | _ -> false)
      else vals l (p + 1Z) x.fields && many x.fields = f))
let (line_is @ total) (f : t) (l : word list) (p : {p : t | 0Z <= p && p < amount l}) :
    {u : unit | match line_of f (rest_at l p) with No_line -> behind_line l p f = -1Z | Line (x, b) -> let next = behind_line l p f in p < next && next <= amount l && b === rest_at l next && line_stands l p f x} =
  let r = rest_at l p in let next = behind_line l p f in
  step l p; step l (p + 1Z); line_of_def f r; behind_line_def l p f; some_odd_word_def l p next; some_odd_word_def l (p + 1Z) next; some_odd_word_def l (p + 2Z) next;
  match r with
  | [] -> ()
  | key :: r ->
    if 0Z <= f then begin split_is f l (p + 1Z); match split f r with Short -> () | Split (a, b) -> stand_is l (p + 1Z) a; (match line_of f (key :: r) with Line (x, _) -> line_stands_def l p f x | No_line -> ()) end
    else match r with
      | [] -> ()
      | c :: r ->
        number_def c; is_odd_def c; number_def key; is_odd_def key;
        (match c with None -> () | Some n -> if 0Z <= n then begin split_is n l (p + 2Z); match split n r with Short -> () | Split (a, _) -> stand_is l (p + 2Z) a end else ());
        (match line_of f (key :: c :: r) with Line (x, _) -> line_stands_def l p f x | No_line -> ())

let[@def] rec lines_stand (l : word list) (p : t) (f : t) (xs : line list) : bool @ ghost = ghost_ (
  match xs with [] -> true | x :: rest -> p < behind_line l p f && behind_line l p f <= amount l && line_stands l p f x && lines_stand l (behind_line l p f) f rest)
let rec (lines_are @ total) (f : t) (m : {m : t | 0Z <= m}) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match lines_of f m (rest_at l p) with
      | No_lines -> behind_lines l p f m = -1Z
      | Lines_of (xs, b) -> let next = behind_lines l p f m in p <= next && next <= amount l && b === rest_at l next && lines_stand l p f xs && how_many xs = m} =
  let r = rest_at l p in lines_of_def f m r; behind_lines_def l p f m; how_many_def []; lines_stand_def l p f [];
  if m = 0Z then () else begin
    step l p; line_of_def f r; behind_line_def l p f; amount_up l;
    if p = amount l then () else begin
      line_is f l p;
      match line_of f r with
      | No_line -> ()
      | Line (x, _) ->
        let next = behind_line l p f in lines_are f (m - 1Z) l next;
        (match lines_of f m r with Lines_of (xs, _) -> how_many_def xs; lines_stand_def l p f xs | No_lines -> ())
    end end
[@@decreases m]
let[@def] layer_stands (l : word list) (p : t) (f : t) (layer : layer) : bool @ ghost = ghost_ (
  0Z <= p && match layer with
  | Absent -> number_at l p = 0Z
  | Lines xs -> number_at l p = 1Z && number_at l (p + 1Z) = how_many xs && lines_stand l (p + 2Z) f xs)
let (layer_is @ total) (f : t) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match layer_of f (rest_at l p) with
      | No_layer -> behind_layer l p f = -1Z
      | Layer (x, b) -> let next = behind_layer l p f in p < next && next <= amount l && b === rest_at l next && layer_stands l p f x} =
  let r = rest_at l p in step l p; step l (p + 1Z); layer_of_def f r; behind_layer_def l p f; layer_stands_def l p f Absent;
  match r with
  | [] -> ()
  | w :: r ->
    number_def w; is_odd_def w;
    (match r with
     | [] -> ()
     | c :: r -> number_def c; is_odd_def c;
       (match c with None -> () | Some m -> if 0Z <= m then begin lines_are f m l (p + 2Z); match lines_of f m r with Lines_of (xs, _) -> layer_stands_def l p f (Lines xs) | No_lines -> () end else ()))

(* {1 A question} *)

let[@def] stands (l : word list) (q : question) : bool @ ghost = ghost_ (
  let v (i : t) = number_at l i in
  match q with
  | Villages s ->
    v 0Z = 3Z && s.of_ = v 1Z && s.over = v 2Z && s.gaps = v 3Z && s.w = v 4Z && 1Z <= v 5Z && length s.asked = v 5Z && nums l 6Z s.asked
    && layer_stands l (lists_from l) (-1Z) s.lists && layer_stands l (distances_from l) 4Z s.distances && layer_stands l (animals_from l) 2Z s.animals && layer_stands l (people_from l) 1Z s.people
  | Features s -> v 0Z = 4Z && s.s = v 1Z && s.w = v 2Z && s.odd_w === odd_at l 2Z && layer_stands l 3Z 2Z s.layer
  | Heights s -> v 0Z = 5Z && s.gaps = v 1Z && s.weigh = v 2Z && s.w = v 3Z && s.odd_w === odd_at l 3Z && layer_stands l 4Z 3Z s.heights && layer_stands l (areas_from l) 1Z s.areas
  | Panchayats s ->
    v 0Z = 6Z && nums l 2Z s.ours && length s.ours = v 1Z && 0Z <= v 1Z && s.odd === some_odd_word l 2Z (source_from l - 1Z)
    && 0Z <= v (source_from l - 1Z) && lines_stand l (source_from l) 1Z s.source && how_many s.source = v (source_from l - 1Z) && behind_lines l (source_from l) 1Z (how_many s.source) = amount l)

let (last_is @ total) (f : t) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match last_layer f (rest_at l p) with None -> behind_layer l p f <> amount l | Some x -> behind_layer l p f = amount l && layer_stands l p f x} =
  last_layer_def f (rest_at l p); layer_is f l p; match layer_of f (rest_at l p) with No_layer -> amount_up l | Layer (_, _) -> step l (behind_layer l p f)
(* Nothing stands behind a place that there is not. *)
let (no_layer @ total) (l : word list) (p : {p : t | p < 0Z || amount l <= p}) (f : t) : {u : unit | behind_layer l p f = -1Z} = behind_layer_def l p f

let (villages_stand @ total) (l : {l : word list | number_at l 0Z = 3Z && 1Z <= amount l}) : {u : unit | match read_villages (rest_at l 1Z) with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  read_villages_def (rest_at l 1Z); is_question_def l; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; amount_up l;
  lists_from_def l; distances_from_def l; animals_from_def l; people_from_def l;
  let p1 = lists_from l in let p2 = distances_from l in let p3 = animals_from l in let p4 = people_from l in
  (if p1 < 0Z || amount l <= p1 then no_layer l p1 (-1Z) else ()); (if p2 < 0Z || amount l <= p2 then no_layer l p2 4Z else ()); (if p3 < 0Z || amount l <= p3 then no_layer l p3 2Z else ()); (if p4 < 0Z || amount l <= p4 then no_layer l p4 1Z else ());
  match rest_at l 1Z with
  | of_ :: over :: gaps :: w :: q :: r ->
    number_def of_; number_def over; number_def gaps; number_def w; number_def q; is_odd_def q;
    let n = number_at l 5Z in
    if odd_at l 5Z || n < 1Z then ()
    else begin
      split_is n l 6Z;
      match split n r with
      | Short -> ()
      | Split (asked, r) ->
        stand_is l 6Z asked; layer_is (-1Z) l p1;
        (match layer_of (-1Z) r with
         | No_layer -> ()
         | Layer (_, r) ->
           layer_is 4Z l p2;
           (match layer_of 4Z r with
            | No_layer -> ()
            | Layer (_, r) ->
              layer_is 2Z l p3;
              (match layer_of 2Z r with No_layer -> () | Layer (_, _) -> last_is 1Z l p4; (match read_villages (rest_at l 1Z) with Some q -> stands_def l q | None -> ()))))
    end
  | _ -> ()
let (features_stand @ total) (l : {l : word list | number_at l 0Z = 4Z && 1Z <= amount l}) : {u : unit | match read_features (rest_at l 1Z) with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  read_features_def (rest_at l 1Z); is_question_def l; step l 1Z; step l 2Z; amount_up l; (if amount l <= 3Z then no_layer l 3Z 2Z else ());
  match rest_at l 1Z with
  | s :: w :: _ -> number_def s; number_def w; is_odd_def w; last_is 2Z l 3Z; (match read_features (rest_at l 1Z) with Some q -> stands_def l q | None -> ())
  | _ -> ()
let (heights_stand @ total) (l : {l : word list | number_at l 0Z = 5Z && 1Z <= amount l}) : {u : unit | match read_heights (rest_at l 1Z) with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  read_heights_def (rest_at l 1Z); is_question_def l; step l 1Z; step l 2Z; step l 3Z; amount_up l; areas_from_def l;
  let p = areas_from l in (if amount l <= 4Z then no_layer l 4Z 3Z else ()); (if p < 0Z || amount l <= p then no_layer l p 1Z else ());
  match rest_at l 1Z with
  | gaps :: weigh :: w :: r ->
    number_def gaps; number_def weigh; number_def w; is_odd_def w; layer_is 3Z l 4Z;
    (match layer_of 3Z r with No_layer -> () | Layer (_, _) -> last_is 1Z l p; (match read_heights (rest_at l 1Z) with Some q -> stands_def l q | None -> ()))
  | _ -> ()
let (panchayats_stand @ total) (l : {l : word list | number_at l 0Z = 6Z && 1Z <= amount l}) : {u : unit | match read_panchayats (rest_at l 1Z) with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  read_panchayats_def (rest_at l 1Z); is_question_def l; step l 1Z; amount_up l; source_from_def l;
  match rest_at l 1Z with
  | [] -> ()
  | n :: r ->
    number_def n; is_odd_def n; let n = number_at l 1Z in
    if odd_at l 1Z || n < 0Z then ()
    else begin
      split_is n l 2Z; let i = 2Z + n in
      match split n r with
      | Short -> ()
      | Split (ours, r) ->
        stand_is l 2Z ours; step l i;
        (match r with
         | [] -> ()
         | m :: r ->
           number_def m; is_odd_def m; let m = number_at l i in
           if odd_at l i || m < 0Z then ()
           else begin
             lines_are 1Z m l (i + 1Z);
             match lines_of 1Z m r with
             | No_lines -> ()
             | Lines_of (_, _) -> step l (behind_lines l (i + 1Z) 1Z m); (match read_panchayats (rest_at l 1Z) with Some q -> stands_def l q | None -> ())
           end)
    end

let (read_stands @ total) (l : word list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let kind = number_at l 0Z in read_def l; is_question_def l; rest_at_def l 0Z; amount_def l; amount_up l; step l 0Z;
  match l with
  | [] -> ()
  | w :: _ ->
    number_def w; is_odd_def w;
    if kind = 3Z then villages_stand l else if kind = 4Z then features_stand l else if kind = 5Z then heights_stand l else if kind = 6Z then panchayats_stand l else ()
