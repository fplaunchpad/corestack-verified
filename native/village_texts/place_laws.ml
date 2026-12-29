(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and each part of the question stands at the place that is said here.
   The words from place [i] on are [rest_at l i]. *)
open Bigint
open Cell_spec
open Question_spec
open Plain

let[@def] rec rest_at (l : word list) (i : t) : word list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : word list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (length_up @ total) (l : t list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: r -> length_up r
let rec (many_up @ total) (l : line list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (step @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with
      | [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z && not (odd_at l i)
      | w :: r -> i < amount l && number_at l i = number w && odd_at l i === is_odd w && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; odd_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | w :: r -> amount_up r; number_def w; is_odd_def w; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let rec (odd_gone @ total) (l : word list) (i : t) : {u : unit | not (odd_at l i) || number_at l i = gone ()} =
  odd_at_def l i; number_at_def l i; match l with [] -> () | _ :: r -> if i <= 0Z then () else odd_gone r (i - 1Z)

(* {1 Numbers from a place on} *)

let[@def] rec nums_at (l : word list) (i : t) (a : t list) : bool = match a with [] -> true | v :: r -> number_at l i = v && nums_at l (i + 1Z) r
let rec (odd_join @ total) (l : word list) (i : t) (j : {j : t | i <= j}) (k : {k : t | j <= k}) : {u : unit | some_odd l i k === (some_odd l i j || some_odd l j k)} =
  some_odd_def l i k; some_odd_def l i j; if i < j then odd_join l (i + 1Z) j k else ()
[@@decreases if i < j then j - i else 0Z]
let rec (field_at @ total) (l : word list) (i : t) (a : {a : t list | nums_at l i a}) (j : {j : t | 0Z <= j && j < length a}) : {u : unit | field a j = number_at l (i + j)} =
  nums_at_def l i a; length_def a; field_def a j; match a with [] -> () | _ :: r -> if j = 0Z then () else field_at l (i + 1Z) r (j - 1Z)

let rec (split_is @ total) (n : {n : t | 0Z <= n}) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) :
    {u : unit | match split n (rest_at l i) with
      | Short -> amount l < i + n
      | Split (a, b) -> i + n <= amount l && b === rest_at l (i + n) && nums_at l i (numbers a) && length (numbers a) = n && Question_spec.odd_among a === some_odd l i (i + n)} =
  let r = rest_at l i in split_def n r; step l i; numbers_def []; nums_at_def l i []; length_def []; Question_spec.odd_among_def []; some_odd_def l i (i + n);
  if n = 0Z then () else
    match r with [] -> () | w :: rest ->
      split_is (n - 1Z) l (i + 1Z);
      (match split (n - 1Z) rest with Split (a, _) -> let b = w :: a in numbers_def b; nums_at_def l i (numbers b); length_def (numbers b); Question_spec.odd_among_def b | Short -> ())
[@@decreases n]

(* {1 Bags, lines and tables} *)

(* The bag [b] stands at place [p]. *)
let[@def] bag_stands (l : word list) (p : t) (b : bag) : bool =
  match b with Blank -> number_at l p = gone () && behind_bag l p = p + 1Z | Full a -> number_at l p = length a && nums_at l (p + 1Z) a && behind_bag l p = p + 1Z + length a && number_at l p <> gone ()
let (bag_is @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match bag_of (rest_at l p) with
      | No_bag -> behind_bag l p = -1Z
      | Bag (b, odd, r) -> let next = behind_bag l p in p < next && next <= amount l && r === rest_at l next && bag_stands l p b && odd === some_odd l p next} =
  let r = rest_at l p in step l p; bag_of_def r; behind_bag_def l p; some_odd_def l p (behind_bag l p); some_odd_def l (p + 1Z) (p + 1Z);
  match r with
  | [] -> ()
  | w :: rest ->
    number_def w; is_odd_def w;
    (match w with
     | None -> ()
     | Some n -> bag_stands_def l p Blank; if n = m () || n < 0Z then () else begin split_is n l (p + 1Z); match split n rest with Split (a, _) -> bag_stands_def l p (Full (numbers a)) | Short -> () end)

let[@def] line_stands (l : word list) (p : t) (g : t) (h : t) (x : line) : bool @ ghost = ghost_ (
  let q = p + g in
  nums_at l p x.nums && length x.nums = g && x.odd === some_odd l p (behind_line l p g h)
  && (if h = 0Z then x.one === Blank && x.two === Blank && behind_line l p g h = q
      else if h = 1Z then bag_stands l q x.one && x.two === Blank && behind_line l p g h = behind_bag l q && q < behind_bag l q
      else bag_stands l q x.one && bag_stands l (behind_bag l q) x.two && behind_line l p g h = behind_bag l (behind_bag l q) && q < behind_bag l q && behind_bag l q < behind_line l p g h))
(* A shape: how many numbers and how many bags, and not nothing. *)
let[@def transparent] is_shape (g : t) (h : t) : bool = 0Z <= g && 0Z <= h && h <= 2Z && 1Z <= g + h
let (line_is @ total) (g : t) (h : {h : t | is_shape g h}) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match line_of g h (rest_at l p) with
      | No_line -> behind_line l p g h = -1Z
      | Line (x, r) -> let next = behind_line l p g h in p < next && next <= amount l && r === rest_at l next && line_stands l p g h x} =
  let r = rest_at l p in let q = p + g in let c = behind_bag l q in
  line_of_def g h r; behind_line_def l p g h; split_is g l p;
  match split g r with
  | Short -> ()
  | Split (_, rest) ->
    (match line_of g h r with Line (x, _) -> line_stands_def l p g h x | No_line -> ());
    if h = 0Z then ()
    else begin
      bag_is l q;
      match bag_of rest with
      | No_bag -> ()
      | Bag _ -> if h = 1Z then odd_join l p q c else begin bag_is l c; let e = behind_bag l c in if e = -1Z then () else begin odd_join l p q c; odd_join l p c e end end
    end

let[@def] rec lines_stand (l : word list) (p : t) (g : t) (h : t) (xs : line list) : bool @ ghost = ghost_ (
  match xs with [] -> true | x :: rest -> let next = behind_line l p g h in 0Z <= p && p < next && next <= amount l && line_stands l p g h x && lines_stand l next g h rest)
let rec (lines_are @ total) (g : t) (h : {h : t | is_shape g h}) (m : {m : t | 0Z <= m}) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match lines_of g h m (rest_at l p) with
      | No_lines -> behind_lines l p g h m = -1Z
      | Lines_of (xs, b) -> let next = behind_lines l p g h m in p <= next && next <= amount l && b === rest_at l next && lines_stand l p g h xs && how_many xs = m} =
  let r = rest_at l p in lines_of_def g h m r; behind_lines_def l p g h m; how_many_def []; lines_stand_def l p g h [];
  if m = 0Z then () else begin
    line_is g h l p;
    match line_of g h r with
    | No_line -> ()
    | Line (x, _) ->
      let next = behind_line l p g h in lines_are g h (m - 1Z) l next;
      (match lines_of g h m r with Lines_of (xs, _) -> how_many_def xs; lines_stand_def l p g h xs | No_lines -> ())
    end
[@@decreases m]
let[@def] layer_stands (l : word list) (p : t) (g : t) (h : t) (layer : layer) : bool @ ghost = ghost_ (
  0Z <= p && match layer with
  | Absent -> number_at l p = 0Z
  | Lines xs -> number_at l p = 1Z && number_at l (p + 1Z) = how_many xs && lines_stand l (p + 2Z) g h xs)
let (layer_is @ total) (g : t) (h : {h : t | is_shape g h}) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match layer_of g h (rest_at l p) with
      | No_layer -> behind_table l p g h = -1Z
      | Layer (x, b) -> let next = behind_table l p g h in p < next && next <= amount l && b === rest_at l next && layer_stands l p g h x} =
  let r = rest_at l p in step l p; step l (p + 1Z); layer_of_def g h r; behind_table_def l p g h; layer_stands_def l p g h Absent;
  match r with
  | [] -> ()
  | w :: r ->
    number_def w; is_odd_def w;
    (match r with
     | [] -> ()
     | c :: r -> number_def c; is_odd_def c;
       (match c with None -> () | Some m -> if 0Z <= m then begin lines_are g h m l (p + 2Z); match lines_of g h m r with Lines_of (xs, _) -> layer_stands_def l p g h (Lines xs) | No_lines -> () end else ()))

(* {1 Texts} *)

let rec (characters_are @ total) (l : word list) (i : t) (a : {a : t list | nums_at l i a}) : {u : unit | some_no_character l i (i + length a) === not (Words_spec.all_characters a)} =
  nums_at_def l i a; length_def a; length_up a; some_no_character_def l i (i + length a); Words_spec.all_characters_def a; match a with [] -> () | v :: r -> length_up r; Words_spec.is_character_def v; characters_are l (i + 1Z) r
let (text_is @ total) (l : word list) (p : t) (b : {b : bag | bag_stands l p b}) : {u : unit | some_no_character l (p + 1Z) (behind_bag l p) === not (is_text b)} =
  bag_stands_def l p b; is_text_def b; match b with Blank -> some_no_character_def l (p + 1Z) (p + 1Z) | Full a -> characters_are l (p + 1Z) a
let rec (texts_are @ total) (l : word list) (p : t) (g : t) (h : {h : t | h = 1Z || h = 2Z}) (xs : {xs : line list | lines_stand l p g h xs}) : {u : unit | some_no_text l p g h (how_many xs) === not (are_texts xs)} =
  lines_stand_def l p g h xs; how_many_def xs; some_no_text_def l p g h (how_many xs); are_texts_def xs;
  match xs with
  | [] -> ()
  | x :: rest -> many_up rest; line_stands_def l p g h x; text_is l (p + g) x.one; (if h = 2Z then text_is l (behind_bag l (p + g)) x.two else is_text_def x.two); texts_are l (behind_line l p g h) g h rest

(* {1 A question} *)

let (shapes @ total) (k : {k : t | is_kind k}) (table : {n : t | n = 1Z || n = 2Z || n = 3Z}) :
    {u : unit | numbers_of k table = numbers_in k table && bags_of k table = bags_in k table && is_shape (numbers_in k table) (bags_in k table)} =
  is_kind_def k; numbers_of_def k table; bags_of_def k table; numbers_in_def k table; bags_in_def k table

let[@def] stands (l : word list) (q : question) : bool @ ghost = ghost_ (
  let k = number_at l 0Z in
  6Z <= amount l && is_kind k && q.kind = k && q.a = number_at l 1Z && q.b = number_at l 2Z && q.c = number_at l 3Z && q.d = number_at l 4Z && q.e = number_at l 5Z
  && q.odd_ === (odd_at l 1Z || odd_at l 2Z || odd_at l 3Z || odd_at l 4Z || odd_at l 5Z)
  && layer_stands l 6Z (numbers_in k 1Z) (bags_in k 1Z) q.table1 && layer_stands l (second l) (numbers_in k 2Z) (bags_in k 2Z) q.table2 && layer_stands l (third l) (numbers_in k 3Z) (bags_in k 3Z) q.table3 && is_formed q)
let (formed_is @ total) (l : word list) (q : {q : question | is_kind q.kind && q.kind = number_at l 0Z && q.a = number_at l 1Z && q.b = number_at l 2Z && q.c = number_at l 3Z && q.d = number_at l 4Z && q.e = number_at l 5Z
      && layer_stands l 6Z (numbers_in q.kind 1Z) (bags_in q.kind 1Z) q.table1 && layer_stands l (second l) (numbers_in q.kind 2Z) (bags_in q.kind 2Z) q.table2 && layer_stands l (third l) (numbers_in q.kind 3Z) (bags_in q.kind 3Z) q.table3
      && not (odd_at l 0Z) && behind_table l (third l) (numbers_in q.kind 3Z) (bags_in q.kind 3Z) = amount l}) : {u : unit | is_question l === is_formed q} =
  let k = q.kind in is_question_def l; is_kind_def k; is_formed_def q; arguments_def k; is_there_def q.table1; is_there_def q.table2; is_there_def q.table3; has_texts_def k;
  layer_stands_def l 6Z (numbers_in k 1Z) (bags_in k 1Z) q.table1; layer_stands_def l (second l) (numbers_in k 2Z) (bags_in k 2Z) q.table2; layer_stands_def l (third l) (numbers_in k 3Z) (bags_in k 3Z) q.table3;
  line_count_def l 6Z; lines_in_def q.table1; numbers_in_def k 1Z; bags_in_def k 1Z;
  if k = 3Z || k = 8Z || k = 10Z then begin
    match q.table1 with Absent -> () | Lines xs -> let _ : {u : unit | line_count l 6Z = how_many xs} = () in texts_are l 8Z (numbers_in k 1Z) (bags_in k 1Z) xs
  end else ()
let (read_stands @ total) (l : word list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let kind = number_at l 0Z in
  read_def l; is_question_def l; amount_up l; rest_at_def l 0Z; is_kind_def kind; second_def l; third_def l;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z;
  let g1 = numbers_in kind 1Z in let h1 = bags_in kind 1Z in let g2 = numbers_in kind 2Z in let h2 = bags_in kind 2Z in let g3 = numbers_in kind 3Z in let h3 = bags_in kind 3Z in
  let e = second l in let z = third l in
  behind_table_def l 6Z g1 h1; behind_table_def l e g2 h2; behind_table_def l z g3 h3;
  match l with
  | [] -> ()
  | w :: _ ->
    number_def w; is_odd_def w;
    if odd_at l 0Z || not (is_kind kind) || amount l < 6Z then ()
    else begin
      shapes kind 1Z; shapes kind 2Z; shapes kind 3Z; layer_is g1 h1 l 6Z;
      match layer_of g1 h1 (rest_at l 6Z) with
      | No_layer -> ()
      | Layer (table1, r) ->
        layer_is g2 h2 l e;
        (match layer_of g2 h2 r with
         | No_layer -> ()
         | Layer (table2, r) ->
           layer_is g3 h3 l z;
           (match layer_of g3 h3 r with
            | No_layer -> ()
            | Layer (table3, r) ->
              let y = behind_table l z g3 h3 in
              is_empty_def r; step l y;
              (match rest_at l 1Z with
               | a :: b :: c :: d :: e_ :: _ ->
                 let q = { kind; a = number a; b = number b; c = number c; d = number d; e = number e_; odd_ = is_odd a || is_odd b || is_odd c || is_odd d || is_odd e_; table1; table2; table3 } in
                 if y = amount l then begin formed_is l q; stands_def l q end else ()
               | _ -> ())))
    end
