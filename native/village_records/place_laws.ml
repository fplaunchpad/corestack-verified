(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and each part of the question stands at the place that is said here.
   The words from place [i] on are [rest_at l i]. *)
open Bigint
open Cell_spec
open Question_spec
open Plain

let[@def] rec rest_at (l : word list) (i : t) : word list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : word list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (length_up @ total) (l : t list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: r -> length_up r
let rec (step @ total) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with
      | [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z && not (odd_at l i)
      | w :: r -> i < amount l && number_at l i = number w && odd_at l i === is_odd w && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; odd_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | w :: r -> amount_up r; number_def w; is_odd_def w; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let rec (odd_gone @ total) (l : word list) (i : t) : {u : unit | not (odd_at l i) || number_at l i = gone ()} =
  odd_at_def l i; number_at_def l i; match l with [] -> () | _ :: r -> if i <= 0Z then () else odd_gone r (i - 1Z)

(* {1 Numbers from a place on} *)

let[@def] rec nums (l : word list) (i : t) (a : t list) : bool = match a with [] -> true | v :: r -> number_at l i = v && nums l (i + 1Z) r

let rec (split_is @ total) (n : {n : t | 0Z <= n}) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) :
    {u : unit | match split n (rest_at l i) with
      | Short -> amount l < i + n
      | Split (a, b) -> i + n <= amount l && b === rest_at l (i + n) && nums l i (numbers a) && length (numbers a) = n && some_odd a === some_odd_word l i (i + n)} =
  let r = rest_at l i in split_def n r; step l i; numbers_def []; nums_def l i []; length_def []; some_odd_def []; some_odd_word_def l i (i + n);
  if n = 0Z then () else
    match r with [] -> () | w :: rest ->
      split_is (n - 1Z) l (i + 1Z);
      (match split (n - 1Z) rest with Split (a, _) -> let b = w :: a in numbers_def b; nums_def l i (numbers b); length_def (numbers b); some_odd_def b | Short -> ())
[@@decreases n]

(* {1 Lines and tables} *)

let[@def] line_stands (l : word list) (p : t) (f : t) (x : line) : bool @ ghost = ghost_ (
  let i = first_field p f in let next = behind_line l p f in
  x.key = number_at l p && x.odd === some_odd_word l p next && nums l i x.fields && next = i + length x.fields && length x.fields = (if f < 0Z then number_at l (p + 1Z) else f))
let (line_is @ total) (f : t) (l : word list) (p : {p : t | 0Z <= p && p < amount l}) :
    {u : unit | match line_of f (rest_at l p) with No_line -> behind_line l p f = -1Z | Line (x, b) -> let next = behind_line l p f in p < next && next <= amount l && b === rest_at l next && line_stands l p f x} =
  let r = rest_at l p in let next = behind_line l p f in
  step l p; step l (p + 1Z); line_of_def f r; behind_line_def l p f; first_field_def p f; some_odd_word_def l p next; some_odd_word_def l (p + 1Z) next;
  match r with
  | [] -> ()
  | key :: r ->
    if 0Z <= f then begin split_is f l (p + 1Z); line_with_def key f r end
    else (match r with
      | [] -> ()
      | c :: r -> number_def c; is_odd_def c; (match c with None -> () | Some n -> if 0Z <= n then begin split_is n l (p + 2Z); line_with_def key n r end else ()));
    (match line_of f (rest_at l p) with Line (x, _) -> line_stands_def l p f x; length_up x.fields | No_line -> ())

let[@def] rec lines_stand (l : word list) (p : t) (f : t) (xs : line list) : bool @ ghost = ghost_ (
  match xs with [] -> true | x :: rest -> 0Z <= p && p < behind_line l p f && behind_line l p f <= amount l && line_stands l p f x && lines_stand l (behind_line l p f) f rest)
let rec (many_up @ total) (l : line list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (lines_are @ total) (f : t) (m : {m : t | 0Z <= m}) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match lines_of f m (rest_at l p) with
      | No_lines -> behind_lines l p f m = -1Z
      | Lines_of (xs, b) -> let next = behind_lines l p f m in p <= next && next <= amount l && b === rest_at l next && lines_stand l p f xs && how_many xs = m} =
  let r = rest_at l p in lines_of_def f m r; behind_lines_def l p f m; how_many_def []; lines_stand_def l p f [];
  if m = 0Z then () else begin
    step l p; line_of_def f r; behind_line_def l p f; amount_up l; odd_gone l (p + 1Z); step l (p + 1Z);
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
      | No_layer -> behind_table l p f = -1Z
      | Layer (x, b) -> let next = behind_table l p f in p < next && next <= amount l && b === rest_at l next && layer_stands l p f x} =
  let r = rest_at l p in step l p; step l (p + 1Z); layer_of_def f r; behind_table_def l p f; layer_stands_def l p f Absent;
  match r with
  | [] -> ()
  | w :: r ->
    number_def w; is_odd_def w;
    (match r with
     | [] -> ()
     | c :: r -> number_def c; is_odd_def c;
       (match c with None -> () | Some m -> if 0Z <= m then begin lines_are f m l (p + 2Z); match lines_of f m r with Lines_of (xs, _) -> layer_stands_def l p f (Lines xs) | No_lines -> () end else ()))

(* {1 A question} *)

let (shapes @ total) (kind : t) : {u : unit | not (is_kind kind) || (fields_of_first kind = first_shape kind && fields_of_second kind = second_shape kind)} =
  is_kind_def kind; fields_of_first_def kind; fields_of_second_def kind; first_shape_def kind; second_shape_def kind

let rec (zeros_are @ total) (l : word list) (i : t) (a : {a : t list | nums l i a}) : {u : unit | only_zeros l i (i + length a) === all_zero a} =
  nums_def l i a; length_def a; length_up a; only_zeros_def l i (i + length a); all_zero_def a; match a with [] -> () | _ :: r -> length_up r; zeros_are l (i + 1Z) r
let rec (entries_are @ total) (l : word list) (kind : {k : t | k = 51Z || k = 52Z}) (p : t) (f : {f : t | (kind = 52Z) === (f < 0Z)}) (xs : {xs : line list | lines_stand l p f xs}) :
    {u : unit | entries_fine l kind p f (how_many xs) === all_entries kind xs} =
  lines_stand_def l p f xs; how_many_def xs; entries_fine_def l kind p f (how_many xs); all_entries_def kind xs;
  match xs with
  | [] -> ()
  | x :: rest -> many_up rest; line_stands_def l p f x; is_entry_def kind x; zeros_are l (first_field p f) x.fields; entries_are l kind (behind_line l p f) f rest
let (column_is @ total) (l : word list) (kind : {k : t | k = 51Z || k = 52Z}) (p : t) (f : {f : t | (kind = 52Z) === (f < 0Z)}) (layer : {x : layer | layer_stands l p f x}) :
    {u : unit | table_fine l kind p f === is_column kind layer} =
  layer_stands_def l p f layer; table_fine_def l kind p f; is_column_def kind layer; match layer with Absent -> () | Lines xs -> entries_are l kind (p + 2Z) f xs

let[@def] stands (l : word list) (q : question) : bool @ ghost = ghost_ (
  let k = number_at l 0Z in
  7Z <= amount l && is_kind k && q.kind = k && q.a = number_at l 1Z && q.b = number_at l 2Z && q.c = number_at l 3Z && q.d = number_at l 4Z && q.odd_ === some_odd_word l 1Z 5Z
  && layer_stands l 5Z (first_shape k) q.one && layer_stands l (second l) (second_shape k) q.two && is_formed q)
let (read_stands @ total) (l : word list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let kind = number_at l 0Z in
  read_def l; is_question_def l; amount_up l; rest_at_def l 0Z; is_kind_def kind; shapes kind; second_def l;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z;
  match l with
  | [] -> ()
  | w :: _ ->
    number_def w; is_odd_def w;
    if odd_at l 0Z || not (is_kind kind) || amount l < 5Z then begin if amount l < 5Z then () else () end
    else begin
      behind_table_def l 5Z (first_shape kind); behind_table_def l (second l) (second_shape kind);
      layer_is (first_shape kind) l 5Z;
      match layer_of (first_shape kind) (rest_at l 5Z) with
      | No_layer -> ()
      | Layer (one, r) ->
        let e = second l in
        layer_is (second_shape kind) l e;
        (match layer_of (second_shape kind) r with
         | No_layer -> ()
         | Layer (two, r) ->
           let z = behind_table l e (second_shape kind) in
           is_empty_def r; step l z;
           (match rest_at l 1Z with
            | a :: b :: c :: d :: _ ->
              let q = { kind; a = number a; b = number b; c = number c; d = number d; odd_ = is_odd a || is_odd b || is_odd c || is_odd d; one; two } in
              some_odd_word_def l 1Z 5Z; some_odd_word_def l 2Z 5Z; some_odd_word_def l 3Z 5Z; some_odd_word_def l 4Z 5Z; some_odd_word_def l 5Z 5Z;
              is_formed_def q; arguments_def kind; is_there_def one; is_there_def two; layer_stands_def l 5Z (first_shape kind) one; layer_stands_def l e (second_shape kind) two;
              first_shape_def kind; second_shape_def kind;
              (if kind = 51Z || kind = 52Z then begin column_is l kind 5Z (first_shape kind) one; column_is l kind e (second_shape kind) two end else ());
              stands_def l q
            | _ -> ()))
    end
