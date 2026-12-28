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

let (shapes @ total) (kind : t) (n : {n : t | 0Z <= n}) :
    {u : unit | is_section kind === (kind = 2Z || kind = 3Z || kind = 4Z || (6Z <= kind && kind <= 12Z))
      && (not (is_section kind) || (fields_of_first kind n = first_shape kind n && fields_of_second kind = second_shape kind && two_layers kind === has_second kind && (arguments kind < 1Z) === (kind = 2Z || kind = 10Z || kind = 12Z)
        && (arguments kind < 2Z) === not (kind = 3Z || kind = 8Z || kind = 11Z) && (arguments kind = 0Z || arguments kind = 1Z || arguments kind = 2Z)))} =
  is_section_def kind; fields_of_first_def kind n; fields_of_second_def kind; first_shape_def kind n; second_shape_def kind; two_layers_def kind; has_second_def kind; arguments_def kind

(* Two numbers for each value: it is there or not, and the value. *)
let[@def] rec pairs_stand (l : word list) (i : t) (xs : t list) : bool =
  match xs with [] -> i = amount l | x :: rest -> x = (if number_at l i = 0Z then gone () else number_at l (i + 1Z)) && pairs_stand l (i + 2Z) rest
let rec (column_is @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) (n : {n : t | 0Z <= n && amount l = i + 2Z * n}) :
    {u : unit | match column (rest_at l i) with No_column -> not (pairs_fine l i) | Column xs -> pairs_fine l i && pairs_stand l i xs} =
  let r = rest_at l i in step l i; step l (i + 1Z); column_def r; pairs_fine_def l i; pairs_stand_def l i []; is_odd_def None; number_def None;
  match r with
  | [] -> ()
  | w :: x :: rest -> number_def w; column_is l (i + 2Z) (n - 1Z); (match column r with Column xs -> pairs_stand_def l i xs | No_column -> ())
  | [ _ ] -> ()
[@@decreases n]

let[@def] stands (l : word list) (q : question) : bool @ ghost = ghost_ (
  let v (i : t) = number_at l i in
  match q with
  | Section s ->
    let k = v 0Z in
    is_section k && s.kind = k && s.a = v 1Z && s.b = v 2Z && s.w = v 3Z && s.n = v 5Z && 0Z <= s.n && 1Z <= v 4Z && length s.asked = v 4Z && nums l 6Z s.asked
    && stand l (6Z + v 4Z) s.ys && words s.ys = (if k = 11Z then s.n else 0Z)
    && layer_stands l (first_layer l) (first_shape k s.n) s.one && (if has_second k then layer_stands l (second_layer l) (second_shape k) s.two else s.two === Absent)
  | Name (table, text, odd) -> v 0Z = 5Z && table = v 1Z && nums l 3Z text && 3Z + length text = amount l && odd === some_odd_word l 3Z (amount l)
  | Landform (code, odd) -> v 0Z = 51Z && code = v 1Z && odd === odd_at l 1Z
  | Reads (marks, xs, odd) -> v 0Z = 21Z && nums l 2Z marks && length marks = v 1Z && pairs_stand l (3Z + v 1Z) xs && odd === some_odd_word l (3Z + v 1Z) (amount l)
  | Writes (marked, mark, xs, odd) ->
    v 0Z = 22Z && marked === (v 1Z = 1Z) && (marked || (v 1Z = 0Z && v 2Z = 0Z)) && mark = v 2Z && nums l 4Z xs && 4Z + length xs = amount l && odd === some_odd_word l 4Z (amount l))

(* All words from a place on. *)
let rec (tail_is @ total) (l : word list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | stand l i (rest_at l i) && i + words (rest_at l i) = amount l} =
  let r = rest_at l i in step l i; stand_def l i r; words_def r; match r with [] -> () | _ :: _ -> tail_is l (i + 1Z)
[@@decreases if i <= amount l then amount l - i else 0Z]

let (section_stands @ total) (l : {l : word list | 6Z <= amount l && is_section (number_at l 0Z) && not (odd_at l 0Z)}) :
    {u : unit | match section_of (number_at l 0Z) (rest_at l 1Z) with None -> not (is_watershed_line l) | Some q -> is_watershed_line l && stands l q} =
  let kind = number_at l 0Z in
  step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; section_of_def kind (rest_at l 1Z); is_watershed_line_def l; first_layer_def l; second_layer_def l; shapes kind (if 0Z <= number_at l 5Z then number_at l 5Z else 0Z);
  match rest_at l 1Z with
  | a :: b :: w :: q :: n :: _ ->
    number_def a; number_def b; number_def w; number_def q; number_def n; is_zero_def a; is_zero_def b; is_odd_def q; is_odd_def n;
    let q = number_at l 4Z in let n = number_at l 5Z in
    if odd_at l 4Z || odd_at l 5Z || q < 1Z || n < 0Z then ()
    else begin
      split_is q l 6Z;
      let ys_from = 6Z + q in let m = if kind = 11Z then n else 0Z in
      behind_layer_def l (6Z + q + m) (first_shape kind n); behind_layer_def l (second_layer l) (second_shape kind);
      match split q (rest_at l 6Z) with
      | Short -> ()
      | Split (asked, r) ->
        stand_is l 6Z asked; split_is m l ys_from;
        (match split m r with
         | Short -> ()
         | Split (ys, r) ->
           let p = ys_from + m in layer_is (first_shape kind n) l p;
           (match layer_of (first_shape kind n) r with
            | No_layer -> ()
            | Layer (_, r) ->
              let e = second_layer l in is_empty_def r; step l e; amount_up l;
              if has_second kind then begin
                layer_is (second_shape kind) l e;
                (match layer_of (second_shape kind) r with No_layer -> () | Layer (_, r) -> is_empty_def r; step l (behind_layer l e (second_shape kind)))
              end else ();
              (match section_of kind (rest_at l 1Z) with Some q -> stands_def l q | None -> ())))
    end
  | _ -> amount_rest l 1Z

let (read_stands @ total) (l : word list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let kind = number_at l 0Z in
  read_def l; is_question_def l; is_watershed_line_def l; rest_at_def l 0Z; amount_def l; amount_up l; is_section_def kind;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z;
  match l with
  | [] -> ()
  | w :: r ->
    amount_up r; number_def w; is_odd_def w; is_odd_def None; number_def None;
    if odd_at l 0Z then ()
    else if is_section kind then begin
      if amount l < 6Z then section_of_def kind r else section_stands l end
    else if kind = 5Z then begin
      (if 3Z <= amount l then begin tail_is l 3Z; stand_is l 3Z (rest_at l 3Z) end else ());
      (match r with t :: n :: _ -> number_def t; number_def n; is_odd_def n | _ -> ()); (match read l with Some q -> stands_def l q | None -> ()) end
    else if kind = 51Z then begin (match r with t :: _ -> number_def t; is_odd_def t | _ -> ()); (match read l with Some q -> stands_def l q | None -> ()) end
    else if kind = 21Z then begin
      match r with
      | [] -> ()
      | k :: r ->
        number_def k; is_odd_def k; let k = number_at l 1Z in
        if odd_at l 1Z || k < 0Z then ()
        else begin
          split_is k l 2Z; let i = 2Z + k in
          match split k r with
          | Short -> ()
          | Split (marks, r) ->
            stand_is l 2Z marks; step l i;
            (match r with
             | [] -> ()
             | n :: r ->
               number_def n; is_odd_def n; tail_is l (i + 1Z); stand_is l (i + 1Z) r;
               (if amount l = i + 1Z + 2Z * number_at l i then column_is l (i + 1Z) (number_at l i) else ());
               (match read l with Some q -> stands_def l q | None -> ()))
        end end
    else if kind = 22Z then begin
      (if 4Z <= amount l then begin tail_is l 4Z; stand_is l 4Z (rest_at l 4Z) end else ());
      (match r with m :: k :: n :: _ -> number_def m; number_def k; is_zero_def k; number_def n; is_odd_def n; is_odd_def m | _ -> ()); (match read l with Some q -> stands_def l q | None -> ()) end
    else ()
