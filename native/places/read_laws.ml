(* A file is read as a question exactly when it is the numbers of that question, one after the other. *)
open Bytes_spec
open Form_spec
open Read_spec

let[@def transparent] on (b : bytes) (k : int) : bool = 0 <= k && k <= count b
let (count_told @ total) (b : bytes) : {u : unit | 0 <= count b} = count_def b
let (step @ total) (b : bytes) (k : {k : int | on b k}) : {u : unit | match numbers b k with [] -> k = count b | v :: later -> k < count b && v = number b k && later === numbers b (k + 1)} = numbers_def b k

(* {1 What is read are the numbers of the file} *)

let rec (chars_back @ total) (b : bytes) (k : {k : int | on b k}) (n : {n : int | 0 <= n}) :
    {u : unit | match chars b k n with Not -> true | Got (l, j) -> numbers b k === before l (numbers b j) && size l = n && k <= j && j <= count b} =
  chars_def b k n; (match chars b k n with Not -> () | Got (l, j) -> before_def l (numbers b j); size_def l);
  if 0 < n && k < count b then begin step b k; chars_back b (k + 1) (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (row_back @ total) (b : bytes) (k : {k : int | on b k}) : {u : unit | match row b k with Not -> true | Got (r, j) -> numbers b k === row_out r (numbers b j) && k <= j && j <= count b} =
  row_def b k; step b k; (match row b k with Not -> () | Got (r, j) -> row_out_def r (numbers b j)); if k < count b && 0 <= number b k then chars_back b (k + 1) (number b k) else ()
let rec (rows_back @ total) (b : bytes) (k : {k : int | on b k}) (n : {n : int | 0 <= n}) :
    {u : unit | match rows b k n with Not -> true | Got (l, j) -> numbers b k === rows_out l (numbers b j) && size l = n && k <= j && j <= count b} =
  rows_def b k n; (match rows b k n with Not -> () | Got (l, j) -> rows_out_def l (numbers b j); size_def l);
  if 0 < n then begin row_back b k; match row b k with Not -> () | Got (_, i) -> rows_back b i (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (corners_back @ total) (b : bytes) (k : {k : int | on b k}) (n : {n : int | 0 <= n}) :
    {u : unit | match corners b k n with Not -> true | Got (l, j) -> numbers b k === corners_out l (numbers b j) && size l = n && k <= j && j <= count b} =
  corners_def b k n; (match corners b k n with Not -> () | Got (l, j) -> corners_out_def l (numbers b j); size_def l);
  if 0 < n && k < count b - 1 then begin step b k; step b (k + 1); corners_back b (k + 2) (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (rings_back @ total) (b : bytes) (k : {k : int | on b k}) (n : {n : int | 0 <= n}) :
    {u : unit | match rings b k n with Not -> true | Got (l, j) -> numbers b k === rings_out l (numbers b j) && size l = n && k <= j && j <= count b} =
  rings_def b k n; (match rings b k n with Not -> () | Got (l, j) -> rings_out_def l (numbers b j); size_def l);
  if 0 < n && k < count b && 0 <= number b k then begin step b k; corners_back b (k + 1) (number b k); match corners b (k + 1) (number b k) with Not -> () | Got (_, i) -> rings_back b i (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (parts_back @ total) (b : bytes) (k : {k : int | on b k}) (n : {n : int | 0 <= n}) :
    {u : unit | match parts b k n with Not -> true | Got (l, j) -> numbers b k === parts_out l (numbers b j) && size l = n && k <= j && j <= count b} =
  parts_def b k n; (match parts b k n with Not -> () | Got (l, j) -> parts_out_def l (numbers b j); size_def l);
  if 0 < n && k < count b && 0 <= number b k then begin step b k; rings_back b (k + 1) (number b k); match rings b (k + 1) (number b k) with Not -> () | Got (_, i) -> parts_back b i (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (number_back @ total) (b : bytes) (k : {k : int | on b k}) : {u : unit | match number_at b k with Not -> true | Got (r, j) -> numbers b k === number_out r (numbers b j) && k <= j && j <= count b} =
  number_at_def b k; step b k; if k < count b then step b (k + 1) else (); match number_at b k with Not -> () | Got (r, j) -> number_out_def r (numbers b j)
let (place_back @ total) (b : bytes) (k : {k : int | on b k}) : {u : unit | match place_at b k with Not -> true | Got (r, j) -> numbers b k === place_out r (numbers b j) && k <= j && j <= count b} =
  place_at_def b k; step b k; (match place_at b k with Not -> () | Got (r, j) -> place_out_def r (numbers b j));
  if k < count b - 1 then begin step b (k + 1); if k < count b - 2 then step b (k + 2) else (); if 0 <= number b (k + 1) then parts_back b (k + 2) (number b (k + 1)) else () end else ()
let (line_back @ total) (b : bytes) (k : {k : int | on b k}) : {u : unit | match line_at b k with Not -> true | Got (r, j) -> numbers b k === line_out r (numbers b j) && k <= j && j <= count b} =
  line_at_def b k; number_back b k; (match line_at b k with Not -> () | Got (r, j) -> line_out_def r (numbers b j));
  match number_at b k with Not -> () | Got (_, i) ->
    step b i; if i < count b && 0 <= number b i then begin rows_back b (i + 1) (number b i); match rows b (i + 1) (number b i) with Not -> () | Got (_, j) -> place_back b j end else ()
let rec (lines_back @ total) (b : bytes) (k : {k : int | on b k}) (n : {n : int | 0 <= n}) :
    {u : unit | match lines b k n with Not -> true | Got (l, j) -> numbers b k === lines_out l (numbers b j) && size l = n && k <= j && j <= count b} =
  lines_def b k n; (match lines b k n with Not -> () | Got (l, j) -> lines_out_def l (numbers b j); size_def l);
  if 0 < n then begin line_back b k; match line_at b k with Not -> () | Got (_, i) -> lines_back b i (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (list_back @ total) (b : bytes) (k : {k : int | on b k}) : {u : unit | match list_at b k with Not -> true | Got (l, j) -> numbers b k === size l :: lines_out l (numbers b j) && k <= j && j <= count b} =
  list_at_def b k; step b k; if k < count b && 0 <= number b k then lines_back b (k + 1) (number b k) else ()

let (read_back @ total) (b : bytes) : {u : unit | match read b with None -> true | Some q -> holds b q} =
  read_def b; count_told b;
  match read b with None -> () | Some q ->
    holds_def b q; question_out_def q; step b 0; step b 1; step b 2; step b 3; step b 4; rows_back b 5 (number b 4);
    (match rows b 5 (number b 4) with Not -> () | Got (_, i) -> list_back b i; (match list_at b i with Not -> () | Got (_, j) -> list_back b j; step b (count b)))

(* {1 The numbers of a question are read as that question}  Each lemma gives the place behind the thing. *)

let rec (chars_there @ total) (b : bytes) (k : {k : int | on b k}) (l : int list) (t : {t : int list | numbers b k === before l t}) :
    {j : int | 0 <= size l && size l <= count b - k && chars b k (size l) === Got (l, j) && numbers b j === t && k <= j && j <= count b} =
  before_def l t; size_def l; step b k; match l with [] -> chars_def b k 0; k | _ :: later -> let j = chars_there b (k + 1) later t in chars_def b k (size l); j
let (row_there @ total) (b : bytes) (k : {k : int | on b k}) (r : row) (t : {t : int list | numbers b k === row_out r t}) : {j : int | row b k === Got (r, j) && numbers b j === t && k < j && j <= count b} =
  row_out_def r t; row_def b k; step b k; match r with None -> k + 1 | Some l -> chars_there b (k + 1) l t
let rec (rows_there @ total) (b : bytes) (k : {k : int | on b k}) (l : row list) (t : {t : int list | numbers b k === rows_out l t}) :
    {j : int | 0 <= size l && size l <= count b - k && rows b k (size l) === Got (l, j) && numbers b j === t && k <= j && j <= count b} =
  rows_out_def l t; size_def l;
  match l with [] -> rows_def b k 0; k | r :: later -> let i = row_there b k r (rows_out later t) in let j = rows_there b i later t in rows_def b k (size l); j
let rec (corners_there @ total) (b : bytes) (k : {k : int | on b k}) (l : corner list) (t : {t : int list | numbers b k === corners_out l t}) :
    {j : int | 0 <= size l && size l <= count b - k && corners b k (size l) === Got (l, j) && numbers b j === t && k <= j && j <= count b} =
  corners_out_def l t; size_def l; step b k;
  match l with [] -> corners_def b k 0; k | _ :: later -> step b (k + 1); let j = corners_there b (k + 2) later t in corners_def b k (size l); j
let rec (rings_there @ total) (b : bytes) (k : {k : int | on b k}) (l : corner list list) (t : {t : int list | numbers b k === rings_out l t}) :
    {j : int | 0 <= size l && size l <= count b - k && rings b k (size l) === Got (l, j) && numbers b j === t && k <= j && j <= count b} =
  rings_out_def l t; size_def l; step b k;
  match l with [] -> rings_def b k 0; k | r :: later -> let i = corners_there b (k + 1) r (rings_out later t) in let j = rings_there b i later t in rings_def b k (size l); j
let rec (parts_there @ total) (b : bytes) (k : {k : int | on b k}) (l : outline) (t : {t : int list | numbers b k === parts_out l t}) :
    {j : int | 0 <= size l && size l <= count b - k && parts b k (size l) === Got (l, j) && numbers b j === t && k <= j && j <= count b} =
  parts_out_def l t; size_def l; step b k;
  match l with [] -> parts_def b k 0; k | p :: later -> let i = rings_there b (k + 1) p (parts_out later t) in let j = parts_there b i later t in parts_def b k (size l); j
let (number_there @ total) (b : bytes) (k : {k : int | on b k}) (n : int option) (t : {t : int list | numbers b k === number_out n t}) : {j : int | number_at b k === Got (n, j) && numbers b j === t && k < j && j <= count b} =
  number_out_def n t; number_at_def b k; step b k; match n with None -> k + 1 | Some _ -> step b (k + 1); k + 2
let (place_there @ total) (b : bytes) (k : {k : int | on b k}) (p : place) (t : {t : int list | numbers b k === place_out p t}) : {j : int | place_at b k === Got (p, j) && numbers b j === t && k < j && j <= count b} =
  place_out_def p t; place_at_def b k; step b k;
  match p with Nowhere -> k + 1 | At _ -> step b (k + 1); step b (k + 2); k + 3 | Shape o -> step b (k + 1); parts_there b (k + 2) o t
let (line_there @ total) (b : bytes) (k : {k : int | on b k}) (l : line) (t : {t : int list | numbers b k === line_out l t}) : {j : int | line_at b k === Got (l, j) && numbers b j === t && k < j && j <= count b} =
  line_out_def l t; line_at_def b k; let i = number_there b k l.number (size l.rows :: rows_out l.rows (place_out l.place t)) in
  step b i; let j = rows_there b (i + 1) l.rows (place_out l.place t) in place_there b j l.place t
let rec (lines_there @ total) (b : bytes) (k : {k : int | on b k}) (l : line list) (t : {t : int list | numbers b k === lines_out l t}) :
    {j : int | 0 <= size l && size l <= count b - k && lines b k (size l) === Got (l, j) && numbers b j === t && k <= j && j <= count b} =
  lines_out_def l t; size_def l;
  match l with [] -> lines_def b k 0; k | h :: later -> let i = line_there b k h (lines_out later t) in let j = lines_there b i later t in lines_def b k (size l); j
let (list_there @ total) (b : bytes) (k : {k : int | on b k}) (l : line list) (t : {t : int list | numbers b k === size l :: lines_out l t}) : {j : int | list_at b k === Got (l, j) && numbers b j === t && k < j && j <= count b} =
  list_at_def b k; step b k; lines_there b (k + 1) l t

let (read_there @ total) (b : bytes) (q : {q : question | holds b q}) : {u : unit | read b === Some q} =
  read_def b; holds_def b q; question_out_def q; count_told b; step b 0; step b 1; step b 2; step b 3; step b 4;
  let i = rows_there b 5 q.asked (size q.one :: lines_out q.one (size q.two :: lines_out q.two [])) in
  let j = list_there b i q.one (size q.two :: lines_out q.two []) in let m = list_there b j q.two [] in step b m
(* So a file is one question at most. *)
let (one_question @ total) (b : bytes) (q : {q : question | holds b q}) (r : {r : question | holds b r}) : {u : unit | q === r} = read_there b q; read_there b r
