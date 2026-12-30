(* Section 8 without a search of a whole table for each watershed and each village: a tree gives the lines of one key, and the lists are turned round. The
   trees and the turned lists are those of native/village_texts. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec
open Marked_spec
open Tree
open Index

(* {1 One key}  [i] is the layer as a tree, and [own_lines i k] a layer with the lines of [k] alone. *)

let (own_datum @ total) (data : layer) (k : t) (j : t) : {u : unit | datum (own_lines (indexed data) k) k j === datum data k j} =
  let own = own_lines (indexed data) k in own_told data k (2Z * j + 1Z); own_told data k (2Z * j + 2Z); datum_def data k j; datum_def own k j
let (own_list @ total) (lists : layer) (w : t) : {u : unit | let own = own_lines (indexed lists) w in list_reason own w = list_reason lists w && villages_in own w === villages_in lists w} =
  let own = own_lines (indexed lists) w in own_told lists w 0Z; villages_in_def lists w; villages_in_def own w; list_reason_def lists w; list_reason_def own w; indexed_def lists; own_lines_def (indexed lists) w;
  match lists with Absent -> () | Lines l -> index_told l w; found_told w 0Z l

(* {1 The data of a watershed with one line}  They are read from the front to the end. With more lines each number is looked up in all. *)

let[@def] rec from_place (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: rest -> from_place rest (i - 1Z)
let rec (field_from @ total) (l : t list) (i : t) (j : {j : t | 0Z <= j}) : {u : unit | 0Z <= i && field l (i + j) = field (from_place l i) j || i < 0Z} =
  from_place_def l i; field_def l (i + j); field_def [] j; match l with [] -> () | _ :: r -> if i <= 0Z then () else field_from r (i - 1Z) j
let rec (one_further @ total) (l : t list) (i : {i : t | 0Z <= i}) : {u : unit | from_place l (i + 1Z) === (match from_place l i with [] -> [] | _ :: r -> r)} =
  from_place_def l i; from_place_def l (i + 1Z); match l with [] -> () | _ :: r -> if i = 0Z then from_place_def r 0Z else one_further r (i - 1Z)
let[@def] rec read_data (l : t list) (n : t) : figure list =
  if n <= 0Z then [] else match l with v :: more -> (match more with r :: rest -> (if r = 0Z then known v else missing 4Z) :: read_data rest (n - 1Z) | [] -> missing 4Z :: read_data [] (n - 1Z)) | [] -> missing 4Z :: read_data [] (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (read_is @ total) (x : line) (k : {k : t | key x = k}) (j : {j : t | 0Z <= j}) (n : t) : {u : unit | read_data (from_place x.nums (2Z * j + 1Z)) (n - j) === data_from (Lines [ x ]) k j n} =
  let i = 2Z * j + 1Z in let s = from_place x.nums i in let one = Lines [ x ] in read_data_def s (n - j); data_from_def one k j n;
  if j < n then begin
    datum_def one k j; cell_def one k i; cell_def one k (i + 1Z); found_def k i [ x ]; found_def k (i + 1Z) [ x ]; found_def k i []; found_def k (i + 1Z) []; field_from x.nums i 0Z; field_from x.nums i 1Z;
    all_same_def (field x.nums i) []; all_same_def (field x.nums (i + 1Z)) []; one_further x.nums i; one_further x.nums (i + 1Z); field_def s 0Z; field_def s 1Z; field_def [] 0Z; field_def [] 1Z; (match s with [] -> () | _ :: r -> field_def r 0Z);
    known_def (m ()); known_def (field x.nums i); missing_def 4Z; known_def (field x.nums (i + 1Z)); missing_def 3Z; read_is x k (j + 1Z) n end
  else ()
[@@decreases if j < n then n - j else 0Z]
let rec (data_own @ total) (data : layer) (k : t) (j : t) (n : t) : {u : unit | data_from (own_lines (indexed data) k) k j n === data_from data k j n} =
  data_from_def data k j n; data_from_def (own_lines (indexed data) k) k j n; if j < n then begin own_datum data k j; data_own data k (j + 1Z) n end else ()
[@@decreases if j < n then n - j else 0Z]
let (data_quick @ total) (data : layer @ ghost) (i : {i : indexed | i === indexed data}) (k : t) (n : t) : {r : figure list | r === data_from data k 0Z n} =
  let own = own_lines i k in ghost_ (data_own data k 0Z n);
  match own with
  | Lines [ x ] when key x = k -> ghost_ (read_is x k 0Z n); read_data (from_place x.nums 1Z) n
  | _ -> data_from own k 0Z n

(* {1 The marks} *)

let rec (tests_quick @ total) (op : t) (limit : t) (data : layer @ ghost) (i : {i : indexed | i === indexed data}) (l : t list) : {r : figure list | r === tests op limit data l} =
  ghost_ (tests_def op limit data l);
  match l with
  | [] -> []
  | v :: rest -> let more = tests_quick op limit (ghost_ data) i rest in if 1Z <= v then begin ghost_ (own_datum data v 0Z); let c = test op limit (datum (own_lines i v) v 0Z) in c :: more end else more
let (mark_quick @ total) (q : terms) (lists : layer @ ghost) (data : layer @ ghost) (a : {i : indexed | i === indexed lists}) (b : {i : indexed | i === indexed data}) (w : t) : {c : figure | c === watershed_mark q lists data w} =
  ghost_ (watershed_mark_def q lists data w);
  if q.by = 0Z then begin
    let own = own_lines a w in ghost_ (own_list lists w); let r = list_reason own w in if r <> 0Z then missing r else any_of q.unknown (tests_quick q.op q.limit (ghost_ data) b (villages_in own w)) end
  else test q.op q.limit (total q.gaps (all_filled q.absent (data_quick (ghost_ data) b w q.f)))
let rec (marks_fast @ total) (q : terms) (lists : layer @ ghost) (data : layer @ ghost) (a : {i : indexed | i === indexed lists}) (b : {i : indexed | i === indexed data}) (w : t) : {r : figure list | r === marks q lists data w} =
  ghost_ (marks_def q lists data w); if w <= q.last then begin let c = mark_quick q (ghost_ lists) (ghost_ data) a b w in let more = marks_fast q (ghost_ lists) (ghost_ data) a b (w + 1Z) in c :: more end else []
[@@decreases if w <= q.last then q.last - w + 1Z else 0Z]

(* {1 The villages} *)

let[@def] rec turned_marks (lists : layer) (l : figure list) (w : t) : line list = match l with [] -> [] | c :: rest -> turned_list (villages_in lists w) c w (turned_marks lists rest (w + 1Z))
let rec (marks_turned @ total) (lists : layer) (l : figure list) (x : t) (before : t) (w : {w : t | before < w}) : {u : unit | marks_from before (those x (turned_marks lists l w)) === marks_on lists l w x} =
  turned_marks_def lists l w; marks_on_def lists l w x;
  match l with
  | [] -> those_def x []; marks_from_def before []
  | c :: rest -> marks_turned lists rest x before (w + 1Z); marks_turned lists rest x w (w + 1Z); list_turned x before (villages_in lists w) c w (turned_marks lists rest (w + 1Z))
let rec (turned_fast @ total) (lists : layer @ ghost) (a : {i : indexed | i === indexed lists}) (l : figure list) (w : t) : {r : line list | r === turned_marks lists l w} =
  ghost_ (turned_marks_def lists l w; own_list lists w);
  match l with [] -> [] | c :: rest -> let more = turned_fast (ghost_ lists) a rest (w + 1Z) in turned_list (villages_in (own_lines a w) w) c w more
let rec (villages_fast @ total) (gaps : t) (lists : layer @ ghost) (l : figure list @ ghost) (i : {i : index | i === index (turned_marks lists l 1Z)}) (villages : t list) : {r : Rule_spec.mark list | r === village_marks gaps lists l villages} =
  ghost_ (village_marks_def gaps lists l villages);
  match villages with
  | [] -> []
  | v :: rest -> ghost_ (index_told (turned_marks lists l 1Z) v; marks_turned lists l v 0Z 1Z); let x = Rule_spec.mark gaps (marks_from 0Z (lines_at i v)) in let more = villages_fast gaps (ghost_ lists) (ghost_ l) i rest in x :: more
let (answer_fast @ total) (q : terms) (lists : layer) (data : layer) (villages : t list) : {r : t list | r === marked_answer q lists data villages} =
  ghost_ (marked_answer_def q lists data villages); let a = indexed lists in let l = marks_fast q (ghost_ lists) (ghost_ data) a (indexed data) 1Z in let i = index (turned_fast (ghost_ lists) a l 1Z) in
  let n = unlisted_quick (ghost_ lists) a 1Z q.last in let ms = villages_fast q.gaps (ghost_ lists) (ghost_ l) i villages in put_all l (Rule_spec.marks_answer n ms)

let (sizes_quick @ total) (l : word list) (villages : line list) : {r : bool | r === marked_sizes l villages} =
  ghost_ (marked_sizes_def l villages); (arg l 2Z = 0Z || from_to 1Z (arg l 9Z) 1_000Z) && (different_quick (asked villages)).fine
let (marked_quick @ total) (l : word list) : {r : t list | r === marked_reply l} =
  ghost_ (marked_reply_def l); let f = arg l 9Z in
  if is_odd_arg l 9Z || f < 0Z || (arg l 2Z = 0Z && f <> 1Z) then [ 2Z ]
  else
    match tables_behind 10Z [ { g = 1Z; h = 0Z }; { g = 1Z; h = 1Z }; { g = 1Z + 2Z * f; h = 0Z } ] l with
    | Tables [ Lines villages; lists; data ] ->
      let why = reason (marked_arguments l) (sizes_quick l villages) (marked_ranges l villages (lines_in lists) (lines_in data)) in
      if why <> 0Z then [ why ] else 0Z :: answer_fast (terms_of l) lists data (Rule_spec.keys_of villages)
    | _ -> [ 2Z ]
