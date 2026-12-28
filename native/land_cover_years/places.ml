(* Which number of a line is what, with the places written out and counted from 0, and which number of the
   answer is what. Every law takes what [Words.read] or [Program.answer_of] gave. *)
open Years_spec
open Words

let rec (positive @ total) (a : int list) (n : {n : int | Plain.has_length a n}) : {u : unit | 0 <= n} =
  Plain.has_length_def a n; match a with [] -> () | _ :: later -> positive later (n - 1)

let rec (nth_append @ total) (a : int list) (b : int list) (n : {n : int | Plain.has_length a n}) (k : {k : int | 0 <= k}) :
    {u : unit | Plain.nth (append a b) k = (if k < n then Plain.nth a k else Plain.nth b (k - n)) && 0 <= n} =
  append_def a b; Plain.has_length_def a n; Plain.nth_def (append a b) k; Plain.nth_def a k;
  match a with [] -> () | _ :: later -> if k = 0 then positive later (n - 1) else nth_append later b (n - 1) (k - 1)

let rec (length_append @ total) (a : int list) (b : int list) (n : {n : int | Plain.has_length a n}) (m : {m : int | Plain.has_length b m && 0 <= m && n <= 1000 && m <= 1000}) :
    {u : unit | Plain.has_length (append a b) (n + m)} =
  append_def a b; Plain.has_length_def a n; Plain.has_length_def (append a b) (n + m); positive a n;
  match a with [] -> () | _ :: later -> length_append later b (n - 1) m

(* {1 What is read} *)

let[@def] history_from (w : int list) (at : int) (h : history) (k : int) =
  let n = Plain.nth w at in
  let m = Plain.nth w (at + n + 1) in
  Plain.has_length h.y n && Plain.has_length h.crop m
  && (k < 0 || n <= k || Plain.nth h.y k = Plain.nth w (at + 1 + k)) && (k < 0 || m <= k || Plain.nth h.crop k = Plain.nth w (at + n + 2 + k))

let[@def] places (w : int list) (c : case) (k : int) =
  match c with
  | Merge (m, crop) ->
    Plain.nth w 0 = 1 && m.built = Plain.nth w 1 && m.water = Plain.nth w 2 && m.bare = Plain.nth w 3 && m.plant = Plain.nth w 4 && crop = Plain.nth w 5 && m.usual = Plain.nth w 6
  | Extended (year, a, b, crop) ->
    Plain.nth w 0 = 2 && year = Plain.nth w 1
    && a.built = Plain.nth w 2 && a.water = Plain.nth w 3 && a.bare = Plain.nth w 4 && a.plant = Plain.nth w 5 && a.usual = Plain.nth w 6
    && b.built = Plain.nth w 7 && b.water = Plain.nth w 8 && b.bare = Plain.nth w 9 && b.plant = Plain.nth w 10 && b.usual = Plain.nth w 11 && crop = Plain.nth w 12
  | Old (last, crop) -> Plain.nth w 0 = 3 && Values.item last 0 = Plain.nth w 1 && Values.item last 1 = Plain.nth w 2 && Values.item last 2 = Plain.nth w 3 && crop = Plain.nth w 4
  | Version_3 (g, h) -> Plain.nth w 0 = 4 && g.third = Plain.nth w 1 && g.wet = Plain.nth w 2 && g.town = Plain.nth w 3 && history_from w 4 h k
  | Version_4 (r, h) ->
    Plain.nth w 0 = 5 && r.later = Plain.nth w 1 && r.same = Plain.nth w 2 && r.again = Plain.nth w 3
    && Iarray.length r.table = 49 && (k < 0 || 49 <= k || Values.item r.table k = Plain.nth w (4 + k)) && history_from w 53 h k

(* No list of more than 10^12 numbers. *)
let[@def transparent] short (h : history) =
  Plain.has_length h.y (Words_laws.number h.y) && Plain.has_length h.crop (Words_laws.number h.crop) && Words_laws.number h.y <= 1_000_000_000_000 && Words_laws.number h.crop <= 1_000_000_000_000

(* The two lists stand at [at] when [w] is something of [at] numbers and then the lists. *)
let (lists_at @ total) (before : int list) (at : {n : int | Plain.has_length before n && 0 <= n && n <= 100}) (h : {h : history | short h}) (k : int) :
    {u : unit | history_from (append before (Words_laws.counted h.y (Words_laws.counted h.crop []))) at h k} =
  let n = Words_laws.number h.y in let m = Words_laws.number h.crop in
  let second = Words_laws.counted h.crop [] in let first = Words_laws.counted h.y second in let w = append before first in
  history_from_def w at h k; Words_laws.counted_def h.y second; Words_laws.counted_def h.crop [];
  positive h.y n; positive h.crop m;
  nth_append before first at at; Plain.nth_def first 0; Plain.nth_def second 0;
  nth_append before first at (at + n + 1); Plain.nth_def first (n + 1); nth_append h.y second n n;
  (if 0 <= k && k < n then begin nth_append before first at (at + 1 + k); Plain.nth_def first (k + 1); nth_append h.y second n k end else ());
  (if 0 <= k && k < m then begin nth_append before first at (at + n + 2 + k); Plain.nth_def first (n + 2 + k); nth_append h.y second n (n + 1 + k); Plain.nth_def second (k + 1); nth_append h.crop [] m k end else ())

let[@def] short_case (c : case) = match c with Version_3 (_, h) | Version_4 (_, h) -> short h | _ -> true

let (four @ total) (a : int) (b : int) (c : int) (d : int) (rest : int list) : {u : unit | append [a; b; c; d] rest === a :: b :: c :: d :: rest && Plain.has_length [a; b; c; d] 4} =
  append_def [a; b; c; d] rest; append_def [b; c; d] rest; append_def [c; d] rest; append_def [d] rest; append_def [] rest;
  Plain.has_length_def [a; b; c; d] 4; Plain.has_length_def [b; c; d] 3; Plain.has_length_def [c; d] 2; Plain.has_length_def [d] 1; Plain.has_length_def [] 0

(* Every number of the line, for the case that is read from it. *)
let (read_places @ total) (w : int list) (c : {c : case | read w === Some c && short_case c}) (k : int) : {u : unit | places w c k} =
  Words_laws.read_is w; Words_laws.words_of_def c; Words_laws.in_format_def c; places_def w c k; short_case_def c;
  let first (a : int) (l : int list) : {u : unit | let w = a :: l in Plain.nth w 0 = a && Plain.nth w 1 = Plain.nth l 0 && Plain.nth w 2 = Plain.nth l 1 && Plain.nth w 3 = Plain.nth l 2 && Plain.nth w 4 = Plain.nth l 3
      && Plain.nth w 5 = Plain.nth l 4 && Plain.nth w 6 = Plain.nth l 5 && Plain.nth w 7 = Plain.nth l 6 && Plain.nth w 8 = Plain.nth l 7 && Plain.nth w 9 = Plain.nth l 8 && Plain.nth w 10 = Plain.nth l 9
      && Plain.nth w 11 = Plain.nth l 10 && Plain.nth w 12 = Plain.nth l 11} =
    let w = a :: l in
    Plain.nth_def w 0; Plain.nth_def w 1; Plain.nth_def w 2; Plain.nth_def w 3; Plain.nth_def w 4; Plain.nth_def w 5; Plain.nth_def w 6; Plain.nth_def w 7; Plain.nth_def w 8; Plain.nth_def w 9;
    Plain.nth_def w 10; Plain.nth_def w 11; Plain.nth_def w 12 in
  match w with
  | [] -> ()
  | a :: w1 -> first a w1;
  match w1 with
  | [] -> ()
  | b :: w2 -> first b w2;
  match w2 with
  | [] -> ()
  | c1 :: w3 -> first c1 w3;
  match w3 with
  | [] -> ()
  | d :: w4 -> first d w4;
    (match c with
     | Version_3 (g, h) ->
       let before = [a; b; c1; d] in
       four a b c1 d w4; lists_at before 4 h k
     | Version_4 (r, h) ->
       let table = Words_laws.items r.table 0 in let lists = Words_laws.counted h.y (Words_laws.counted h.crop []) in
       let before = a :: b :: c1 :: d :: table in
       Words_laws.items_length r.table 0;
       append_def before lists; append_def (b :: c1 :: d :: table) lists; append_def (c1 :: d :: table) lists; append_def (d :: table) lists;
       Plain.has_length_def before 53; Plain.has_length_def (b :: c1 :: d :: table) 52; Plain.has_length_def (c1 :: d :: table) 51; Plain.has_length_def (d :: table) 50;
       lists_at before 53 h k;
       if 0 <= k && k < 49 then begin
         nth_append table lists 49 k; Words_laws.item_nth r.table 0 k;
         Plain.nth_def w (4 + k); Plain.nth_def w1 (3 + k); Plain.nth_def w2 (2 + k); Plain.nth_def w3 (1 + k)
       end else ()
     | _ ->
       match w4 with [] -> () | v :: l -> first v l; match l with [] -> () | v :: l -> first v l; match l with [] -> () | v :: l -> first v l;
       match l with [] -> () | v :: l -> first v l; match l with [] -> () | v :: l -> first v l; match l with [] -> () | v :: l -> first v l;
       match l with [] -> () | v :: l -> first v l; match l with [] -> () | v :: l -> first v l; match l with [] -> () | v :: l -> first v l)

(* {1 What is written}  For version 4 the classes of the n years and then their statuses. *)

let (version_4_says @ total) (r : rule) (h : history) (t : int) (l : {l : int list | answer_to (Version_4 (r, h)) === Numbers l}) :
    {u : unit | match Corrected.answer r h with
      | Some o -> let n = size h.y in Plain.says r h o n t && Plain.has_length l (n + n)
          && (t < 1 || n < t || (Plain.nth l (t - 1) = Plain.nth o.classes (t - 1) && Plain.nth l (n + t - 1) = Plain.nth o.status (t - 1)))
      | None -> false} =
  answer_to_def (Version_4 (r, h));
  match Corrected.answer r h with
  | None -> ()
  | Some o ->
    let n = size h.y in Told.says r h o t; Plain.says_def r h o n t; length_append o.classes o.status n n;
    if 1 <= t && t <= n then begin nth_append o.classes o.status n (t - 1); nth_append o.classes o.status n (n + t - 1) end else ()
