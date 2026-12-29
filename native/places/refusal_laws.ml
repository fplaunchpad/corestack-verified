(* The two statements say the same of what a question is and why it is refused. What is not refused has the properties that the laws of the sections ask for. *)
open Form_spec
open Shapes_plain
open Refusal_plain
module F = Form_spec
module N = Refusal_spec
module R = Region_spec
module L = Region_laws

let rec (count_told @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> {u : unit | Bigint.( <= ) 0Z (count_of l) && count_of l = L.long l} = fun l -> count_of_def l; L.long_def l; match l with [] -> () | _ :: later -> count_told later
let rec (size_told @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> (n : {n : int | 0 <= n}) -> {u : unit | F.has_size l n = (count_of l = Bigint.of_int n)} =
  fun l n -> F.has_size_def l n; count_of_def l; match l with [] -> () | _ :: later -> count_told later; if n <= 0 then () else size_told later (n - 1)
let rec (left_told @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> (n : {n : int | -1 <= n && n <= 1_000_000_000_000}) ->
    {u : unit | let r = N.left l n in -1 <= r && r <= n && Bigint.of_int r = (if n < 0 then -1Z else if Bigint.( <= ) (count_of l) (Bigint.of_int n) then Bigint.sub (Bigint.of_int n) (count_of l) else -1Z)} =
  fun l n -> N.left_def l n; count_of_def l; match l with [] -> () | _ :: later -> count_told later; if n <= 0 then () else left_told later (n - 1)

(* {1 What a question is} *)

let (line_told @ total) (section : {s : int | 3 <= s && s <= 9}) (second : bool) (h : line) : {u : unit | line_is section second h = F.line_fits (F.form_of section second) h} =
  line_is_def section second h; F.form_of_def section second; F.line_fits_def (F.form_of section second) h; has_number_def h; is_outline_def h; is_nowhere_def h; one_row_def h; no_row_def h;
  size_told h.rows 3; size_told h.rows 1; size_told h.rows 0; F.all_given_def h.rows; count_of_def h.rows; match h.rows with [] -> () | _ :: more -> count_told more; F.all_given_def more; count_of_def more; (match more with [] -> () | _ :: rest -> count_told rest)
let rec (lines_told @ total) (section : {s : int | 3 <= s && s <= 9}) (second : bool) (l : line list) : {u : unit | lines_are section second l = F.lines_fit (F.form_of section second) l} =
  lines_are_def section second l; F.lines_fit_def (F.form_of section second) l; match l with [] -> () | h :: later -> line_told section second h; lines_told section second later
let (question_told @ total) (q : question) : {u : unit | is_question q = F.fits q} =
  is_question_def q; F.fits_def q; F.arguments_fit_def q; size_told q.asked 3; size_told q.asked 0; size_told q.one 1; size_told q.two 0; let s = q.section in if 3 <= s && s <= 9 then begin lines_told s false q.one; lines_told s true q.two end else ()

(* {1 The reasons} *)

let rec (blank_told @ total) (l : row list) : {u : unit | some_blank l = not (N.no_blank l)} = some_blank_def l; N.no_blank_def l; match l with [] -> () | r :: later -> Names_laws.blank_told r; blank_told later
let (argument_told @ total) (q : {q : question | F.fits q}) : {u : unit | bad_argument q = not (N.arguments_right q)} =
  bad_argument_def q; N.arguments_right_def q; blank_told q.asked; N.choice_def q.a; N.choice_def q.b; beyond_def 0 q.a 1; beyond_def 0 q.b 1_000_000; beyond_def 1 q.a 1_000; beyond_def 0 q.b 1; beyond_def 1 q.c 1_000; F.fits_def q; F.arguments_fit_def q

let[@def transparent] rest_of (n : int) (c : Bigint.t) : Bigint.t = if n < 0 then -1Z else if Bigint.( <= ) c (Bigint.of_int n) then Bigint.sub (Bigint.of_int n) c else -1Z
let (one_less @ total) (n : {n : int | -1 <= n && n <= 1_000_000_000_000}) : {u : unit | let r = N.less n in -1 <= r && r <= n && Bigint.of_int r = rest_of n 1Z} = N.less_def n
let rec (left_rings_told @ total) (l : corner list list) (n : {n : int | -1 <= n && n <= 1_000_000_000_000}) :
    {u : unit | let r = N.left_rings l n in -1 <= r && r <= n && Bigint.( <= ) 0Z (rings_and_corners l) && Bigint.of_int r = rest_of n (rings_and_corners l)} =
  N.left_rings_def l n; rings_and_corners_def l; match l with [] -> () | r :: later -> one_less n; left_told r (N.less n); count_told r; left_rings_told later (N.left r (N.less n))
let rec (left_parts_told @ total) (l : outline) (n : {n : int | -1 <= n && n <= 1_000_000_000_000}) :
    {u : unit | let r = N.left_parts l n in -1 <= r && r <= n && Bigint.( <= ) 0Z (all_things l) && Bigint.of_int r = rest_of n (all_things l)} =
  N.left_parts_def l n; all_things_def l; match l with [] -> () | r :: later -> one_less n; left_rings_told r (N.less n); left_parts_told later (N.left_rings r (N.less n))
let rec (left_lines_told @ total) (l : line list) (n : {n : int | -1 <= n && n <= 1_000_000_000_000}) :
    {u : unit | let r = N.left_lines l n in -1 <= r && r <= n && Bigint.( <= ) 0Z (things_of l) && Bigint.of_int r = rest_of n (things_of l)} =
  N.left_lines_def l n; things_of_def l;
  match l with [] -> () | h :: later -> parts_of_def h; all_things_def []; let o = parts_of h in left_parts_told o n; left_lines_told later (match h.place with Shape o -> N.left_parts o n | _ -> n)
let (within_told @ total) : ('a : immutable_data). (l : 'a list) @ immutable total -> (n : {n : int | 0 <= n && n <= 1_000_000_000_000}) -> {u : unit | N.within l n = Bigint.( <= ) (count_of l) (Bigint.of_int n)} = fun l n -> N.within_def l n; left_told l n
let rec (there_told @ total) (v : int) (l : int list) : {u : unit | is_there v l = N.member v l} = is_there_def v l; N.member_def v l; match l with [] -> () | _ :: later -> there_told v later
let rec (twice_told @ total) (l : int list) : {u : unit | twice_there l = not (N.distinct l)} = twice_there_def l; N.distinct_def l; match l with [] -> () | v :: later -> there_told v later; twice_told later
let rec (rows_told @ total) (l : row list) : {u : unit | long_row l = not (N.short_rows l) && twice_in_row l = not (N.distinct_rows l)} =
  long_row_def l; N.short_rows_def l; twice_in_row_def l; N.distinct_rows_def l; match l with [] -> () | r :: later -> rows_told later; (match r with None -> () | Some t -> within_told t 1_000; twice_told t)
let rec (long_told @ total) (l : line list) : {u : unit | long_line l = not (N.short_lines l) && twice_in_line l = not (N.distinct_lines l)} =
  long_line_def l; N.short_lines_def l; twice_in_line_def l; N.distinct_lines_def l; match l with [] -> () | h :: later -> rows_told h.rows; long_told later
let (size_right_told @ total) (q : {q : question | F.fits q && N.arguments_right q}) : {u : unit | bad_size q = not (N.sizes_right q)} =
  bad_size_def q; N.sizes_right_def q; within_told q.one 10_000_000; within_told q.two 10_000_000; within_told q.two 1_000; left_lines_told q.one 100_000_000; left_lines_told q.two (N.left_lines q.one 100_000_000);
  rows_told q.asked; long_told q.one; long_told q.two; N.arguments_right_def q; big_def q.c; if q.section = 9 then size_told q.one q.c else ()

let (corner_told @ total) (p : corner) : {u : unit | far_corner p = not (N.corner_right p)} = far_corner_def p; N.corner_right_def p; beyond_def (-180_000_000_000_000_000) p.x 180_000_000_000_000_000; beyond_def (-60_000_000_000_000_000) p.y 60_000_000_000_000_000
let rec (far_ring_told @ total) (l : corner list) : {u : unit | far_in_ring l = not (N.corners_right l)} = far_in_ring_def l; N.corners_right_def l; match l with [] -> () | p :: later -> corner_told p; far_ring_told later
let rec (far_part_told @ total) (l : corner list list) : {u : unit | far_in_part l = not (N.rings_right l)} = far_in_part_def l; N.rings_right_def l; match l with [] -> () | p :: later -> far_ring_told p; far_part_told later
let rec (far_outline_told @ total) (l : outline) : {u : unit | far_in_outline l = not (N.parts_right l)} = far_in_outline_def l; N.parts_right_def l; match l with [] -> () | p :: later -> far_part_told p; far_outline_told later
let rec (class_told @ total) (l : int list) (high : int) : {u : unit | bad_class l high = not (N.all_between 1 high l)} = bad_class_def l high; N.all_between_def 1 high l; match l with [] -> () | k :: later -> beyond_def 1 k high; class_told later high
let rec (bad_row_told @ total) (l : row list) (high : int) : {u : unit | bad_row l high = not (N.rows_between 1 high l)} = bad_row_def l high; N.rows_between_def 1 high l; match l with [] -> () | r :: later -> bad_row_told later high; (match r with None -> () | Some t -> class_told t high)
let rec (lines_range @ total) (q : question) (second : bool) (l : line list) : {u : unit | bad_line q second l = not (N.lines_right q second l)} =
  bad_line_def q second l; N.lines_right_def q second l;
  match l with [] -> () | h :: later ->
    lines_range q second later; N.line_right_def q second h; N.limits_of_def q second; far_place_def h; N.place_right_def h.place; parts_of_def h; far_outline_told (parts_of h); N.parts_right_def []; bad_row_told h.rows q.c;
    (match h.place with At p -> corner_told p | _ -> ());
    (match h.number with None -> () | Some v -> bad_number_def q second v; beyond_def 1 v 1_000_000_000; beyond_def 1 v 1_000_000_000_000; beyond_def (-1_000_000_000) v 1_000_000_000; beyond_def 1 v q.a; beyond_def 0 v 20_015_114)
let (reason_told @ total) (q : {q : question | F.fits q}) : {u : unit | reason q = Bigint.of_int (N.reason q)} =
  reason_def q; N.reason_def q; argument_told q; if N.arguments_right q then size_right_told q else (); N.ranges_right_def q; lines_range q false q.one; lines_range q true q.two

(* {1 What is known of a question that is not refused} *)

let (length_told @ total) (q : {q : question | F.fits q && N.reason q = 0}) : {u : unit | Bigint.( <= ) (L.long q.one) 10_000_000Z && Bigint.( <= ) (L.long q.two) 10_000_000Z} =
  N.reason_def q; N.sizes_right_def q; within_told q.one 10_000_000; within_told q.two 10_000_000; count_told q.one; count_told q.two
let rec (from_1 @ total) (q : question) (second : bool) (l : {l : line list | N.lines_right q second l && 1 <= (N.limits_of q second).N.low}) (v : {v : int | v <= 0}) : {u : unit | not (R.has_number v l)} =
  N.lines_right_def q second l; R.has_number_def v l; match l with [] -> () | h :: later -> N.line_right_def q second h; R.is_numbered_def v h; from_1 q second later v
let rec (groups_told @ total) (q : {q : question | q.section = 9}) (m : {m : line list | F.lines_fit (F.form_of 9 true) m && N.lines_right q true m}) : {u : unit | Group_laws.groups_fit q.c m} =
  Group_laws.groups_fit_def q.c m; F.lines_fit_def (F.form_of 9 true) m; N.lines_right_def q true m; F.form_of_def 9 true;
  match m with [] -> () | h :: later -> F.line_fits_def (F.form_of 9 true) h; N.line_right_def q true h; F.has_size_def h.rows 1; F.all_given_def h.rows; N.rows_between_def 1 q.c h.rows; groups_told q later
