(* Section 17, entry 298: the answer of apart_spec.ml is right by apart_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Apart_spec
open Plain
open Rows_plain
open Grid_plain
open Apart_plain
open Place_laws
open Rows_laws
open Grid_laws

(* {1 A mean of shares is a share} *)

let (part_within @ total) (u : {u : t | 0Z <= u && u <= 1_000_000Z}) (v : {v : t | 0Z <= v}) : {w : unit | 0Z <= u * v && u * v <= 1_000_000Z * v} =
  let _ : {w : unit | u * v + (1_000_000Z - u) * v = 1_000_000Z * v && 0Z <= (1_000_000Z - u) * v} = () in ()
let rec (between @ total) (c : {c : cell list | are_cells 0Z 1_000_000Z c}) (d : {d : cell list | are_cells 0Z 100_000_000_000_000Z d}) :
    {u : unit | let e = beside c d in let r = first_gap_of e in 0Z <= y_sum e && 0Z <= product_sum e && product_sum e <= 1_000_000Z * y_sum e && 0Z <= r && r <= 5Z} =
  are_cells_def 0Z 1_000_000Z c; are_cells_def 0Z 100_000_000_000_000Z d; beside_def c d; let e = beside c d in y_sum_def e; product_sum_def e; first_gap_of_def e;
  match c, d with
  | x :: c, y :: d ->
    between c d; gap_of_def { x; y }; is_cell_def 0Z 1_000_000Z x; is_cell_def 0Z 100_000_000_000_000Z y; num_def x; num_def y; if gap_of { x; y } = 0Z then part_within (num x) (num y) else ()
  | _ -> ()
let (rounds_within @ total) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z < q && p <= 1_000_000Z * q}) : {u : unit | 0Z <= nearest p q && nearest p q <= 1_000_000Z} =
  nearest_is p q; let r = nearest p q in is_nearest_def p q r;
  if r < 0Z then begin let _ : {u : unit | r * q = 0Z - q + (r + 1Z) * q && (r + 1Z) * q <= 0Z} = () in () end
  else if 1_000_000Z < r then begin let _ : {u : unit | r * q = 1_000_000Z * q + q + (r - 1_000_001Z) * q && 0Z <= (r - 1_000_001Z) * q} = () in () end else ()

let[@def transparent] mean_reason (l : word list) (k : t) : t = or_else (row_why l (tehsil_row l k) (number_at l 7Z)) (no_answer_if (weights l (tehsil_row l k) 1Z <= 0Z))
let[@def] are_forms (l : word list) (c : cell list) : bool @ ghost = ghost_ (let w = number_at l 2Z in 1Z <= w && reads l 8Z c && count c = 6Z * w && column_fits 0Z 100_000_000_000_000Z 0Z 1Z 1Z 6Z w c
  && column_fits 0Z 1_000_000Z 1Z 1Z 1Z 6Z w c && column_fits 0Z 1_000_000Z 2Z 1Z 1Z 6Z w c && column_fits 0Z 1_000_000Z 3Z 1Z 1Z 6Z w c && column_fits 0Z 1_000_000Z 4Z 1Z 1Z 6Z w c && column_fits 0Z 1_000_000Z 5Z 1Z 1Z 6Z w c)
let (tehsil_is @ total) (l : word list) (k : {k : t | 1Z <= k && k <= 5Z}) (c : {c : cell list | are_forms l c}) :
    {u : unit | let r = tehsil_row l k in let s = tehsil_share (number_at l 7Z) (number_at l 2Z) k c in is_cell 0Z 1_000_000Z s && s.why = mean_reason l k && (s.why <> 0Z || (0Z < weights l r 1Z && s.v === Some (nearest (products l r 1Z) (weights l r 1Z))))
      && (s.why = 0Z || s.v === None)} =
  are_forms_def l c; let w = number_at l 2Z in let gaps = number_at l 7Z in tehsil_share_def gaps w k c; whole_column l 8Z 0Z 6Z w c 0Z 100_000_000_000_000Z; whole_column l 8Z k 6Z w c 0Z 1_000_000Z; let xs = pick k 6Z w c in let ys = pick 0Z 6Z w c in
  let r = tehsil_row l k in tehsil_row_def l k; x_at_def r 1Z; y_at_def r 1Z; beside_is l r 1Z xs ys; let e = beside xs ys in mean_is l r gaps e; between xs ys; sums_are l r 1Z e; let f = mean_of gaps e in rounded_def 1Z f; let v = nearest (1Z * f.top) f.under in
  over_def f.lack v; missing_def f.lack; known_def v; let s = tehsil_share gaps w k c in is_cell_def 0Z 1_000_000Z s; why_pairs_def gaps e; mean_of_def gaps e; answered_def (why_pairs gaps e) (0Z < y_sum e) (product_sum e) (y_sum e);
  if f.lack = 0Z then rounds_within f.top f.under else ()

(* {1 The question of section 7} *)

let[@def] rec words_of (c : cell list) (rest : word list) : word list = match c with [] -> rest | x :: more -> Word x.v :: Word (Some x.why) :: words_of more rest
let rec (words_back @ total) (c : cell list) : {u : unit | cells_of (words_of c []) === c && words (words_of c []) = 2Z * count c} =
  words_of_def c []; let r = words_of c [] in cells_of_def r; count_def c; words_def r; words_def []; match c with [] -> () | x :: more -> words_back more; let r' = words_of more [] in cell_of_def (Word x.v) (Word (Some x.why)); words_def (Word (Some x.why) :: r')
let rec (words_join @ total) (a : cell list) (b : cell list) : {u : unit | words_of a (words_of b []) === words_of (Mix_spec.joined a b) []} =
  Mix_spec.joined_def a b; words_of_def a (words_of b []); words_of_def (Mix_spec.joined a b) []; match a with [] -> () | _ :: more -> words_join more b
(* Cells of the line, written again, are its words. *)
let rec (same_words @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && are_cells 0Z 1_000_000Z c && count c = n}) (rest : word list) : {u : unit | words_of c rest === words_from l p (2Z * n) rest} =
  reads_def l p c; are_cells_def 0Z 1_000_000Z c; count_def c; words_of_def c rest; words_from_def l p (2Z * n) rest; words_from_def l (p + 1Z) (2Z * n - 1Z) rest;
  match c with [] -> () | x :: more -> count_up more; is_read_def l p x; is_cell_def 0Z 1_000_000Z x; cell_of_def (word_at l p) (word_at l (p + 1Z)); same_words l (p + 2Z) (n - 1Z) more rest
[@@decreases n]
(* Cells of the answer, taken as words. *)
let rec (put_words @ total) (a : t option list) (o : {o : t | 0Z <= o}) (n : {n : t | 0Z <= n}) (c : {c : cell list | tail a o === put_all c && count c = n}) : {u : unit | words_of c [] === values_from a o (2Z * n) && (n = 0Z || size a = o + 2Z * n)} =
  put_all_def c; count_def c; words_of_def c []; values_from_def a o (2Z * n); values_from_def a (o + 1Z) (2Z * n - 1Z);
  match c with [] -> () | x :: more -> count_up more; put_told a o x (put_all more); put_words a (o + 2Z) (n - 1Z) more; tail_size a o; put_def x (put_all more); size_def (tail a o); size_def (Some x.why :: put_all more); (match more with [] -> put_all_def []; size_def []; count_def [] | _ :: r -> count_def more; count_up r)
[@@decreases n]
let rec (first_reads @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | reads l p c && n <= count c}) : {u : unit | let a = first_cells n c in reads l p a && count a = n} =
  first_cells_def n c; reads_def l p c; count_def c; let a = first_cells n c in reads_def l p a; count_def a; match c with [] -> () | _ :: more -> count_up more; if n = 0Z then () else first_reads l (p + 2Z) (n - 1Z) more
[@@decreases n]
(* The cell that a watershed has once is in its range, for each watershed. *)
let rec (own_fits @ total) (at : t) (w : t) (own : {o : t | 1Z <= o && o <= w}) (c : {c : cell list | column_fits 0Z 1_000_000Z at 1Z 1Z 6Z w c}) : {u : unit | are_cells 0Z 1_000_000Z (pick at 1Z 1Z (cells_behind (6Z * (own - 1Z)) c))} =
  column_fits_def 0Z 1_000_000Z at 1Z 1Z 6Z w c; cells_behind_def 0Z c; if own = 1Z then () else begin behind_twice (6Z * (own - 2Z)) 6Z c; own_fits at (w - 1Z) (own - 1Z) (cells_behind 6Z c) end
[@@decreases own]
let (head_fits @ total) (at : {at : t | 1Z <= at}) (m : cell list) (b : {b : cell list | b === cells_behind (at - 1Z) (cells_behind 1Z m) && are_cells 0Z 1_000_000Z (pick at 1Z 1Z m)}) : {u : unit | match b with [] -> true | x :: r -> is_cell 0Z 1_000_000Z x && r === cells_behind at (cells_behind 1Z m)} =
  behind_twice (at - 1Z) 1Z m; pick_def at 1Z 1Z m; every_def 1Z 1Z b; are_cells_def 0Z 1_000_000Z (pick at 1Z 1Z m); let d = cells_behind 1Z m in behind_twice 1Z (at - 1Z) d; cells_behind_def 1Z b; match b with [] -> () | _ :: r -> cells_behind_def 0Z r
let (five_cells @ total) (l : word list) (own : t) (c : {c : cell list | are_forms l c && 1Z <= own && own <= number_at l 2Z}) :
    {u : unit | let a = first_cells 5Z (cells_behind (6Z * own - 5Z) c) in reads l (12Z * own - 2Z) a && are_cells 0Z 1_000_000Z a && count a = 5Z} =
  are_forms_def l c; let w = number_at l 2Z in behind_reads l 8Z (6Z * own - 5Z) c; let b = cells_behind (6Z * own - 5Z) c in first_reads l (12Z * own - 2Z) 5Z b;
  let m = cells_behind (6Z * (own - 1Z)) c in behind_twice 1Z (6Z * (own - 1Z)) c; own_fits 1Z w own c; own_fits 2Z w own c; own_fits 3Z w own c; own_fits 4Z w own c; own_fits 5Z w own c;
  cells_behind_def 0Z b; let b2 = cells_behind 1Z b in let b3 = cells_behind 2Z b in let b4 = cells_behind 3Z b in let b5 = cells_behind 4Z b in head_fits 1Z m b; head_fits 2Z m b2; head_fits 3Z m b3; head_fits 4Z m b4; head_fits 5Z m b5;
  let high = 1_000_000Z in first_cells_def 5Z b; first_cells_def 4Z b2; first_cells_def 3Z b3; first_cells_def 2Z b4; first_cells_def 1Z b5; let b6 = cells_behind 5Z b in first_cells_def 0Z b6;
  are_cells_def 0Z high (first_cells 5Z b); are_cells_def 0Z high (first_cells 4Z b2); are_cells_def 0Z high (first_cells 3Z b3); are_cells_def 0Z high (first_cells 2Z b4); are_cells_def 0Z high (first_cells 1Z b5); are_cells_def 0Z high (first_cells 0Z b6)

let rec (join_parts @ total) (a : cell list) (b : cell list) : {u : unit | let j = Mix_spec.joined a b in first_cells (count a) j === a && cells_behind (count a) j === b && count j = count a + count b} =
  let j = Mix_spec.joined a b in Mix_spec.joined_def a b; count_def a; count_def j; count_up a; first_cells_def (count a) j; cells_behind_def (count a) j; match a with [] -> () | _ :: more -> count_up more; join_parts more b
let rec (join_fits @ total) (a : {a : cell list | are_cells 0Z 1_000_000Z a}) (b : {b : cell list | are_cells 0Z 1_000_000Z b}) : {u : unit | are_cells 0Z 1_000_000Z (Mix_spec.joined a b)} =
  Mix_spec.joined_def a b; are_cells_def 0Z 1_000_000Z a; are_cells_def 0Z 1_000_000Z (Mix_spec.joined a b); match a with [] -> () | _ :: more -> join_fits more b
let (first_put @ total) (n : {n : t | 0Z <= n}) (f : cell) (r : t option list) : {u : unit | first_values (n + 2Z) (put f r) === put f (first_values n r)} =
  put_def f r; put_def f (first_values n r); first_values_def (n + 2Z) (put f r); first_values_def (n + 1Z) (Some f.why :: r)
let (first_leaders @ total) (n : {n : t | 0Z <= n}) (l : cell list) (r : t option list) : {u : unit | first_values (n + 6Z) (Mix_spec.two_largest l r) === Mix_spec.two_largest l (first_values n r)} =
  Mix_spec.two_largest_def l r; Mix_spec.two_largest_def l (first_values n r); let first = Mix_spec.leads 0Z 1Z l in let second = Mix_spec.leads first.Mix_spec.place 1Z l in let answer = sum l <> 0Z in
  let f = figure l answer first.Mix_spec.place in let g = figure l answer second.Mix_spec.place in let h = figure l answer (Mix_spec.alike first.Mix_spec.share l) in first_put n h r; first_put (n + 2Z) g (put h r); first_put (n + 4Z) f (put g (put h r))
let (behind_leaders @ total) (a : t option list) (o : {o : t | 0Z <= o}) (l : cell list) (r : {r : t option list | tail a o === Mix_spec.two_largest l r}) : {u : unit | tail a (o + 6Z) === r} =
  Mix_spec.two_largest_def l r; let first = Mix_spec.leads 0Z 1Z l in let second = Mix_spec.leads first.Mix_spec.place 1Z l in let answer = sum l <> 0Z in
  let f = figure l answer first.Mix_spec.place in let g = figure l answer second.Mix_spec.place in let h = figure l answer (Mix_spec.alike first.Mix_spec.share l) in put_told a o f (put g (put h r)); put_told a (o + 2Z) g (put h r); put_told a (o + 4Z) h r

let (mix_right @ total) (l : word list) (c : {c : cell list | are_forms l c && 1Z <= number_at l 4Z && number_at l 4Z <= number_at l 2Z && is_from_to 0Z (word_at l 5Z) 1Z && is_from_to 0Z (word_at l 6Z) 1_000Z})
    (a : {a : t option list | a === Some 0Z :: put_apart (number_at l 4Z) (number (word_at l 5Z)) (number (word_at l 6Z)) (number_at l 7Z) (number_at l 2Z) c}) :
    {u : unit | Mix_plain.mix_says (mix_line l a) (first_values 15Z a) && size a = 25Z && tail a 15Z === put_all (tehsil_shares (number_at l 7Z) (number_at l 2Z) c)} =
  let own = number_at l 4Z in let on = number (word_at l 5Z) in let limit = number (word_at l 6Z) in let gaps = number_at l 7Z in let w = number_at l 2Z in put_apart_def own on limit gaps w c;
  let x = first_cells 5Z (cells_behind (6Z * own - 5Z) c) in let y = tehsil_shares gaps w c in tehsil_shares_def gaps w c; five_cells l own c; let high = 1_000_000Z in
  tehsil_is l 1Z c; tehsil_is l 2Z c; tehsil_is l 3Z c; tehsil_is l 4Z c; tehsil_is l 5Z c; let y5 = [ tehsil_share gaps w 5Z c ] in let y4 = tehsil_share gaps w 4Z c :: y5 in let y3 = tehsil_share gaps w 3Z c :: y4 in let y2 = tehsil_share gaps w 2Z c :: y3 in
  are_cells_def 0Z high y; are_cells_def 0Z high y2; are_cells_def 0Z high y3; are_cells_def 0Z high y4; are_cells_def 0Z high y5; are_cells_def 0Z high []; count_def y; count_def y2; count_def y3; count_def y4; count_def y5; count_def [];
  let d = Mix_spec.differ (Mix_spec.level on limit) x y in let r3 = put_all y in let r2 = Mix_spec.two_largest y r3 in let r1 = Mix_spec.two_largest x r2 in
  tail_def a 1Z; tail_def (put d r1) 0Z; put_told a 1Z d r1; behind_leaders a 3Z x r2; behind_leaders a 9Z y r3; put_words a 15Z 5Z y;
  first_values_def 0Z r3; first_leaders 0Z y r3; first_leaders 6Z x r2; first_put 12Z d r1; first_values_def 15Z a;
  let q = mix_line l a in mix_line_def l a; let ws = words_of y [] in same_words l (12Z * own - 2Z) 5Z x ws; words_join x y; let j = Mix_spec.joined x y in words_back j; join_parts x y; join_fits x y; Mix_spec.mix_reply_def q;
  let b = Mix_spec.mix_reply q in Mix_laws.mix_told q; settled_def (Mix_plain.mix_question q) (Mix_plain.mix_argument q) (Mix_plain.mix_size q) (Mix_plain.mix_range q) (Mix_plain.mix_says q b) b; answer_is b; alone_def b 2Z; alone_def b 11Z; alone_def b 12Z; alone_def b 13Z;
  gives_def b 0Z 0Z; gives_def b 0Z 2Z; gives_def b 0Z 11Z; gives_def b 0Z 12Z; gives_def b 0Z 13Z
let (means_right @ total) (l : word list) (c : {c : cell list | are_forms l c}) (a : {a : t option list | tail a 15Z === put_all (tehsil_shares (number_at l 7Z) (number_at l 2Z) c)}) :
    {u : unit | tehsil_mean l a 1Z && tehsil_mean l a 2Z && tehsil_mean l a 3Z && tehsil_mean l a 4Z && tehsil_mean l a 5Z} =
  let gaps = number_at l 7Z in let w = number_at l 2Z in tehsil_shares_def gaps w c; let y5 = [ tehsil_share gaps w 5Z c ] in let y4 = tehsil_share gaps w 4Z c :: y5 in let y3 = tehsil_share gaps w 3Z c :: y4 in let y2 = tehsil_share gaps w 2Z c :: y3 in let y = tehsil_shares gaps w c in
  put_all_def y; put_all_def y2; put_all_def y3; put_all_def y4; put_all_def y5; put_told a 15Z (tehsil_share gaps w 1Z c) (put_all y2); put_told a 17Z (tehsil_share gaps w 2Z c) (put_all y3); put_told a 19Z (tehsil_share gaps w 3Z c) (put_all y4);
  put_told a 21Z (tehsil_share gaps w 4Z c) (put_all y5); put_told a 23Z (tehsil_share gaps w 5Z c) (put_all []);
  let one (k : {k : t | 1Z <= k && k <= 5Z && (let s = tehsil_share (number_at l 7Z) (number_at l 2Z) k c in out a (13Z + 2Z * k) === s.v && out a (14Z + 2Z * k) === Some s.why)}) : {u : unit | tehsil_mean l a k} =
    tehsil_is l k c; tehsil_mean_def l a k; let r = tehsil_row l k in let p = products l r 1Z in let q = weights l r 1Z in let s = mean_reason l k in over_def s (nearest p q); missing_def s; known_def (nearest p q); quotient_told a (13Z + 2Z * k) s p q in
  one 1Z; one 2Z; one 3Z; one 4Z; one 5Z

let (apart_told @ total) (l : word list) : {u : unit | let a = apart_reply l in settled (grid_question l 8Z 6Z 0Z) (apart_argument l) (once_size l) (apart_range l) (apart_says l a) a} =
  let a = apart_reply l in settled_def (grid_question l 8Z 6Z 0Z) (apart_argument l) (once_size l) (apart_range l) (apart_says l a) a;
  apart_reply_def l; grid_question_def l 8Z 6Z 0Z; apart_argument_def l; once_size_def l; apart_range_def l; apart_says_def l a; answer_is a; watershed_size_def l 6Z 0Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 8Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 6Z 0Z w y rest; has_no_years_def w y; outside_def 1Z w 100_000Z;
    argument_is l 4Z 1Z w; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1_000Z; argument_is l 7Z 0Z 1Z;
    if grid_question l 8Z 6Z 0Z && not (apart_argument l) && not (once_size l) then begin
      let c = cells_of rest in reads_all l 8Z (6Z * w); let high = 1_000_000Z in is_area_def 0Z 1Z 1Z 6Z w c; bad_areas_def l 8Z 2Z 1Z 12Z;
      is_form_def 1Z w c; is_form_def 2Z w c; is_form_def 3Z w c; is_form_def 4Z w c; is_form_def 5Z w c; bad_form_def l 10Z; bad_form_def l 12Z; bad_form_def l 14Z; bad_form_def l 16Z; bad_form_def l 18Z;
      column_is l 8Z 0Z 1Z 1Z 6Z w c 0Z 100_000_000_000_000Z; column_is l 8Z 1Z 1Z 1Z 6Z w c 0Z high; column_is l 8Z 2Z 1Z 1Z 6Z w c 0Z high; column_is l 8Z 3Z 1Z 1Z 6Z w c 0Z high; column_is l 8Z 4Z 1Z 1Z 6Z w c 0Z high; column_is l 8Z 5Z 1Z 1Z 6Z w c 0Z high;
      if apart_range l then () else begin are_forms_def l c; mix_right l c a; means_right l c a end end
    else ()
  | _ -> ()

(* {1 No other answer} *)

let (out_same @ total) (a : t option list) (b : t option list) (l : word list) (k : {k : t | tehsil_mean l a k && tehsil_mean l b k}) : {u : unit | let o = 13Z + 2Z * k in out a o === out b o && out a (o + 1Z) === out b (o + 1Z)} =
  let o = 13Z + 2Z * k in tehsil_mean_def l a k; tehsil_mean_def l b k; let r = tehsil_row l k in let p = products l r 1Z in let q = weights l r 1Z in let s = mean_reason l k in
  is_quotient_def a o s p q; is_quotient_def b o s p q; gives_def a (o + 1Z) s; gives_def b (o + 1Z) s; is_none_def a o; is_none_def b o; match out a o, out b o with Some x, Some y -> nearest_one p q x y | _ -> ()
let (same_line @ total) (l : word list) (a : t option list)
    (b : {b : t option list | out a 15Z === out b 15Z && out a 16Z === out b 16Z && out a 17Z === out b 17Z && out a 18Z === out b 18Z && out a 19Z === out b 19Z && out a 20Z === out b 20Z && out a 21Z === out b 21Z && out a 22Z === out b 22Z
      && out a 23Z === out b 23Z && out a 24Z === out b 24Z}) : {u : unit | mix_line l a === mix_line l b} =
  mix_line_def l a; mix_line_def l b;
  let unfold (c : t option list) : {u : unit | values_from c 15Z 10Z === [ Word (out c 15Z); Word (out c 16Z); Word (out c 17Z); Word (out c 18Z); Word (out c 19Z); Word (out c 20Z); Word (out c 21Z); Word (out c 22Z); Word (out c 23Z); Word (out c 24Z) ]} =
    values_from_def c 15Z 10Z; values_from_def c 16Z 9Z; values_from_def c 17Z 8Z; values_from_def c 18Z 7Z; values_from_def c 19Z 6Z; values_from_def c 20Z 5Z; values_from_def c 21Z 4Z; values_from_def c 22Z 3Z; values_from_def c 23Z 2Z; values_from_def c 24Z 1Z;
    values_from_def c 25Z 0Z in unfold a; unfold b
(* Two lists with the same first [n] values, and the values behind these are the same up to [o]. *)
let rec (first_same @ total) (a : t option list) (b : t option list) (n : {n : t | 0Z <= n && first_values n a === first_values n b && n <= size a && n <= size b}) (i : {i : t | 0Z <= i && i < n}) : {u : unit | out a i === out b i} =
  first_values_def n a; first_values_def n b; size_def a; size_def b; out_def a i; out_def b i; match a, b with _ :: r, _ :: s -> if i = 0Z then () else first_same r s (n - 1Z) (i - 1Z) | _ -> ()
let rec (first_before @ total) (a : t option list) (b : t option list) (n : {n : t | 0Z <= n && first_values n a === first_values n b && n <= size a && n <= size b}) (i : {i : t | 0Z <= i && i <= n}) : {u : unit | same_before a b i} =
  same_before_def a b i; if i = 0Z then () else begin first_same a b n (i - 1Z); first_before a b n (i - 1Z) end
[@@decreases i]
let (apart_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && apart_says l a}) (b : {b : t option list | gives b 0Z 0Z && apart_says l b}) : {u : unit | a === b} =
  apart_says_def l a; apart_says_def l b; out_same a b l 1Z; out_same a b l 2Z; out_same a b l 3Z; out_same a b l 4Z; out_same a b l 5Z; same_line l a b; let x = first_values 15Z a in let y = first_values 15Z b in
  first_values_def 15Z a; first_values_def 15Z b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; gives_def x 0Z 0Z; gives_def y 0Z 0Z; out_def x 0Z; out_def y 0Z; size_def a; size_def b; Mix_laws.mix_one (mix_line l a) x y;
  first_before a b 15Z 15Z; same_before_def a b 16Z; same_before_def a b 17Z; same_before_def a b 18Z; same_before_def a b 19Z; same_before_def a b 20Z; same_before_def a b 21Z; same_before_def a b 22Z; same_before_def a b 23Z; same_before_def a b 24Z; same_before_def a b 25Z;
  same_list a b
