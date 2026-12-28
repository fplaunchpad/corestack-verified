(* A whole map with [again], proved from the numbers of its bytes to those of OUT. The numbers of both were
   written by hand. A character of a file has no number in a proof, so [holds] says which numbers its bytes stand for. *)
open Years_spec
open Corrected
open Map_spec

(* From byte [at] on, the file has the numbers of [l]. *)
let[@def] rec holds (b : bytes) (at : int) (l : int list) = match l with [] -> true | v :: later -> byte b at = v && holds b (at + 1) later

let rec (row_is @ total) (b : bytes) (at : int) (n : {n : int | 0 <= n && n <= 1000}) (l : {l : int list | holds b at l && Plain.has_length l n}) : {u : unit | row b at n === l} =
  row_def b at n; holds_def b at l; Plain.has_length_def l n; match l with [] -> () | _ :: later -> row_is b (at + 1) (n - 1) later
[@@decreases let n : int = n in n]

let table = [0; 0; 0; 1; 1; 1; 1;  0; 0; 1; 0; 0; 0; 0;  1; 1; 0; 1; 1; 1; 1;  1; 0; 1; 0; 1; 1; 1;  1; 0; 1; 1; 0; 1; 1;  0; 0; 1; 1; 1; 0; 1;  1; 0; 1; 1; 1; 1; 0]

let (table_is @ total) (b : {b : bytes | holds b 4 table && byte b 1 = 0 && byte b 2 = 0 && byte b 3 = 1}) : {u : unit | rule_in b === Edges.ask 0 0 1} =
  Table.words (); Table.good (); Words_laws.items_length Table.default 0; row_is b 4 49 table; rule_in_def b; Words_laws.table_from table 0;
  Words_laws.same_array (Words.filled Words.zeros_49 0 table) Table.default (fun k -> Words_laws.table_from table k; Words_laws.item_nth Table.default 0 k)

let (six @ total) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) : {u : unit | Plain.has_length [a; b; c; d; e; f] 6} =
  Plain.has_length_def [a; b; c; d; e; f] 6; Plain.has_length_def [b; c; d; e; f] 5; Plain.has_length_def [c; d; e; f] 4; Plain.has_length_def [d; e; f] 3; Plain.has_length_def [e; f] 2; Plain.has_length_def [f] 1; Plain.has_length_def [] 0

(* Six years and two pixels: examples 9 b and 9 d of the rule. *)
let (two_pixels @ total)
    (b : {b : bytes | Iarray.length b = 77 && holds b 0 [6; 0; 0; 1] && holds b 4 table
      && holds b 53 [6; 7; 6; 7; 8; 6] && holds b 59 [9; 9; 9; 9; 9; 9]
      && holds b 65 [1; 7; 1; 8; 7; 1] && holds b 71 [9; 9; 9; 9; 9; 9]})
    (p : {p : int | -1 <= p && p <= 1}) (t : {t : int | 1 <= t && t <= 6}) :
    {u : unit | pixels b = 2 && before 6 p t = 6 * (p + 1) + (t - 1)
      && in_row b p t = Plain.nth (if p = -1 then [1; 1; 1; 1; 1; 0] else if p = 0 then [6; 6; 6; 6; 6; 6] else [1; 1; 1; 1; 1; 1]) (t - 1)} =
  holds_def b 0 [6; 0; 0; 1]; holds_def b 1 [0; 0; 1]; holds_def b 2 [0; 1]; holds_def b 3 [1]; table_is b;
  let r = Edges.ask 0 0 1 in
  Table.good (); rule_good_def r; yes_or_no_def 0; yes_or_no_def 1; header_good_def b; pixels_def b;
  start_def 6 0; start_def 6 1; before_def 6 p t; before_def 6 0 t; before_def 6 (-1) t;
  let pixel_is (p : {p : int | p = 0 || p = 1}) (at : {i : int | i = start 6 p}) (y : {y : int list | holds b at y && Plain.has_length y 6}) (crop : {l : int list | holds b (at + 6) l && Plain.has_length l 6})
      (o : {o : result | answer r { y; crop } === Some o}) : {u : unit | pixel b p === o && history_good (history_at b 6 at)} =
    row_is b at 6 y; row_is b (at + 6) 6 crop; history_at_def b 6 at; pixel_def b p; answer_def r { y; crop } in
  six 6 7 6 7 8 6; six 1 7 1 8 7 1; six 9 9 9 9 9 9; Edges.ex_9_b (); Edges.ex_9_d ();
  let last = [1; 1; 1; 1; 1; 0] in
  pixel_is 0 53 [6; 7; 6; 7; 8; 6] [9; 9; 9; 9; 9; 9] { classes = [6; 6; 6; 6; 6; 6]; status = last };
  pixel_is 1 65 [1; 7; 1; 8; 7; 1] [9; 9; 9; 9; 9; 9] { classes = [1; 1; 1; 1; 1; 1]; status = last };
  pixels_from_def b 6 53; pixels_from_def b 6 65; pixels_from_def b 6 77;
  in_row_def b p t; status_at_def 6 t;
  Plain.nth_def last (t - 1); Plain.nth_def [1; 1; 1; 1; 0] (t - 2); Plain.nth_def [1; 1; 1; 0] (t - 3); Plain.nth_def [1; 1; 0] (t - 4); Plain.nth_def [1; 0] (t - 5); Plain.nth_def [0] (t - 6)
