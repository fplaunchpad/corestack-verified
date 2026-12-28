(* Section 3: the answer of the definition is right by plain.ml. The rows [ks] stand from place [i] on, and [records] is the second table with [n] values in
   each line. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws
open Cell_laws

let[@def] records_at (l : word list) (n : t) (records : layer) : bool @ ghost = ghost_ (0Z <= n && layer_stands l (second l) (-1Z) records && all_with n (lines_in records))
let (record_is @ total) (l : word list) (n : t) (records : {x : layer | records_at l n x}) (i : t) : {u : unit | (record l i).key = number_at l i && is_look (record l i) n (look records n (number_at l i))} =
  records_at_def l n records; let v = record l i in record_def l i; kept_at_def v n records; look_told v n records

let rec (counts_are @ total) (l : word list) (n : t) (records : {x : layer | records_at l n x}) (i : t) (ks : {ks : t list | nums l i ks}) :
    {u : unit | let x = looks records n ks in let stop = i + length ks in rows x = length ks && unnumbered x = no_number l i stop && matched x = with_record l i stop && 0Z <= matched x} =
  let x = looks records n ks in let stop = i + length ks in
  nums_def l i ks; length_def ks; length_up ks; looks_def records n ks; rows_def x; unnumbered_def x; matched_def x; no_number_def l i stop; with_record_def l i stop;
  match ks with
  | [] -> ()
  | k :: r -> length_up r; record_is l n records i; is_look_def (record l i) n (look records n k); one_if_def (k < 1Z); one_if_def ((look records n k).state_ = 0Z); counts_are l n records (i + 1Z) r
let rec (comes_is @ total) (l : word list) (n : t) (records : layer) (i : t) (ks : {ks : t list | nums l i ks}) (w : t) : {u : unit | comes w (looks records n ks) === comes_again l w i (i + length ks)} =
  nums_def l i ks; length_def ks; length_up ks; looks_def records n ks; comes_def w (looks records n ks); comes_again_def l w i (i + length ks);
  match ks with [] -> () | k :: r -> length_up r; look_def records n k; comes_is l n records (i + 1Z) r w
let rec (villages_are @ total) (l : word list) (n : t) (records : {x : layer | records_at l n x}) (i : t) (ks : {ks : t list | nums l i ks}) (only : bool) :
    {u : unit | villages only (looks records n ks) = last_ones l i (i + length ks) only && 0Z <= villages only (looks records n ks)} =
  let x = looks records n ks in let stop = i + length ks in
  nums_def l i ks; length_def ks; length_up ks; looks_def records n ks; villages_def only x; last_ones_def l i stop only;
  match ks with
  | [] -> ()
  | k :: r ->
    length_up r; record_is l n records i; let c = look records n k in is_look_def (record l i) n c; comes_is l n records (i + 1Z) r k;
    one_if_def (1Z <= c.key_ && (not only || c.state_ = 0Z) && not (comes c.key_ (looks records n r))); villages_are l n records (i + 1Z) r only
let rec (unused_is @ total) (l : word list) (n : t) (records : layer) (ks : {ks : t list | nums l 7Z ks && number_at l 6Z = length ks}) (p : t) (xs : {xs : line list | lines_stand l p (-1Z) xs}) :
    {u : unit | unused (looks records n ks) xs = in_no_row l p (how_many xs)} =
  lines_stand_def l p (-1Z) xs; how_many_def xs; unused_def (looks records n ks) xs; in_no_row_def l p (how_many xs);
  match xs with
  | [] -> ()
  | x :: r ->
    many_up r; line_stands_def l p (-1Z) x; let next = behind_line l p (-1Z) in last_is l next (-1Z) r x.key; comes_is l n records 7Z ks x.key;
    one_if_def (not (has_line x.key r) && not (comes x.key (looks records n ks))); unused_is l n records ks next r

let rec (values_are @ total) (v : view) (j : t) (n : t) (c : {c : figure list | cells_are v j c && count c = n - j}) (rest : t list) (a : t list) (o : {o : t | is_tail a o (values c rest)}) :
    {u : unit | fields_say v j n a o && is_tail a (o + 2Z * (n - j)) rest} =
  cells_are_def v j c; count_def c; count_up c; values_def c rest; fields_say_def v j n a o;
  match c with [] -> () | x :: r -> count_up r; is_cell_def v j x; figure_told a o x (values r rest) (why v j) (seen v j); values_are v (j + 1Z) n r rest a (o + 2Z)
let rec (rows_are @ total) (l : word list) (n : {n : t | n = number_at l 1Z}) (records : {x : layer | records_at l n x}) (i : t) (ks : {ks : t list | nums l i ks}) (a : t list) (o : {o : t | is_tail a o (row_values (looks records n ks))}) :
    {u : unit | rows_say l i (i + length ks) a o} =
  nums_def l i ks; length_def ks; length_up ks; looks_def records n ks; row_values_def (looks records n ks); rows_say_def l i (i + length ks) a o;
  match ks with
  | [] -> is_tail_def a o []
  | k :: r ->
    length_up r; record_is l n records i; let v = record l i in let c = look records n k in is_look_def v n c;
    let more = row_values (looks records n r) in one_told a o c.state_ (values c.cells more); values_are v 0Z n c.cells more a (o + 1Z); rows_are l n records (i + 1Z) r a (o + 1Z + 2Z * n)

let (coverage_told @ total) (there : bool) (part : t) (whole : {w : t | 0Z <= w}) (a : t list) (o : t) (rest : {rest : t list | is_tail a o (put (coverage there part whole) rest)}) :
    {u : unit | is_quotient a o (if not there then 1Z else if whole = 0Z then 5Z else 0Z) (1_000_000Z * part) whole && is_tail a (o + 2Z) rest} =
  let f = coverage there part whole in coverage_def there part whole; missing_def 1Z; missing_def 5Z; known_def (nearest (1_000_000Z * part) whole);
  quotient_told a o f rest (if not there then 1Z else if whole = 0Z then 5Z else 0Z) (1_000_000Z * part) whole
let (matching_told @ total) (l : word list) (n : {n : t | n = number_at l 1Z}) (records : {x : layer | records_at l n x}) (ks : {ks : t list | nums l 7Z ks && number_at l 6Z = length ks})
    (a : t list) (o : {o : t | o = 1Z && is_tail a o (matching records (looks records n ks))}) : {u : unit | matching_says l a} =
  let x = looks records n ks in let e = second l in let there = number_at l e <> 0Z in
  records_at_def l n records; layer_stands_def l e (-1Z) records; lines_in_def records; line_count_def l e; how_many_def []; in_no_row_def l (e + 2Z) 0Z;
  matching_def records x; matching_says_def l a; length_up ks; counts_are l n records 7Z ks; villages_are l n records 7Z ks false; villages_are l n records 7Z ks true;
  let last = (match records with Absent -> 0Z | Lines r -> unused x r) in
  let after = last :: row_values x in let all = villages false x in let some = villages true x in let mid = all :: some :: put (coverage there some all) after in
  one_told a 1Z (rows x) (unnumbered x :: matched x :: put (coverage there (matched x) (rows x)) mid); one_told a 2Z (unnumbered x) (matched x :: put (coverage there (matched x) (rows x)) mid); one_told a 3Z (matched x) (put (coverage there (matched x) (rows x)) mid);
  coverage_told there (matched x) (rows x) a 4Z mid; one_told a 6Z all (some :: put (coverage there some all) after); one_told a 7Z some (put (coverage there some all) after); coverage_told there some all a 8Z after; one_told a 10Z last (row_values x);
  (match records with Absent -> () | Lines r -> unused_is l n records ks (e + 2Z) r);
  rows_are l n records 7Z ks a 11Z
