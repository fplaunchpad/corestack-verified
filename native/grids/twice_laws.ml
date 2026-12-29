(* Section 4, the refusals: the second statement refuses what the definition refuses. The definition ways_counts the lines of the answer without making them. *)
open Bigint
open Basic_spec
open Join_spec
open Plain
open Plain_laws
open Plain_join
open Join_laws

(* {1 Tables one by one} *)

let (long_is @ total) (x : table) : {u : unit | is_long x === table_long x} = is_long_def x; table_long_def x; amount_is x.columns; amount_is x.lines
let rec (apart_is @ total) (l : letters list) : {u : unit | name_twice l === not (all_apart l)} = name_twice_def l; all_apart_def l; match l with [] -> () | n :: rest -> apart_is rest; among_is n rest
let rec (filled_is @ total) (n : t) (l : table_line list) : {u : unit | one_unfilled n l === not (lines_filled n l)} = one_unfilled_def n l; lines_filled_def n l; match l with [] -> () | x :: rest -> filled_is n rest; amount_is x.values
let rec (tables_are @ total) (l : table option list) : {u : unit | one_long l === tables_long l && one_name_twice l === not (tables_apart l) && one_has_unfilled l === not (tables_filled l)} =
  one_long_def l; tables_long_def l; one_name_twice_def l; tables_apart_def l; one_has_unfilled_def l; tables_filled_def l;
  match l with [] -> () | None :: rest -> tables_are rest | Some x :: rest -> tables_are rest; long_is x; apart_is x.columns; filled_is (amount x.columns) x.lines; amount_is x.columns

(* {1 A key on two lines} *)

let (key_swap @ total) (a : letters option) (b : letters option) : {u : unit | same_key a b === same_key b a} = same_key_def a b; same_key_def b a; match a, b with Some a, Some b -> alike_swap a b | _ -> ()
(* No line of [l] has the key: then [x] in front of all lines changes nothing for them. *)
let rec (not_met @ total) (x : table_line) (all : table_line list) (l : {l : table_line list | with_key x.key l === []}) : {u : unit | one_repeated (x :: all) l === one_repeated all l} =
  with_key_def x.key l; one_repeated_def (x :: all) l; one_repeated_def all l;
  match l with [] -> () | y :: rest -> not_met x all rest; lines_are y.key (x :: all); lines_are y.key all; with_key_def y.key (x :: all); key_swap x.key y.key
let (same_keys @ total) (a : letters option) (b : {b : letters option | same_key a b}) : {u : unit | a === b} = same_key_def a b; match a, b with Some a, Some b -> same_text_is a b | _ -> ()
let rec (one_met @ total) (x : table_line) (all : table_line list) (l : {l : table_line list | not (with_key x.key l === []) && 1Z <= amount (lines_with x.key all)}) : {u : unit | one_repeated (x :: all) l} =
  with_key_def x.key l; one_repeated_def (x :: all) l;
  match l with [] -> () | y :: rest ->
    if same_key x.key y.key then begin lines_are y.key (x :: all); lines_are x.key all; with_key_def y.key (x :: all); key_swap x.key y.key; same_keys x.key y.key; amount_def (with_key y.key (x :: all)) end
    else one_met x all rest
let rec (no_key @ total) (l : table_line list) : {u : unit | with_key None l === []} = with_key_def None l; match l with [] -> () | x :: rest -> no_key rest; same_key_def None x.key
let rec (repeated_is @ total) (l : table_line list) : {u : unit | one_repeated l l === key_twice l} =
  key_twice_def l; one_repeated_def l l;
  match l with [] -> () | x :: rest ->
    repeated_is rest; lines_are x.key l; lines_are x.key rest; with_key_def x.key l; amount_def (with_key x.key l); amount_def (with_key x.key rest); same_key_def x.key x.key; (match x.key with None -> no_key rest | Some n -> same_text_is n n);
    match with_key x.key rest with [] -> not_met x rest rest | _ :: more -> amount_is more; one_met x rest rest
let rec (place_is @ total) (i : t) (l : table option list) : {u : unit | let k = place_repeated l in 0Z <= k && first_twice i l = (if k = 0Z then 0Z else k + i - 1Z)} =
  place_repeated_def l; first_twice_def i l; match l with [] -> () | None :: rest -> place_is (i + 1Z) rest | Some x :: rest -> place_is (i + 1Z) rest; repeated_is x.lines

(* {1 How many lines there are} *)

let[@def] rec tables_and (a : table option list) (b : table option list) : table option list = match a with [] -> b | x :: rest -> x :: tables_and rest b
let rec (tables_step @ total) (a : table option list) (x : table option) (b : table option list) : {u : unit | tables_and (tables_and a [ x ]) b === tables_and a (x :: b)} =
  tables_and_def a [ x ]; tables_and_def a (x :: b); tables_and_def (tables_and a [ x ]) b; tables_and_def [] b; match a with [] -> () | _ :: rest -> tables_step rest x b
let rec (first_with @ total) (a : table option list) (x : table option) (b : table option list) :
    {u : unit | let k = amount a + 1Z in first_ones k (tables_and a (x :: b)) === tables_and a [ x ] && is_there k (tables_and a (x :: b)) === (match x with None -> false | Some _ -> true) && amount (tables_and a [ x ]) = k} =
  let k = amount a + 1Z in amount_def a; amount_is a; let all = tables_and a (x :: b) in tables_and_def a (x :: b); tables_and_def a [ x ]; first_ones_def k all; is_there_def k all; first_ones_def 0Z b; amount_def [ x ]; amount_def ([] : table option list); amount_def (tables_and a [ x ]);
  match a with [] -> () | _ :: rest -> amount_is rest; first_with rest x b
(* The ways of a line through one table more. *)
let rec (long_before @ total) (g : gift) (w : gift list list) (more : gift list list) : {u : unit | long_ (one_before g w more) = long_ w + long_ more} =
  one_before_def g w more; long__def w; long__def (one_before g w more); match w with [] -> () | _ :: rest -> long_before g rest more
let rec (long_each @ total) (names : letters list) (l : table_line list) (w : gift list list) : {u : unit | long_ (each_before names l w) = long_ l * long_ w} =
  each_before_def names l w; long__def l; long__def ([] : gift list list); match l with [] -> () | x :: rest -> long_each names rest w; long_before { names; given = x.values } w (each_before names rest w)
let (three @ total) (a : t) (b : t) (c : t) : {u : unit | a * (b * c) = (a * b) * c} = ()
let rec (one_more @ total) (stays : bool) (key : letters option) (a : table option list) (x : table option) :
    {u : unit | long_ (ways stays key (tables_and a [ x ])) = long_ (ways stays key a) * (match x with None -> 1Z | Some x -> times_met stays key x.lines)} =
  tables_and_def a [ x ]; ways_def stays key a; ways_def stays key (tables_and a [ x ]); ways_def stays key []; long__def ([ [] ] : gift list list); long__def ([] : gift list list);
  match a with
  | [] ->
    (match x with None -> () | Some x ->
      let l = with_key key x.lines in times_met_def stays key x.lines; long__def l; amount_is l; long_each x.columns l (ways stays key []); (match l with [] -> () | _ :: more -> amount_is more))
  | None :: rest -> one_more stays key rest x
  | Some y :: rest ->
    one_more stays key rest x;
    (match with_key key y.lines with
     | [] -> ()
     | v :: more ->
       let l = v :: more in long_each y.columns l (ways stays key rest); long_each y.columns l (ways stays key (tables_and rest [ x ]));
       three (long_ l) (long_ (ways stays key rest)) (match x with None -> 1Z | Some x -> times_met stays key x.lines))
let[@def] rec ways_counts (stays : bool) (first : table_line list) (a : table option list) : grown list = match first with [] -> [] | x :: rest -> { from_key = x.key; so_far = long_ (ways stays x.key a) } :: ways_counts stays rest a
let rec (counts_grow @ total) (stays : bool) (first : table_line list) (a : table option list) (x : table option) :
    {u : unit | ways_counts stays first (tables_and a [ x ]) === (match x with None -> ways_counts stays first a | Some x -> grow stays x.lines (ways_counts stays first a))} =
  ways_counts_def stays first a; ways_counts_def stays first (tables_and a [ x ]); (match x with None -> () | Some x -> grow_def stays x.lines (ways_counts stays first a)); match first with [] -> () | y :: rest -> counts_grow stays rest a x; one_more stays y.key a x
let rec (counts_begin @ total) (stays : bool) (first : table_line list) : {u : unit | ways_counts stays first [] === beginnings first} =
  ways_counts_def stays first []; beginnings_def first; match first with [] -> () | x :: rest -> counts_begin stays rest; ways_def stays x.key []; long__def ([ [] ] : gift list list); long__def ([] : gift list list)
let rec (long_rows @ total) (key : letters option) (g : gift) (w : gift list list) (more : row list) : {u : unit | long_ (rows_with key g w more) = long_ w + long_ more} =
  rows_with_def key g w more; long__def w; long__def (rows_with key g w more); match w with [] -> () | _ :: rest -> long_rows key g rest more
let rec (counted_rows @ total) (stays : bool) (columns : letters list) (first : table_line list) (a : table option list) : {u : unit | grown_sum (ways_counts stays first a) = long_ (all_rows stays columns first a)} =
  ways_counts_def stays first a; all_rows_def stays columns first a; grown_sum_def (ways_counts stays first a); long__def ([] : row list);
  match first with [] -> () | x :: rest -> counted_rows stays columns rest a; long_rows x.key { names = columns; given = x.values } (ways stays x.key a) (all_rows stays columns rest a)
let rec (tables_nothing @ total) (a : table option list) : {u : unit | tables_and a [] === a} = tables_and_def a []; match a with [] -> () | _ :: rest -> tables_nothing rest
let rec (large_is @ total) (stays : bool) (first : table) (a : table option list) (b : table option list) :
    {u : unit | let all = tables_and a b in one_large stays first all (amount all) === (one_large stays first all (amount a) || too_many stays (ways_counts stays first.lines a) b)} =
  let all = tables_and a b in let s = ways_counts stays first.lines a in too_many_def stays s b; tables_nothing a; amount_def b;
  match b with [] -> () | x :: rest ->
    let c = tables_and a [ x ] in let k = amount c in amount_is rest; tables_step a x rest; first_with a x rest; large_is stays first c rest; one_large_def stays first all k; amount_is a; counts_grow stays first.lines a x;
    let rows = lines_after stays first c in after_told stays first c; amount_is rows; counted_rows stays first.columns first.lines c
[@@decreases amount b]
let (joining_refused @ total) (j : Question_spec.joining) : {u : unit | first_reason (join_reasons j.outer j.refuse j.first_table j.others) === Question_spec.tables_refusal j} =
  let first = j.first_table in let tables = j.others in let stays = j.outer in let place = place_repeated tables in
  join_reasons_def stays j.refuse first tables; Question_spec.tables_refusal_def j; reasons_end ();
  let r5 = { given_out = [ 44Z ]; holds_ = one_large stays first tables (amount tables) } in let r4 = { given_out = [ 43Z; place ]; holds_ = j.refuse && place <> 0Z } in
  let r3 = { given_out = [ 42Z ]; holds_ = one_unfilled (amount first.columns) first.lines || one_has_unfilled tables } in let r2 = { given_out = [ 41Z ]; holds_ = name_twice first.columns || one_name_twice tables } in
  first_reason_def [ r5 ]; first_reason_def [ r4; r5 ]; first_reason_def [ r3; r4; r5 ]; first_reason_def [ r2; r3; r4; r5 ]; first_reason_def (join_reasons stays j.refuse first tables);
  amount_is tables; long_is first; tables_are tables; apart_is first.columns; filled_is (amount first.columns) first.lines; amount_is first.columns; place_is 1Z tables;
  tables_and_def [] tables; counts_begin stays first.lines; large_is stays first [] tables; amount_def ([] : table option list); one_large_def stays first tables 0Z
