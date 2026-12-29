(* The second statement and the definition agree in sections 5 to 7. *)
open Bigint
open Shape_spec
open Text_order
open Meet_spec
open Census_spec
open Question_spec
open Plain
open Plain_laws
open Plain_maps
open Plain_lists
open Maps_laws

(* {1 Lists} *)

let rec (behind_twice @ total) (a : t list) (b : t list) (c : t list) : {u : unit | behind (behind a b) c === behind a (behind b c)} = behind_def a b; behind_def a (behind b c); behind_def (behind a b) c; match a with [] -> () | _ :: rest -> behind_twice rest b c
let rec (joined_told @ total) (a : t list) (b : t list) : {u : unit | join a b === behind a b} = join_def a b; behind_def a b; match a with [] -> () | _ :: rest -> joined_told rest b
let (text_agrees @ total) (n : t list) (more : t list) : {u : unit | text_written n more === behind (counted n) more} = text_written_def n more; counted_def n; behind_def (amount n :: n) more; letters_told n; joined_told n more
let (name_agrees @ total) (n : t list option) (more : t list) : {u : unit | name_written n more === behind (text_told n) more} =
  name_written_def n more; text_told_def n; match n with None -> behind_def [ -1Z ] more; behind_def [] more | Some n -> text_agrees n more

(* {1 Two outlines} *)

let rec (one_shared @ total) (e : edge) (l : edge list) : {u : unit | meets_one e l === shares_with e l} = meets_one_def e l; shares_with_def e l; match l with [] -> () | _ :: rest -> one_shared e rest
let rec (shared_agrees @ total) (k : edge list) (l : edge list) : {u : unit | edges_meet k l === some_shared k l} = edges_meet_def k l; some_shared_def k l; match k with [] -> () | e :: rest -> one_shared e l; shared_agrees rest l
let rec (on_agrees @ total) (l : edge list) (x : t) (y : t) : {u : unit | on_one l x y === on_some_edge l x y} = on_one_def l x y; on_some_edge_def l x y; match l with [] -> () | _ :: rest -> on_agrees rest x y
let (of_agrees @ total) (o : outline) (x : t) (y : t) : {u : unit | belongs o x y === is_of o x y} = belongs_def o x y; is_of_def o x y; odd_told o x y; on_agrees (all_edges o) x y
let rec (corner_agrees @ total) (l : edge list) (o : outline) : {u : unit | corner_in l o === some_corner_of l o} = corner_in_def l o; some_corner_of_def l o; match l with [] -> () | e :: rest -> of_agrees o e.a.x e.a.y; corner_agrees rest o
let (meet_agrees @ total) (how : meet) (o : outline) (p : outline) : {u : unit | meets how o p === do_meet how o p} =
  meets_def how o p; do_meet_def how o p; touches_def o p; shared_agrees (all_edges o) (all_edges p); corner_agrees (all_edges o) p; corner_agrees (all_edges p) o

(* {1 Section 5} *)

let rec (met_agrees @ total) (how : meet) (o : outline) (l : place list) : {u : unit | met how o l === names_met how o l} = met_def how o l; names_met_def how o l; match l with [] -> () | p :: rest -> meet_agrees how o p.land_; met_agrees how o rest
let rec (lines_agree @ total) (l : {l : t list option list | match l with [] -> false | _ -> true}) (i : t) : {u : unit | identifier l i === with_lines l (decimal i [])} =
  identifier_def l i; with_lines_def l (decimal i []);
  match l with [] -> () | n :: rest -> text_or_empty_def n; let a = text_or_empty n in (match rest with [] -> with_lines_def [] (decimal i []); joined_told a (95Z :: decimal i []) | _ -> lines_agree rest i; joined_told a (95Z :: identifier rest i))
let rec (amount_up @ total) (l : t list option list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: rest -> amount_up rest
let (identifier_agrees @ total) (l : t list option list) (i : t) : {u : unit | identifier l i === identified l i} = identified_def l i; identifier_def l i; amount_def l; match l with [] -> () | _ :: rest -> amount_up rest; lines_agree l i
let rec (nameless_told @ total) (l : t list option list) : {u : unit | nameless l = without_name_ l} = nameless_def l; without_name__def l; match l with [] -> () | _ :: rest -> nameless_told rest
let rec (commas_agree @ total) (n : t list) (rest : t list list) : {u : unit | with_commas (n :: rest) === behind n (after_first rest)} =
  with_commas_def (n :: rest); after_first_def rest;
  match rest with [] -> behind_nothing n | m :: later -> commas_agree m later; joined_told n (44Z :: 32Z :: with_commas rest)
let (one_quoted_told @ total) (c : t) (more : t list) : {u : unit | quoted_one c more === behind (one_quoted c) more} =
  quoted_one_def c more; one_quoted_def c; shorts_def ();
  letter_for_def (shorts ()) c; let l = [ { sign = 92Z; letter = 92Z }; { sign = 8Z; letter = 98Z }; { sign = 9Z; letter = 116Z }; { sign = 10Z; letter = 110Z }; { sign = 12Z; letter = 102Z }; { sign = 13Z; letter = 114Z } ] in
  let l2 = [ { sign = 8Z; letter = 98Z }; { sign = 9Z; letter = 116Z }; { sign = 10Z; letter = 110Z }; { sign = 12Z; letter = 102Z }; { sign = 13Z; letter = 114Z } ] in
  let l3 = [ { sign = 9Z; letter = 116Z }; { sign = 10Z; letter = 110Z }; { sign = 12Z; letter = 102Z }; { sign = 13Z; letter = 114Z } ] in
  let l4 = [ { sign = 10Z; letter = 110Z }; { sign = 12Z; letter = 102Z }; { sign = 13Z; letter = 114Z } ] in let l5 = [ { sign = 12Z; letter = 102Z }; { sign = 13Z; letter = 114Z } ] in let l6 = [ { sign = 13Z; letter = 114Z } ] in
  letter_for_def l c; letter_for_def l2 c; letter_for_def l3 c; letter_for_def l4 c; letter_for_def l5 c; letter_for_def l6 c; letter_for_def [] c;
  let k = one_quoted c in behind_def k more;
  match k with [] -> () | _ :: k -> behind_def k more; (match k with [] -> () | _ :: k -> behind_def k more; (match k with [] -> () | _ :: k -> behind_def k more; (match k with [] -> () | _ :: k -> behind_def k more; (match k with [] -> () | _ :: k -> behind_def k more; (match k with [] -> () | _ :: k -> behind_def k more)))))
let rec (chars_told @ total) (n : t list) (more : t list) : {u : unit | quoted_chars n (34Z :: more) === behind (chars_quoted n) more} =
  quoted_chars_def n (34Z :: more); chars_quoted_def n; match n with [] -> behind_def [ 34Z ] more; behind_def [] more | c :: rest -> chars_told rest more; one_quoted_told c (quoted_chars rest (34Z :: more)); behind_twice (one_quoted c) (chars_quoted rest) more
let rec (quoted_agree @ total) (n : t list) (rest : t list list) : {u : unit | quoted_all (n :: rest) === 34Z :: behind (chars_quoted n) (more_quoted rest)} =
  quoted_all_def (n :: rest); more_quoted_def rest; quoted_def n (match rest with [] -> [ 93Z ] | _ -> 44Z :: quoted_all rest); chars_told n (more_quoted rest); match rest with [] -> () | m :: later -> quoted_agree m later
let (names_agree @ total) (l : t list list) : {u : unit | as_list l === in_brackets l && (match l with [] -> true | _ -> with_commas l === in_a_row l)} =
  as_list_def l; in_brackets_def l; quoted_all_def l; in_a_row_def l; match l with [] -> () | n :: rest -> quoted_agree n rest; commas_agree n rest
let rec (many_told @ total) (l : t list list) : {u : unit | how_many l = amount l && 0Z <= amount l} = how_many_def l; amount_def l; match l with [] -> () | _ :: rest -> many_told rest
let (villages_agree @ total) (l : t list option list) (more : t list) : {u : unit | villages_written (Some (villages_of l)) more === behind (villages_told l) more} =
  let v = villages_of l in let names = in_order l in villages_of_def l; villages_told_def l; villages_written_def (Some v) more; length_told l; nameless_told l; many_told names; names_agree names; amount_def names;
  let first = if amount names = 0Z then [ -1Z ] else counted (in_a_row names) in let last = counted (in_brackets names) in
  let a = amount l in let b = without_name_ l in let c = amount names in let rest = behind first last in
  behind_twice [ 1Z; a; b; c ] rest more; behind_twice first last more; let k = behind rest more in behind_def [ 1Z; a; b; c ] k; behind_def [ a; b; c ] k; behind_def [ b; c ] k; behind_def [ c ] k; behind_def [] k;
  text_agrees v.list_ more; name_agrees v.text_ (text_written v.list_ more); text_told_def v.text_; match names with [] -> () | _ :: later -> many_told later
let rec (records_agree @ total) (how : meet) (w : place list) (v : place list option) (l : outline list) (i : t) : {u : unit | records_written (records how w v l i) === places_told how w v l i} =
  records_def how w v l i; places_told_def how w v l i; records_written_def (records how w v l i);
  match l with [] -> () | o :: rest ->
    records_agree how w v rest (i + 1Z); record_of_def how w v o i; body_told_def how w v o i; let r = record_of how w v o i in let more = places_told how w v rest (i + 1Z) in let l = names_met how o w in met_agrees how o w; length_told l; identifier_agrees l i;
    let tail = (match v with None -> [ 0Z ] | Some v -> villages_told (names_met how o v)) in
    (match v with None -> villages_written_def None more; behind_def [ 0Z ] more; behind_def [] more | Some v -> met_agrees how o v; villages_agree (names_met how o v) more);
    behind_twice (counted (identified l i)) (amount l :: tail) more; behind_def (amount l :: tail) more; text_agrees r.id (r.watersheds :: villages_written r.of_villages more)
