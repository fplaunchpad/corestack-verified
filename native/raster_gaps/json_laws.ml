(* The members of a question are read from its tokens exactly when these are the tokens that are written for them. *)
open Bigint
open Word_spec
open Token_spec
open Json_spec

(* {1 Rows} *)

let[@def] has_cells (w : t option list) : bool = match w with [] -> false | _ :: _ -> true
let[@def] rec all_alike (b : bool) (rows : t option list list) : bool = match rows with [] -> true | w :: r -> (if has_cells w then b else not b) && all_alike b r
(* No row has a cell, or each has one. *)
let[@def] is_tidy (rows : t option list list) : bool = match rows with [] -> true | w :: _ -> all_alike (has_cells w) rows

(* What follows a row: the other rows, or the end. *)
let[@def] put_others (rows : t option list list) (l : token list) : token list = match rows with [] -> Bracket_end :: l | _ :: _ -> Comma :: put_rows rows l
let (rows_put @ total) (w : t option list) (r : t option list list) (l : token list) : {u : unit | put_rows (w :: r) l === Bracket :: put_row w (put_others r l)} = put_rows_def (w :: r) l; put_others_def r l
let (value_back @ total) (v : t option) : {u : unit | value_in (value_token v) === Some v} = value_token_def v; value_in_def (value_token v)
let rec (row_back @ total) (row : t option list) (front : t option list list) (w : {w : t option list | has_cells w}) (r : t option list list) (l : token list) :
    {u : unit | full_rows row front (put_row w (put_others r l)) === (match r with [] -> Some { rows = onto (onto row w :: front) []; after = l } | x :: r -> full_rows [] (onto row w :: front) (put_row x (put_others r l)))} =
  let k = put_others r l in put_row_def w k; full_rows_def row front (put_row w k); has_cells_def w; put_others_def r l;
  match w with
  | [] -> ()
  | v :: more ->
    value_back v; onto_def row w; onto_def (v :: row) more;
    (match more with
      | [] -> onto_def (onto row w :: front) []; onto_def row [ v ]; onto_def (v :: row) []; onto_def front [ onto row w ]; (match r with [] -> () | x :: r -> rows_put x r l)
      | _ :: _ -> has_cells_def more; row_back (v :: row) front more r l)
let rec (full_back @ total) (front : t option list list) (w : {w : t option list | has_cells w}) (r : {r : t option list list | all_alike true r}) (l : token list) :
    {u : unit | full_rows [] front (put_row w (put_others r l)) === Some { rows = onto front (w :: r); after = l }} =
  row_back [] front w r l; onto_def [] w; onto_def (w :: front) r; all_alike_def true r; onto_def (w :: front) []; match r with [] -> onto_def front (w :: r) | x :: s -> full_back (w :: front) x s l
let rec (empty_back @ total) (front : t option list list) (r : {r : t option list list | all_alike false r}) (l : token list) : {u : unit | empty_rows front (put_rows ([] :: r) l) === Some { rows = onto front ([] :: r); after = l }} =
  let k = put_rows ([] :: r) l in rows_put [] r l; put_row_def [] (put_others r l); put_others_def r l; empty_rows_def front k; all_alike_def false r; onto_def (([] : t option list) :: front) r;
  match r with [] -> () | w :: s -> has_cells_def w; (match w with [] -> empty_back ([] :: front) s l | _ :: _ -> ())
let (rows_back @ total) (rows : {r : t option list list | is_tidy r}) (l : token list) : {u : unit | rows_in (Bracket :: put_rows rows l) === Some { rows; after = l }} =
  is_tidy_def rows; let k = put_rows rows l in rows_in_def (Bracket :: k); put_rows_def rows l;
  match rows with
  | [] -> ()
  | w :: r ->
    all_alike_def (has_cells w) rows; has_cells_def w; rows_put w r l; put_row_def w (put_others r l); onto_def [] rows; put_others_def r l;
    (match w with [] -> empty_back [] r l | v :: _ -> value_token_def v; full_back [] w r l)

(* What was read was written like this. The rows that are found are given back as a witness. *)
type found = { row_ : t option list; others : t option list list }
let rec (full_was @ total) (row : t option list) (front : t option list list) (l : {l : token list | match full_rows row front l with Some _ -> true | None -> false}) :
    {f : found | match full_rows row front l with None -> false | Some g -> has_cells f.row_ && all_alike true f.others && g.rows === onto front (onto row f.row_ :: f.others) && l === put_row f.row_ (put_others f.others g.after)} =
  full_rows_def row front l; let none = { row_ = []; others = [] } in all_alike_def true [];
  match l with
  | k :: s :: r ->
    (match k with
      | Null | Number _ ->
        value_in_def k; let v = (match k with Number v -> Some v | _ -> None) in value_token_def v; onto_def row [ v ];
        (match s with
          | Comma -> let f = full_was (v :: row) front r in let w = v :: f.row_ in has_cells_def w; onto_def (v :: row) f.row_; has_cells_def f.row_; (match full_rows row front l with Some g -> put_row_def w (put_others f.others g.after) | None -> ()); { row_ = w; others = f.others }
          | Bracket_end ->
            has_cells_def [ v ]; let w = onto row [ v ] in
            (match r with
              | Bracket_end :: after -> put_others_def [] after; put_row_def [ v ] (put_others [] after); { row_ = [ v ]; others = [] }
              | Comma :: Bracket :: r ->
                let f = full_was [] (w :: front) r in let o = f.row_ :: f.others in onto_def [] f.row_; onto_def (w :: front) o; all_alike_def true o;
                (match full_rows row front l with Some g -> put_others_def o g.after; rows_put f.row_ f.others g.after; put_row_def [ v ] (put_others o g.after) | None -> ()); { row_ = [ v ]; others = o }
              | _ -> none)
          | _ -> none)
      | _ -> value_in_def k; none)
  | _ -> none
let rec (empty_was @ total) (front : t option list list) (l : {l : token list | match empty_rows front l with Some _ -> true | None -> false}) :
    {r : t option list list | match empty_rows front l with None -> false | Some g -> all_alike false r && g.rows === onto front ([] :: r) && l === put_rows ([] :: r) g.after} =
  empty_rows_def front l; all_alike_def false []; has_cells_def [];
  match l with
  | Bracket :: Bracket_end :: s :: r ->
    (match s with
      | Comma -> let o = empty_was ([] :: front) r in let q = [] :: o in all_alike_def false q; onto_def (([] : t option list) :: front) q; (match empty_rows front l with Some g -> rows_put [] q g.after; put_row_def [] (put_others q g.after); put_others_def q g.after | None -> ()); q
      | Bracket_end -> rows_put [] [] r; put_row_def [] (put_others [] r); put_others_def [] r; []
      | _ -> [])
  | _ -> []
let (rows_was @ total) (l : {l : token list | match rows_in l with Some _ -> true | None -> false}) : {u : unit | match rows_in l with None -> false | Some g -> is_tidy g.rows && l === Bracket :: put_rows g.rows g.after} =
  rows_in_def l; match rows_in l with
  | None -> ()
  | Some g ->
    is_tidy_def g.rows; has_cells_def [];
    (match l with
      | Bracket :: r ->
        (match r with
          | Bracket_end :: after -> put_rows_def [] after
          | Bracket :: Bracket_end :: _ -> let o = empty_was [] r in onto_def [] (([] : t option list) :: o); all_alike_def false ([] :: o)
          | Bracket :: r -> let f = full_was [] [] r in onto_def [] f.row_; onto_def [] (f.row_ :: f.others); all_alike_def true (f.row_ :: f.others); rows_put f.row_ f.others g.after
          | _ -> ())
      | _ -> ())

(* {1 Members} *)

let[@def] is_member (m : member) : bool = match m with Raster rows -> is_tidy rows | Ties v -> 0Z <= v && v <= 2Z | _ -> true
let[@def] rec are_members (l : member list) : bool = match l with [] -> true | m :: r -> is_member m && are_members r
let (member_back @ total) (m : {m : member | is_member m}) (l : token list) : {u : unit | member_in (put_member m l) === Some { member = m; behind = l }} =
  is_member_def m; put_member_def m l; member_in_def (put_member m l); match m with Raster rows -> rows_back rows l | _ -> ()
let (member_was @ total) (l : {l : token list | match member_in l with Some _ -> true | None -> false}) : {u : unit | match member_in l with None -> false | Some g -> is_member g.member && l === put_member g.member g.behind} =
  member_in_def l; match member_in l with None -> () | Some g -> is_member_def g.member; put_member_def g.member g.behind; (match l with Name Cells :: Colon :: r -> (match rows_in r with Some _ -> rows_was r | None -> ()) | _ -> ())
let[@def] rec size_of (l : member list) : t = match l with [] -> 0Z | _ :: r -> size_of r + 1Z
let rec (size_up @ total) (l : member list) : {u : unit | 0Z <= size_of l} = size_of_def l; match l with [] -> () | _ :: r -> size_up r
let rec (members_back @ total) (n : t) (l : {l : member list | are_members l && 1Z <= size_of l && size_of l <= n}) : {u : unit | members_from n (put_members l) === Some l} =
  are_members_def l; size_of_def l; put_members_def l; members_from_def n (put_members l);
  match l with [] -> () | m :: r -> size_up r; size_of_def r; (match r with [] -> member_back m [ Brace_end ] | _ :: _ -> member_back m (Comma :: put_members r); size_of_def r; (match r with _ :: s -> size_up s | [] -> ()); members_back (n - 1Z) r)
let rec (members_was @ total) (n : t) (l : {l : token list | match members_from n l with Some _ -> true | None -> false}) : {u : unit | match members_from n l with None -> false | Some m -> are_members m && 1Z <= size_of m && size_of m <= n && l === put_members m} =
  members_from_def n l; if n <= 0Z then () else match member_in l with
  | None -> ()
  | Some g ->
    member_was l; are_members_def []; size_of_def [];
    (match g.behind with
      | [ Brace_end ] -> let m = [ g.member ] in are_members_def m; size_of_def m; put_members_def m
      | Comma :: r -> (match members_from (n - 1Z) r with Some s -> members_was (n - 1Z) r; let m = g.member :: s in are_members_def m; size_of_def m; put_members_def m; size_of_def s | None -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
(* The question of some tokens: both ways. *)
let (written_is_read @ total) (l : {l : member list | are_members l && 1Z <= size_of l && size_of l <= 7Z}) : {u : unit | members_in (Brace :: put_members l) === Some l} = members_in_def (Brace :: put_members l); members_back 7Z l
let (read_is_written @ total) (l : token list) : {u : unit | match members_in l with None -> true | Some m -> are_members m && 1Z <= size_of m && size_of m <= 7Z && l === Brace :: put_members m} =
  members_in_def l; match l with Brace :: r -> (match members_from 7Z r with Some _ -> members_was 7Z r | None -> ()) | _ -> ()
