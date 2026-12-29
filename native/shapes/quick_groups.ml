(* The groups of section 7 quickly: a body that is in the group of an earlier one is passed over, and its own group is not looked for. *)
open Bigint
open Meet_spec
open Group_laws

(* {1 Being tied goes both ways}  What is not tied to [i] is closed too, so it has all that is tied to one of its members. *)

(* The ends of the pairs that are not in [g]. *)
let[@def] rec ends_out (g : t list) (l : pair list) (more : t list) : t list =
  match l with [] -> more | p :: rest -> let later = ends_out g rest more in let k = if has g p.pond then later else p.pond :: later in if has g p.body then k else p.body :: k
let rec (none_in @ total) (g : t list) (l : pair list) (more : t list) (v : {v : t | has g v && not (has more v)}) : {u : unit | not (has (ends_out g l more) v)} =
  ends_out_def g l more; match l with [] -> () | p :: rest ->
    none_in g rest more v; let later = ends_out g rest more in let k = if has g p.pond then later else p.pond :: later in has_def (p.pond :: later) v; has_def (p.body :: k) v
let rec (kept_in @ total) (g : t list) (l : pair list) (more : t list) (v : {v : t | has more v}) : {u : unit | has (ends_out g l more) v} =
  ends_out_def g l more; match l with [] -> () | p :: rest ->
    kept_in g rest more v; let later = ends_out g rest more in let k = if has g p.pond then later else p.pond :: later in has_def (p.pond :: later) v; has_def (p.body :: k) v
let[@def] rec covers (g : t list) (h : t list) (l : pair list) : bool = match l with [] -> true | p :: rest -> (has g p.body || has h p.body) && (has g p.pond || has h p.pond) && covers g h rest
let rec (covers_more @ total) (g : t list) (h : t list) (v : t) (l : {l : pair list | covers g h l}) : {u : unit | covers g (v :: h) l} =
  covers_def g h l; covers_def g (v :: h) l; match l with [] -> () | p :: rest -> has_def (v :: h) p.body; has_def (v :: h) p.pond; covers_more g h v rest
let rec (all_covered @ total) (g : t list) (l : pair list) (more : t list) : {u : unit | covers g (ends_out g l more) l} =
  ends_out_def g l more; covers_def g (ends_out g l more) l;
  match l with [] -> () | p :: rest ->
    all_covered g rest more; let later = ends_out g rest more in let k = if has g p.pond then later else p.pond :: later in
    (if has g p.pond then () else covers_more g later p.pond rest); (if has g p.body then () else covers_more g k p.body rest);
    has_def (p.pond :: later) p.pond; has_def (p.body :: k) p.body; has_def (p.body :: k) p.pond
let rec (rest_closed @ total) (g : t list) (all : pair list) (j : {j : t | not (has g j)}) (l : {l : pair list | closed g l && covers g (ends_out g all [ j ]) l}) : {u : unit | closed (ends_out g all [ j ]) l} =
  let h = ends_out g all [ j ] in closed_def g l; closed_def h l; covers_def g h l;
  match l with [] -> () | p :: rest ->
    has_def [ j ] p.body; has_def [ j ] p.pond; has_def [] p.body; has_def [] p.pond;
    (if has g p.body then none_in g all [ j ] p.body else ()); (if has g p.pond then none_in g all [ j ] p.pond else ()); rest_closed g all j rest
let (both_ways @ total) (l : pair list) (j : t) (i : {i : t | has (tied [ j ] l) i}) : {u : unit | has (tied [ i ] l) j} =
  let g = tied [ i ] l in tied_told [ i ] l; all_in_def [ i ] g; all_in_def [] g;
  if has g j then () else begin
    let h = ends_out g l [ j ] in has_def [ j ] j; has_def [ j ] i; has_def [] i; kept_in g l [ j ] j; all_covered g l [ j ]; rest_closed g l j l;
    all_in_def [ j ] h; all_in_def [] h; tied_least [ j ] l h; in_more (tied [ j ] l) h i; none_in g l [ j ] i end

(* {1 The groups} *)

(* The lowest body of a group that has [j] is not after [j]. *)
let rec (starts_low @ total) (g : t list) (i : t) (n : t) (j : {j : t | i <= j && j <= n && has g j}) : {u : unit | match those_in g 1Z i n with [] -> false | first :: _ -> first <= j} =
  those_in_def g 1Z i n; if has g i then () else starts_low g (i + 1Z) n j
[@@decreases if n < i then 0Z else n - i + 1Z]
(* The groups that were found with more than one body, each with the body that it was looked for from. *)
type known_group = { start_ : t; members : t list }
let[@def] rec all_known (l : pair list) (i : t) (found : known_group list) : bool @ ghost = ghost_ (
  match found with [] -> true | k :: rest -> 1Z <= k.start_ && k.start_ < i && k.members === tied [ k.start_ ] l && all_known l i rest)
let rec (known_later @ total) (l : pair list) (i : t) (found : {f : known_group list | all_known l i f}) : {u : unit | all_known l (i + 1Z) found} =
  ghost_ (all_known_def l i found; all_known_def l (i + 1Z) found); match found with [] -> () | _ :: rest -> known_later l i rest
let[@def] rec in_known (found : known_group list) (i : t) : bool = match found with [] -> false | k :: rest -> has k.members i || in_known rest i
let rec (start_of @ total) (l : pair list) (i : t) (found : {f : known_group list | all_known l i f && in_known f i}) : {j : t | 1Z <= j && j < i && has (tied [ j ] l) i} =
  ghost_ (all_known_def l i found; in_known_def found i); match found with [] -> 1Z | k :: rest -> if has k.members i then k.start_ else start_of l i rest
let rec (quick_groups @ total) (l : pair list) (i : {i : t | 1Z <= i}) (nb : t) (np : t) (found : {f : known_group list | all_known l i f}) : {r : line list | r === groups l i nb np} =
  ghost_ (groups_def l i nb np);
  if nb < i then single_ponds l 1Z np
  else begin
    ghost_ (known_later l i found);
    if in_known found i then begin
      ghost_ (let j = start_of l i found in both_ways l j i; starts_low (tied [ i ] l) 1Z nb j);
      quick_groups l (i + 1Z) nb np found end
    else begin
      let g = tied [ i ] l in let bodies = those_in g 1Z 1Z nb in
      let more = (match bodies with _ :: _ :: _ -> { start_ = i; members = g } :: found | _ -> found) in
      ghost_ (all_known_def l (i + 1Z) ({ start_ = i; members = g } :: found));
      let later = quick_groups l (i + 1Z) nb np more in
      match bodies with [] -> later | first :: _ -> if first = i then { bodies; ponds = those_in g (-1Z) 1Z np } :: later else later end
  end
[@@decreases if nb < i then 0Z else nb - i + 1Z]
let (all_groups @ total) (l : pair list) (nb : t) (np : t) : {r : line list | r === groups l 1Z nb np} = ghost_ (all_known_def l 1Z []); quick_groups l 1Z nb np []
