(* Two lists of edges with the same turns at the points off all edges, and with as many beginnings as ends at each corner, have the same edges leaving each corner in
   each direction. *)
open Bigint
open In_shapes
open Shape_spec
open Point_laws
open Near_laws

(* {1 Words}  Over all edges of a list. *)

let[@def] rec turns_of (l : edge list) (m : t) (x : t) (y : t) : t = match l with [] -> 0Z | e :: rest -> turn e m x y + turns_of rest m x y
let[@def] rec some_on (l : edge list) (m : t) (x : t) (y : t) : bool = match l with [] -> false | e :: rest -> on e m x y || some_on rest m x y
let[@def] rec leave (l : edge list) (p : corner) (d : corner) : t = match l with [] -> 0Z | e :: rest -> leaves e p d + leave rest p d
let[@def transparent] same_corner (c : corner) (d : corner) : bool = c.x = d.x && c.y = d.y
let[@def] rec starts (l : edge list) (c : corner) : t = match l with [] -> 0Z | e :: rest -> one_if (same_corner e.a c) + starts rest c
let[@def] rec stops (l : edge list) (c : corner) : t = match l with [] -> 0Z | e :: rest -> one_if (same_corner e.b c) + stops rest c

(* {1 As many here as there}  Two lists of corners with the same number of each corner have as many corners past a place. *)

let[@def] rec tally (l : corner list) (c : corner) : t = match l with [] -> 0Z | b :: rest -> one_if (same_corner b c) + tally rest c
let[@def] rec pasts (p : corner) (d : corner) (m : t) (l : corner list) : t = match l with [] -> 0Z | c :: rest -> one_if (past p d m c) + pasts p d m rest
let[@def] rec without (c : corner) (l : corner list) : corner list = match l with [] -> [] | b :: rest -> if same_corner b c then rest else b :: without c rest
let rec (tally_up @ total) (l : corner list) (c : corner) : {u : unit | 0Z <= tally l c} = tally_def l c; match l with [] -> () | _ :: rest -> tally_up rest c
let rec (one_out @ total) (l : corner list) (c : {c : corner | 1Z <= tally l c}) (b : corner) : {u : unit | tally (without c l) b = tally l b - one_if (same_corner c b)} =
  let k = without c l in without_def c l; tally_def l c; tally_def l b; tally_def k b; match l with [] -> () | a :: rest -> if same_corner a c then () else one_out rest c b
let rec (one_past_out @ total) (p : corner) (d : corner) (m : t) (l : corner list) (c : {c : corner | 1Z <= tally l c}) : {u : unit | pasts p d m (without c l) = pasts p d m l - one_if (past p d m c)} =
  let k = without c l in without_def c l; tally_def l c; pasts_def p d m l; pasts_def p d m k; past_def p d m c;
  match l with [] -> () | a :: rest -> past_def p d m a; if same_corner a c then () else one_past_out p d m rest c
let rec (as_many_past @ total) (p : corner) (d : corner) (m : t) (k : corner list) (l : corner list) (even : ((c : corner) -> {u : unit | tally k c = tally l c}) @ total) : {u : unit | pasts p d m k = pasts p d m l} =
  pasts_def p d m k; pasts_def p d m l;
  match k with
  | [] -> (match l with [] -> () | c :: rest -> even c; tally_def k c; tally_def l c; tally_up rest c)
  | c :: rest -> even c; tally_def k c; tally_up rest c; one_past_out p d m l c;
    let later = without c l in
    let less (b : corner) : {u : unit | tally rest b = tally later b} = even b; tally_def k b; one_out l c b in as_many_past p d m rest later less
let[@def] rec firsts (l : edge list) : corner list = match l with [] -> [] | e :: rest -> e.a :: firsts rest
let[@def] rec lasts (l : edge list) : corner list = match l with [] -> [] | e :: rest -> e.b :: lasts rest
let rec (ends_told @ total) (l : edge list) (c : corner) : {u : unit | starts l c = tally (firsts l) c && stops l c = tally (lasts l) c} =
  starts_def l c; stops_def l c; firsts_def l; lasts_def l; tally_def (firsts l) c; tally_def (lasts l) c; match l with [] -> () | _ :: rest -> ends_told rest c

(* {1 A number that is large enough for all edges} *)

let[@def transparent] size (v : t) : t = if v < 0Z then 0Z - v else v
let[@def] rec bulk (l : edge list) (d : corner) : t = match l with [] -> 0Z | e :: rest -> size (wide e) + size (high e) + size (bend e d) + size (high e * d.x) + bulk rest d
let rec (bulk_up @ total) (l : edge list) (d : corner) : {u : unit | 0Z <= bulk l d} = bulk_def l d; match l with [] -> () | _ :: rest -> bulk_up rest d
let[@def transparent] fits (l : edge list) (d : corner) (m : t) : bool = 1Z < m && short d.x m && short d.y m && bulk l d < m

(* {1 Over a list} *)

let rec (slanted_sum @ total) (l : edge list) (p : corner) (d : {d : corner | d.y <> 0Z}) (m : {m : t | fits l d m}) :
    {u : unit | let q = step m p d in let n = m * m in let y = m * q.y in
      turns_of l n (m * q.x - 1Z) y - turns_of l n (m * q.x + 1Z) y = sign d.y * leave l p d && not (some_on l n (m * q.x - 1Z) y) && not (some_on l n (m * q.x + 1Z) y)} =
  let q = step m p d in let n = m * m in let y = m * q.y in let w = m * q.x - 1Z in let e_ = m * q.x + 1Z in
  bulk_def l d; turns_of_def l n w y; turns_of_def l n e_ y; some_on_def l n w y; some_on_def l n e_ y; leave_def l p d;
  match l with [] -> () | e :: rest -> bulk_up rest d; enough_def e d m; west_and_east e p d m; slanted_sum rest p d m
let rec (level_sum @ total) (l : edge list) (p : corner) (d : {d : corner | d.y = 0Z && d.x <> 0Z}) (m : {m : t | fits l d m}) :
    {u : unit | let q = step m p d in let n = m * m in let x = m * q.x in
      turns_of l n x (m * q.y + 1Z) - turns_of l n x (m * q.y - 1Z) = sign d.x * leave l p d + pasts p d m (firsts l) - pasts p d m (lasts l)
      && not (some_on l n x (m * q.y + 1Z)) && not (some_on l n x (m * q.y - 1Z))} =
  let q = step m p d in let n = m * m in let x = m * q.x in let up = m * q.y + 1Z in let down = m * q.y - 1Z in firsts_def l; lasts_def l; pasts_def p d m (firsts l); pasts_def p d m (lasts l);
  bulk_def l d; turns_of_def l n x up; turns_of_def l n x down; some_on_def l n x up; some_on_def l n x down; leave_def l p d;
  match l with [] -> () | e :: rest -> bulk_up rest d; enough_def e d m; south_and_north e p d m; level_sum rest p d m

(* {1 The same edges leave} *)

let (alike @ total) (k : edge list) (l : edge list) (g : edge list)
    (turns : ((m : t) -> (x : t) -> (y : {y : t | 0Z < m && not (some_on g m x y) && not (some_on k m x y) && not (some_on l m x y)}) -> {u : unit | turns_of k m x y = turns_of l m x y}) @ total)
    (even_k : ((c : corner) -> {u : unit | starts k c = stops k c}) @ total) (even_l : ((c : corner) -> {u : unit | starts l c = stops l c}) @ total)
    (p : corner) (d : {d : corner | is_way d}) : {u : unit | leave k p d = leave l p d} =
  bulk_up k d; bulk_up l d; bulk_up g d; let m = 2Z + size d.x + size d.y + bulk k d + bulk l d + bulk g d in let n = m * m in product m m; let q = step m p d in
  if d.y = 0Z then begin
    level_sum k p d m; level_sum l p d m; level_sum g p d m; let x = m * q.x in let up = m * q.y + 1Z in let down = m * q.y - 1Z in turns n x up; turns n x down;
    let k_first = firsts k in let k_last = lasts k in let l_first = firsts l in let l_last = lasts l in
    let of_k (c : corner) : {u : unit | tally k_first c = tally k_last c} = ends_told k c; even_k c in let of_l (c : corner) : {u : unit | tally l_first c = tally l_last c} = ends_told l c; even_l c in
    as_many_past p d m k_first k_last of_k; as_many_past p d m l_first l_last of_l end
  else begin slanted_sum k p d m; slanted_sum l p d m; slanted_sum g p d m; let y = m * q.y in turns n (m * q.x - 1Z) y; turns n (m * q.x + 1Z) y end
