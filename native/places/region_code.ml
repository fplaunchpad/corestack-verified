(* The code that joins the lines with one number: the lines are sorted by their number, and those that stand beside each other are joined. *)
open Form_spec
open Region_spec
open Region_laws

type tagged = { v : int; i : int; o : outline }
let[@def] rec tag (l : line list) (i : int) : tagged list =
  match l with [] -> [] | h :: later -> (match h.number with None -> tag later (i + 1) | Some v -> { v; i; o = shape_of h } :: tag later (i + 1))

(* What a list of these says of one number: the parts of all, and the place of the first. *)
let[@def] rec pool (v : int) (l : tagged list) : outline = match l with [] -> [] | h :: later -> if h.v = v then joined h.o (pool v later) else pool v later
let[@def] rec front (v : int) (l : tagged list) : int option = match l with [] -> None | h :: later -> if h.v = v then Some h.i else front v later
let[@def] rec has_place (v : int) (l : line list) (i : int) : int option = match l with [] -> None | h :: later -> if is_numbered v h then Some i else has_place v later (i + 1)
let rec (tag_told @ total) (v : int) (l : line list) (i : int) : {u : unit | pool v (tag l i) === all_parts v l && front v (tag l i) === has_place v l i} =
  tag_def l i; pool_def v (tag l i); front_def v (tag l i); all_parts_def v l; has_place_def v l i; match l with [] -> () | h :: later -> is_numbered_def v h; tag_told v later (i + 1)
let rec (place_told @ total) (v : int) (l : line list) (i : int) : {u : unit | match has_place v l i with None -> not (has_number v l) && place_of v l i = -1 | Some p -> has_number v l && place_of v l i = p} =
  has_place_def v l i; has_number_def v l; place_of_def v l i; match l with [] -> () | _ :: later -> place_told v later (i + 1)

(* {1 Sorting} *)

let[@def] rec from_on (low : int) (l : tagged list) : bool = match l with [] -> true | h :: later -> low <= h.v && from_on h.v later
let[@def] sorted (l : tagged list) : bool = match l with [] -> true | h :: later -> from_on h.v later
let[@def] either (a : int option) (b : int option) : int option = match a with None -> b | Some v -> Some v
let rec (none_below @ total) (low : int) (l : {l : tagged list | from_on low l}) (v : {v : int | v < low}) : {u : unit | pool v l === [] && front v l === None} =
  from_on_def low l; pool_def v l; front_def v l; match l with [] -> () | h :: later -> none_below h.v later v
(* Of two equal numbers the one from the first list comes first. *)
let[@def] rec merged (a : tagged list) (b : tagged list) : tagged list =
  match a with
  | [] -> b
  | g :: later ->
    (match b with
     | [] -> a
     | h :: rest -> ghost_ (long_def a; long_def b; long_told later; long_told rest); if g.v <= h.v then g :: merged later (h :: rest) else h :: merged (g :: later) rest)
[@@decreases Bigint.add (long a) (long b)]
let rec (merged_told @ total) (v : int) (low : int) (a : {l : tagged list | sorted l && from_on low l}) (b : {l : tagged list | sorted l && from_on low l}) :
    {u : unit | sorted (merged a b) && from_on low (merged a b) && pool v (merged a b) === joined (pool v a) (pool v b) && front v (merged a b) === either (front v a) (front v b)} =
  merged_def a b; sorted_def a; sorted_def b; sorted_def (merged a b); from_on_def low a; from_on_def low b; from_on_def low (merged a b);
  pool_def v a; pool_def v b; pool_def v (merged a b); front_def v a; front_def v b; front_def v (merged a b); joined_def [] (pool v b); either_def (front v a) (front v b); either_def (front v a) None; joined_none (pool v a);
  long_def a; long_def b;
  match a with
  | [] -> ()
  | g :: later ->
    (match b with
     | [] -> ()
     | h :: rest ->
       long_told later; long_told rest;
       if g.v <= h.v then begin
         from_on_def g.v later; from_on_def g.v b; (match later with [] -> sorted_def later | k :: more -> sorted_def later; from_on_def k.v more; from_on_def g.v later); merged_told v g.v later b;
         either_def (front v later) (front v b); joined_joined g.o (pool v later) (pool v b)
       end else begin
         from_on_def h.v a; from_on_def h.v rest; sorted_def rest; (match rest with [] -> () | k :: _ -> from_on_def k.v []); merged_told v h.v a rest; none_below g.v later h.v; from_on_def g.v later;
         either_def (front v a) (front v rest); joined_def [] (pool v rest); joined_def [] (pool v b); either_def None (front v b); either_def None (front v rest)
       end)
[@@decreases Bigint.add (long a) (long b)]
(* The first [n] of a list and the others: the first are sorted and [others] is left. *)
type halves = { first_ : tagged list; others : tagged list }
let[@def] rec dropped (n : int) (l : tagged list) : tagged list = if n <= 0 then l else match l with [] -> [] | _ :: later -> dropped (n - 1) later
let[@def] rec taken (n : int) (l : tagged list) : tagged list = if n <= 0 then [] else match l with [] -> [] | h :: later -> h :: taken (n - 1) later
let rec (cut_told @ total) (v : int) (n : {n : int | n <= 1_000_000_000_000}) (m : {m : int | 0 <= m && m <= 1_000_000_000_000}) (l : tagged list) :
    {u : unit | (n < 0 || (dropped m (dropped n l) === dropped (n + m) l && pool v (taken (n + m) l) === joined (pool v (taken n l)) (pool v (taken m (dropped n l)))
      && front v (taken (n + m) l) === either (front v (taken n l)) (front v (taken m (dropped n l)))))} =
  dropped_def n l; dropped_def (n + m) l; taken_def n l; taken_def (n + m) l; pool_def v []; front_def v []; joined_def [] (pool v (taken m l)); either_def None (front v (taken m l));
  if n <= 0 then ()
  else match l with
    | [] -> dropped_def m []; taken_def m []; joined_none []; either_def None None
    | h :: later ->
      cut_told v (n - 1) m later; pool_def v (taken n l); pool_def v (taken (n + m) l); front_def v (taken n l); front_def v (taken (n + m) l);
      joined_joined h.o (pool v (taken (n - 1) later)) (pool v (taken m (dropped (n - 1) later)));
      either_def (Some h.i) (front v (taken m (dropped n l)))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec sort (n : int) (l : tagged list) : halves =
  if n <= 0 then { first_ = []; others = l }
  else if n = 1 then (match l with [] -> { first_ = []; others = [] } | h :: later -> { first_ = [ h ]; others = later })
  else begin let m = Int.Refined.div n 2 in let a = sort m l in let b = sort (n - m) a.others in { first_ = merged a.first_ b.first_; others = b.others } end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (weaker @ total) (low : int) (high : {v : int | low <= v}) (l : {l : tagged list | from_on high l}) : {u : unit | from_on low l} =
  from_on_def low l; from_on_def high l; match l with [] -> () | h :: later -> ()
let[@def] head_of (l : tagged list) (v : int) : int = match l with [] -> v | h :: _ -> h.v
let (from_head @ total) (l : {l : tagged list | sorted l}) (low : {v : int | v <= head_of l v}) : {u : unit | from_on low l} =
  head_of_def l low; sorted_def l; from_on_def low l; match l with [] -> () | _ :: _ -> ()
let rec (sort_told @ total) (v : int) (n : {n : int | n <= 1_000_000_000_000}) (l : tagged list) :
    {u : unit | let h = sort n l in sorted h.first_ && h.others === dropped n l && pool v h.first_ === pool v (taken n l) && front v h.first_ === front v (taken n l)} =
  sort_def n l; dropped_def n l; taken_def n l; sorted_def [];
  if n <= 0 then ()
  else if n = 1 then (match l with [] -> () | h :: later -> dropped_def 0 later; taken_def 0 later; sorted_def [ h ]; from_on_def h.v [])
  else begin
    let m = Int.Refined.div n 2 in let a = sort m l in let b = sort (n - m) a.others in
    sort_told v m l; sort_told v (n - m) a.others; cut_told v m (n - m) l;
    let low = (let x = head_of a.first_ 0 in let y = head_of b.first_ 0 in if x < y then x else y) in
    head_of_def a.first_ 0; head_of_def b.first_ 0; head_of_def a.first_ low; head_of_def b.first_ low; from_head a.first_ low; from_head b.first_ low; merged_told v low a.first_ b.first_ end
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Joining those that stand beside each other} *)

(* The numbers from [l] on, where the region [v] with the parts [o] is open. The parts of a region that has many lines are joined from the last. *)
let[@def] rec same_front (v : int) (l : tagged list) : outline = match l with [] -> [] | h :: later -> if h.v = v then joined h.o (same_front v later) else []
let[@def] rec behind (v : int) (l : tagged list) : {r : tagged list | Bigint.( <= ) (long r) (long l)} =
  match l with [] -> [] | h :: later -> ghost_ (long_def l); if h.v = v then behind v later else l
let rec (behind_told @ total) (v : int) (l : {l : tagged list | sorted l && from_on v l}) (w : int) :
    {u : unit | let r = behind v l in sorted r && (match r with [] -> true | k :: _ -> v < k.v) && pool v l === same_front v l && (w <= v || (pool w r === pool w l && front w r === front w l))} =
  behind_def v l; from_on_def v l; sorted_def l; pool_def v l; same_front_def v l; pool_def w l; front_def w l;
  match l with [] -> () | h :: later ->
    if h.v = v then begin from_on_def h.v later; sorted_def later; (match later with [] -> () | k :: more -> from_on_def k.v more); behind_told v later w end
    else begin from_on_def h.v later; none_below h.v later v end
let[@def] rec grouped (l : tagged list) : region list =
  match l with [] -> []
  | h :: later -> let rest = behind h.v later in ghost_ (long_def l; long_told rest); { number = h.v; first = h.i; shape = joined h.o (same_front h.v later) } :: grouped rest
[@@decreases long l]
let[@def] rec all_numbers (l : tagged list) : int list = match l with [] -> [] | h :: later -> let rest = behind h.v later in ghost_ (long_def l; long_told rest); h.v :: all_numbers rest
[@@decreases long l]
let rec (tail_sorted @ total) (h : tagged) (later : {l : tagged list | sorted (h :: l)}) : {u : unit | sorted later && from_on h.v later} =
  sorted_def (h :: later); sorted_def later; match later with [] -> () | k :: more -> from_on_def h.v later
let rec (all_told @ total) (l : {l : tagged list | sorted l}) (w : int) : {u : unit | let n = all_numbers l in growing n && member w n = (match front w l with None -> false | Some _ -> true)
    && (match n with [] -> true | x :: _ -> (match l with [] -> false | h :: _ -> x = h.v))} =
  all_numbers_def l; growing_def (all_numbers l); member_def w (all_numbers l); front_def w l;
  match l with [] -> () | h :: later ->
    tail_sorted h later; behind_told h.v later w; let r = behind h.v later in long_def l; long_told r; all_told r w; let n = all_numbers r in growing_def n; grows_def h.v n;
    if w < h.v then begin none_below h.v later w; (if member w n then (match n with [] -> member_def w n | x :: more -> above (x - 0) more w; member_def w n) else ()) end
    else if w = h.v then (match n with [] -> member_def w n | x :: more -> member_def w n; above x more w) else ()
[@@decreases long l]
let rec (grouped_told @ total) (l : {l : tagged list | sorted l}) (lines : line list)
    (fact : ((v : {v : int | match l with [] -> false | h :: _ -> h.v <= v}) -> {u : unit | pool v l === all_parts v lines && front v l === has_place v lines 0})) : {u : unit | grouped l === regions_for (all_numbers l) lines} =
  grouped_def l; all_numbers_def l; regions_for_def (all_numbers l) lines;
  match l with [] -> () | h :: later ->
    tail_sorted h later; behind_told h.v later h.v; let r = behind h.v later in long_def l; long_told r; pool_def h.v l; front_def h.v l; fact h.v; place_told h.v lines 0;
    grouped_told r lines (fun v -> behind_told h.v later v; pool_def v l; front_def v l; fact v)
[@@decreases long l]
let rec (taken_all @ total) (n : int) (l : {l : tagged list | match dropped n l with [] -> true | _ -> false}) : {u : unit | taken n l === l} =
  dropped_def n l; taken_def n l; if n <= 0 then () else match l with [] -> () | _ :: later -> taken_all (n - 1) later
[@@decreases let n : int = n in if 0 < n then n else 0]

let (regions_of @ total) (l : line list) : {r : region list | r === regions l} =
  let t = tag l 0 in let n = (let n = size t in if n <= 1_000_000_000_000 then n else 0) in let h = sort n t in
  match h.others with
  | _ :: _ -> regions l
  | [] ->
    ghost_ (sort_told 0 n t; taken_all n t; regions_def l; let s = h.first_ in
      let fact = (fun (v : int) : {u : unit | pool v s === all_parts v l && front v s === has_place v l 0} -> sort_told v n t; tag_told v l 0) in
      grouped_told s l (fun v -> fact v);
      all_told s 0; numbers_told l 0;
      same_growing (all_numbers s) (numbers_of l) (fun v -> all_told s v; numbers_told l v; fact v; place_told v l 0));
    grouped h.first_
