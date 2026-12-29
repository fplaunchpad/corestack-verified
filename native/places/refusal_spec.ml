(* What is refused, section 10 of the rule. Definition. *)
open Form_spec
open Name_spec

let[@def] choice (v : int) : bool = v = 0 || v = 1
let[@def] rec no_blank (l : row list) : bool = match l with [] -> true | r :: later -> not (blank r) && no_blank later
let[@def] arguments_right (q : question) : bool =
  match q.section with
  | 3 -> choice q.a && 0 <= q.b && q.b <= 1_000_000 && no_blank q.asked
  | 4 -> choice q.a
  | 8 -> 1 <= q.a && q.a <= 1_000
  | 9 -> choice q.a && choice q.b && 1 <= q.c && q.c <= 1_000
  | _ -> true

(* {1 Sizes}  What is left of [n] when each thing takes 1, and -1 when it is not enough. *)

let[@def] less (n : int) : int = if n <= 0 then -1 else n - 1
let[@def] rec left : ('a : immutable_data). 'a list @ immutable total -> int -> int = fun l n -> match l with [] -> n | _ :: later -> if n <= 0 then -1 else left later (n - 1)
let[@def] rec left_rings (l : corner list list) (n : int) : int = match l with [] -> n | r :: later -> if n < 0 then -1 else left_rings later (left r (less n))
let[@def] rec left_parts (l : outline) (n : int) : int = match l with [] -> n | p :: later -> if n < 0 then -1 else left_parts later (left_rings p (less n))
let[@def] rec left_lines (l : line list) (n : int) : int =
  match l with [] -> n | h :: later -> if n < 0 then -1 else left_lines later (match h.place with Shape o -> left_parts o n | _ -> n)
let[@def] within : ('a : immutable_data). 'a list @ immutable total -> int -> bool = fun l n -> 0 <= left l n

let[@def] rec short_rows (l : row list) : bool = match l with [] -> true | r :: later -> (match r with None -> true | Some t -> within t 1_000) && short_rows later
let[@def] rec short_lines (l : line list) : bool = match l with [] -> true | h :: later -> short_rows h.rows && short_lines later
let[@def] rec member (v : int) (l : int list) : bool = match l with [] -> false | w :: later -> v = w || member v later
let[@def] rec distinct (l : int list) : bool = match l with [] -> true | v :: later -> not (member v later) && distinct later
let[@def] rec distinct_rows (l : row list) : bool = match l with [] -> true | r :: later -> (match r with None -> true | Some t -> distinct t) && distinct_rows later
let[@def] rec distinct_lines (l : line list) : bool = match l with [] -> true | h :: later -> distinct_rows h.rows && distinct_lines later
let[@def] sizes_right (q : question) : bool =
  within q.one 10_000_000 && within q.two 10_000_000 && 0 <= left_lines q.two (left_lines q.one 100_000_000)
  && (if q.section = 9 then within q.two 1_000 && has_size q.one q.c && distinct_lines q.two else short_rows q.asked && short_lines q.one && short_lines q.two)

(* {1 Ranges} *)

let[@def] corner_right (p : corner) : bool =
  -180_000_000_000_000_000 <= p.x && p.x <= 180_000_000_000_000_000 && -60_000_000_000_000_000 <= p.y && p.y <= 60_000_000_000_000_000
let[@def] rec corners_right (l : corner list) : bool = match l with [] -> true | p :: later -> corner_right p && corners_right later
let[@def] rec rings_right (l : corner list list) : bool = match l with [] -> true | r :: later -> corners_right r && rings_right later
let[@def] rec parts_right (l : outline) : bool = match l with [] -> true | p :: later -> rings_right p && parts_right later
let[@def] place_right (p : place) : bool = match p with Nowhere -> true | At c -> corner_right c | Shape o -> parts_right o
let[@def] rec all_between (low : int) (high : int) (l : int list) : bool = match l with [] -> true | v :: later -> low <= v && v <= high && all_between low high later
let[@def] rec rows_between (low : int) (high : int) (l : row list) : bool = match l with [] -> true | r :: later -> (match r with None -> true | Some t -> all_between low high t) && rows_between low high later

(* The smallest and the largest number that a line of each list can have. *)
type limits = { low : int; high : int }
let[@def] limits_of (q : question) (second : bool) : limits =
  match q.section with
  | 3 -> { low = 1; high = 1_000_000_000 }
  | 4 -> { low = 1; high = 1_000_000_000 }
  | 6 -> if second then { low = 1; high = 1_000_000_000_000 } else { low = -1_000_000_000; high = 1_000_000_000 }
  | 8 -> { low = 1; high = q.a }
  | _ -> { low = 0; high = 20_015_114 }
let[@def] line_right (q : question) (second : bool) (h : line) : bool =
  let m = limits_of q second in
  (match h.number with None -> true | Some v -> m.low <= v && v <= m.high) && place_right h.place && (q.section <> 9 || rows_between 1 q.c h.rows)
let[@def] rec lines_right (q : question) (second : bool) (l : line list) : bool = match l with [] -> true | h :: later -> line_right q second h && lines_right q second later
let[@def] ranges_right (q : question) : bool = lines_right q false q.one && lines_right q true q.two

(* 0 when nothing is refused. 10 Argument, 11 Size, 12 Range. *)
let[@def] reason (q : question) : int = if not (arguments_right q) then 10 else if not (sizes_right q) then 11 else if not (ranges_right q) then 12 else 0
