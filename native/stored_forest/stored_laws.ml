(* A stored text says a list of nodes exactly when it is the text of a drawing, and the list is then that of the drawing. *)
open Bigint
open Text_spec
open Asked_spec
open Stored_spec
open Plain_stored
open Word_laws

(* {1 A line} *)

let[@def] is_side (s : side) : bool = match s with Root image -> is_bracketed image | Upto a | Above a -> is_asked a
(* The parts that a line can have. *)
let[@def] is_row (r : row) : bool = 0Z <= r.gap && 1Z <= r.number && is_side r.side && is_value r.star r.value && is_loose r.count && is_loose r.spread
let[@def] row_words (r : row) : signs list = gaps r.gap (digits r.number [ 41 ] :: words_from r.side { size = r.count; error = r.spread } r.value r.star)

(* A value is no star, and has no bracket in front. *)
let (value_told @ total) (star : bool) (w : {w : signs | is_value star w}) : {u : unit | not (is_bracketed w) && is_word w && not (w === [ 42 ])} =
  is_value_def star w; is_bracketed_def w; is_loose_signed_def w; is_loose_def w; loose_from_def false false w; decimal_def 6Z w; unsigned_def 6Z w; starts_with_digit_def w;
  (if star then decimal_is_word 6Z w else signed_is_word w);
  match w with [] -> () | c :: _ -> is_def c 40; is_def c 45; is_def c 46; is_numeral_def c
let (bracket_told @ total) (w : {w : signs | is_bracketed w}) : {u : unit | is_word w && not (w === [ 42 ])} = bracketed_is_word w; is_bracketed_def w; match w with [] -> () | c :: _ -> is_def c 40
let (asked_told @ total) (a : {a : asked | is_asked a}) : {u : unit | is_word a.name && is_word a.bound} = is_asked_def a; feature_of_def a.name; decimal_is_word 9Z a.bound

(* The words of a line from the last to the first. *)
let[@def] words_turned (r : row) : signs list =
  let l = digits r.number [ 41 ] :: gaps r.gap [] in
  let l = match r.side with Root _ -> [ 114; 111; 111; 116 ] :: l | Upto a -> a.bound :: [ 60; 61 ] :: a.name :: l | Above a -> a.bound :: [ 62 ] :: a.name :: l in
  let l = r.value :: r.spread :: r.count :: l in
  let l = match r.side with Root image -> image :: l | Upto _ | Above _ -> l in
  if r.star then [ 42 ] :: l else l
let (words_are_turned @ total) (r : row) : {u : unit | onto (row_words r) [] === words_turned r} =
  let u = { size = r.count; error = r.spread } in let k = digits r.number [ 41 ] in let l = words_from r.side u r.value r.star in
  row_words_def r; words_turned_def r; words_from_def r.side u r.value r.star; star_word_def r.star; gaps_turned r.gap (k :: l) []; let g = gaps r.gap [] in
  onto_def (k :: l) g;
  let turn (c : signs) (r : signs list) (a : signs list) : {u : unit | onto (c :: r) a === onto r (c :: a)} = onto_def (c :: r) a in
  onto_def ([] : signs list) (words_turned r);
  let g = k :: g in let v = r.value in let e = r.spread in let n = r.count in
  (if r.star then onto_def ([] : signs list) (words_turned r) else ());
  let s = star_word r.star in
  match r.side with
  | Root i ->
    let w = [ 114; 111; 111; 116 ] in
    turn w (n :: e :: v :: i :: s) g; turn n (e :: v :: i :: s) (w :: g); turn e (v :: i :: s) (n :: w :: g); turn v (i :: s) (e :: n :: w :: g); turn i s (v :: e :: n :: w :: g);
    if r.star then turn [ 42 ] [] (i :: v :: e :: n :: w :: g) else ()
  | Upto a ->
    let w = [ 60; 61 ] in let o = a.name in let b = a.bound in
    turn o (w :: b :: n :: e :: v :: s) g; turn w (b :: n :: e :: v :: s) (o :: g); turn b (n :: e :: v :: s) (w :: o :: g); turn n (e :: v :: s) (b :: w :: o :: g); turn e (v :: s) (n :: b :: w :: o :: g);
    turn v s (e :: n :: b :: w :: o :: g); if r.star then turn [ 42 ] [] (v :: e :: n :: b :: w :: o :: g) else ()
  | Above a ->
    let w = [ 62 ] in let o = a.name in let b = a.bound in
    turn o (w :: b :: n :: e :: v :: s) g; turn w (b :: n :: e :: v :: s) (o :: g); turn b (n :: e :: v :: s) (w :: o :: g); turn n (e :: v :: s) (b :: w :: o :: g); turn e (v :: s) (n :: b :: w :: o :: g);
    turn v s (e :: n :: b :: w :: o :: g); if r.star then turn [ 42 ] [] (v :: e :: n :: b :: w :: o :: g) else ()

let (row_there @ total) (r : {r : row | is_row r}) : {u : unit | row_in (words_turned r) === Some r} =
  is_row_def r; is_side_def r.side; words_turned_def r; let l = words_turned r in row_in_def l; value_told r.star r.value;
  let k = digits r.number [ 41 ] in let g = gaps r.gap [] in number_there r.number; gaps_there 0Z r.gap; row_with_def r.star r.side r.value r.spread r.count k g;
  match r.side with
  | Root i -> bracket_told i; row_before_def r.star (i :: r.value :: r.spread :: r.count :: [ 114; 111; 111; 116 ] :: k :: g)
  | Upto a -> row_before_def r.star (r.value :: r.spread :: r.count :: a.bound :: [ 60; 61 ] :: a.name :: k :: g)
  | Above a -> row_before_def r.star (r.value :: r.spread :: r.count :: a.bound :: [ 62 ] :: a.name :: k :: g)

let (with_back @ total) (star : bool) (side : side) (value : signs) (spread : signs) (count : signs) (k : signs) (l : signs list) :
    {u : unit | match row_with star side value spread count k l with
      | Some r -> r.star === star && r.side === side && r.value === value && r.spread === spread && r.count === count && k === digits r.number [ 41 ] && l === gaps r.gap [] && 0Z <= r.gap && 1Z <= r.number && is_value star value && is_loose count && is_loose spread
      | None -> true} =
  row_with_def star side value spread count k l; number_was k; gaps_back 0Z l
let (before_back @ total) (star : bool) (l : signs list) : {u : unit | match row_before star l with Some r -> r.star === star && is_row r && (if star then words_turned r === [ 42 ] :: l else words_turned r === l) | None -> true} =
  row_before_def star l;
  match row_before star l with
  | None -> ()
  | Some r ->
    is_row_def r; words_turned_def r; is_side_def r.side;
    (match l with
      | i :: value :: spread :: count :: m when is_bracketed i -> (match m with [ 114; 111; 111; 116 ] :: k :: l -> with_back star (Root i) value spread count k l | _ -> ())
      | value :: spread :: count :: bound :: sign :: name :: k :: l ->
        (match sign with [ 60; 61 ] -> with_back star (Upto { name; bound }) value spread count k l | [ 62 ] -> with_back star (Above { name; bound }) value spread count k l | _ -> ())
      | _ -> ())
let (row_back @ total) (l : signs list) : {u : unit | match row_in l with Some r -> is_row r && words_turned r === l | None -> true} =
  row_in_def l; match l with [ 42 ] :: r -> before_back true r | _ -> before_back false l

let[@def] row_line (r : row) : signs = with_between 32 (row_words r)
let rec (joined_free @ total) (c : int) (v : signs) (w : signs) : {u : unit | free c (Text_laws.append v w) === (free c v && free c w)} = Text_laws.append_def v w; free_def c v; match v with [] -> () | d :: r -> free_def c (d :: Text_laws.append r w); joined_free c r w
let rec (between_free @ total) (l : {l : signs list | all_free 10 l}) : {u : unit | free 10 (with_between 32 l)} =
  with_between_def 32 l; all_free_def 10 l;
  match l with [] -> free_def 10 [] | w :: r -> (match r with [] -> () | _ :: _ -> between_free r; let m = with_between 32 r in free_def 10 (32 :: m); joined_free 10 w (32 :: m))
let (words_free @ total) (c : {c : int | c === 32 || c === 10}) (r : {r : row | is_row r}) : {u : unit | all_free c (row_words r) && is_some_list (row_words r)} =
  is_row_def r; is_side_def r.side; row_words_def r; let u = { size = r.count; error = r.spread } in let k = digits r.number [ 41 ] in let l = words_from r.side u r.value r.star in
  words_from_def r.side u r.value r.star; star_word_def r.star; number_there r.number; value_told r.star r.value; loose_is_word r.count; loose_is_word r.spread;
  let word (w : {w : signs | is_word w}) : {u : unit | free c w} = word_free w in
  let sign (w : {w : signs | w === [ 114; 111; 111; 116 ] || w === [ 60; 61 ] || w === [ 62 ] || w === [ 42 ]}) : {u : unit | free c w} =
    free_def c []; match w with [] -> () | a :: x -> free_def c w; (match x with [] -> () | b :: y -> free_def c x; (match y with [] -> () | d :: z -> free_def c y; (match z with [] -> () | _ :: _ -> free_def c z))) in
  let some (w : {w : signs | free c w}) (l : {l : signs list | all_free c l}) : {u : unit | all_free c (w :: l)} = all_free_def c (w :: l) in
  all_free_def c []; word k; word r.value; word r.count; word r.spread; let v = r.value in let e = r.spread in let n = r.count in let s = star_word r.star in
  (if r.star then begin sign [ 42 ]; some [ 42 ] [] end else ());
  (match r.side with
    | Root i -> bracket_told i; word i; sign [ 114; 111; 111; 116 ]; some i s; some v (i :: s); some e (v :: i :: s); some n (e :: v :: i :: s); some [ 114; 111; 111; 116 ] (n :: e :: v :: i :: s)
    | Upto a -> asked_told a; word a.name; word a.bound; sign [ 60; 61 ]; let b = a.bound in some v s; some e (v :: s); some n (e :: v :: s); some b (n :: e :: v :: s); some [ 60; 61 ] (b :: n :: e :: v :: s); some a.name ([ 60; 61 ] :: b :: n :: e :: v :: s)
    | Above a -> asked_told a; word a.name; word a.bound; sign [ 62 ]; let b = a.bound in some v s; some e (v :: s); some n (e :: v :: s); some b (n :: e :: v :: s); some [ 62 ] (b :: n :: e :: v :: s); some a.name ([ 62 ] :: b :: n :: e :: v :: s));
  some k l; gaps_free c r.gap (k :: l); gaps_def r.gap (k :: l); is_some_list_def (row_words r)
(* A line is read as its parts, and a line that is read is written for its parts. *)
let (line_there @ total) (r : {r : row | is_row r}) : {u : unit | row_in (cut_on 32 [] [] (row_line r)) === Some r && free 10 (row_line r)} =
  let l = row_words r in row_line_def r; words_free 32 r; words_free 10 r; is_some_list_def l; words_cut 32 [] l; words_are_turned r; row_there r; between_free l
let (line_back @ total) (w : signs) : {u : unit | match row_in (cut_on 32 [] [] w) with Some r -> is_row r && w === row_line r | None -> true} =
  let l = cut_on 32 [] [] w in row_back l; match row_in l with None -> () | Some r -> words_back w; words_are_turned r; turned (row_words r); row_line_def r

(* {1 A drawing}  The parts of its first line, when it has the number [k] and [n] blanks in front. *)

let[@def] row_of (k : t) (n : t) (side : side) (d : drawn) : row =
  match d with
  | End e -> { gap = n; number = k; side; count = e.end_unused.size; spread = e.end_unused.error; value = e.leaf; star = true }
  | Fork (f, _, _) -> { gap = n; number = k; side; count = f.unused.size; spread = f.unused.error; value = f.mean; star = false }
let[@def] low_side (f : fork) : side = Upto { name = f.asks; bound = f.at_limit }
let[@def] high_side (f : fork) : side = Above { name = f.asks; bound = f.at_limit }
let (row_is @ total) (k : {k : t | 1Z <= k}) (n : {n : t | 0Z <= n}) (side : {s : side | is_side s}) (d : {d : drawn | is_drawn d}) :
    {u : unit | is_row (row_of k n side d) && (match d with
      | End e -> line_of k n side e.end_unused e.leaf true === row_line (row_of k n side d)
      | Fork (f, _, _) -> line_of k n side f.unused f.mean false === row_line (row_of k n side d) && is_side (low_side f) && is_side (high_side f))} =
  let r = row_of k n side d in row_of_def k n side d; is_row_def r; row_line_def r; row_words_def r; is_value_def r.star r.value; is_drawn_def d;
  match d with
  | End e -> is_unused_def e.end_unused; line_of_def k n side e.end_unused e.leaf true
  | Fork (f, _, _) ->
    is_unused_def f.unused; line_of_def k n side f.unused f.mean false; low_side_def f; high_side_def f; is_side_def (low_side f); is_side_def (high_side f); is_asked_def { name = f.asks; bound = f.at_limit }; is_asked_def { name = f.asks; bound = f.at_limit }

(* The lines of [d] from the last to the first, and behind them [l]. *)
let[@def] rec up (k : t) (n : t) (side : side) (d : drawn) (l : signs list) : signs list =
  let l = row_line (row_of k n side d) :: l in match d with End _ -> l | Fork (f, low, high) -> up (2Z * k + 1Z) (n + 2Z) (high_side f) high (up (2Z * k) (n + 2Z) (low_side f) low l)
let rec (lines_are_up @ total) (k : {k : t | 1Z <= k}) (n : {n : t | 0Z <= n}) (side : {s : side | is_side s}) (d : {d : drawn | is_drawn d}) (later : signs list) (l : signs list) :
    {u : unit | onto (lines_of k n side d later) l === onto later (up k n side d l)} =
  lines_of_def k n side d later; up_def k n side d l; row_is k n side d; is_drawn_def d; let w = row_line (row_of k n side d) in
  match d with
  | End _ -> onto_def (w :: later) l
  | Fork (f, low, high) ->
    low_side_def f; high_side_def f;
    let m = lines_of (2Z * k + 1Z) (n + 2Z) (high_side f) high later in onto_def (w :: lines_of (2Z * k) (n + 2Z) (low_side f) low m) l;
    lines_are_up (2Z * k) (n + 2Z) (low_side f) low m (w :: l); lines_are_up (2Z * k + 1Z) (n + 2Z) (high_side f) high later (up (2Z * k) (n + 2Z) (low_side f) low (w :: l))
let rec (size_some @ total) (d : drawn) : {u : unit | 1Z <= size_of d} = size_of_def d; match d with End _ -> () | Fork (_, low, high) -> size_some low; size_some high
let rec (lines_free @ total) (k : {k : t | 1Z <= k}) (n : {n : t | 0Z <= n}) (side : {s : side | is_side s}) (d : {d : drawn | is_drawn d}) (later : {l : signs list | all_free 10 l}) :
    {u : unit | all_free 10 (lines_of k n side d later) && many (lines_of k n side d later) = size_of d + many later} =
  let l = lines_of k n side d later in lines_of_def k n side d later; row_is k n side d; line_there (row_of k n side d); is_drawn_def d; size_of_def d; all_free_def 10 l; let w = row_line (row_of k n side d) in
  match d with
  | End _ -> Reading_laws.many_step w later
  | Fork (f, low, high) ->
    low_side_def f; high_side_def f; lines_free (2Z * k + 1Z) (n + 2Z) (high_side f) high later; let m = lines_of (2Z * k + 1Z) (n + 2Z) (high_side f) high later in
    lines_free (2Z * k) (n + 2Z) (low_side f) low m; Reading_laws.many_step w (lines_of (2Z * k) (n + 2Z) (low_side f) low m)

let rec (many_turned @ total) (l : signs list) (a : signs list) : {u : unit | many (onto l a) = many l + many a} =
  onto_def l a; Reading_laws.many_none l; match l with [] -> () | w :: r -> many_turned r (w :: a); Reading_laws.many_step w a; Reading_laws.many_step w r

(* {1 The way there}  When the lines of [d] are read, its first line lies on the pile, and its nodes are in front of those that were there. *)

let (joined @ total) (i : t) (k : t) (n : t) (side : side) (f : fork) (low : drawn) (high : drawn) (d : {d : drawn | d === Fork (f, low, high) && is_drawn d}) (j : t) :
    {u : unit | match feature_of f.asks, decimal 9Z f.at_limit with
      | Some feature, Some limit -> split_of (row_of k n side d) { place = i; row = row_of (2Z * k) (n + 2Z) (low_side f) low } { place = j; row = row_of (2Z * k + 1Z) (n + 2Z) (high_side f) high } === Some (Split { feature; limit; at_most = i; beyond = j })
      | _ -> false} =
  is_drawn_def d; let u = row_of (2Z * k) (n + 2Z) (low_side f) low in let v = row_of (2Z * k + 1Z) (n + 2Z) (high_side f) high in
  row_of_def k n side d; row_of_def (2Z * k) (n + 2Z) (low_side f) low; row_of_def (2Z * k + 1Z) (n + 2Z) (high_side f) high; low_side_def f; high_side_def f; same_is f.asks f.asks; same_is f.at_limit f.at_limit;
  split_of_def (row_of k n side d) { place = i; row = u } { place = j; row = v }; (match low, high with End _, _ | Fork _, _ -> ()); (match high with End _ | Fork _ -> ())
let rec (nodes_there @ total) (i : t) (k : {k : t | 1Z <= k}) (n : {n : t | 0Z <= n}) (side : {s : side | is_side s}) (d : {d : drawn | is_drawn d}) (s : stub list) (o : node list) (l : signs list) :
    {u : unit | nodes_from (i + size_of d - 1Z) s o (up k n side d l) === nodes_from (i - 1Z) ({ place = i; row = row_of k n side d } :: s) (list_of i d o) l} =
  let r = row_of k n side d in let w = row_line r in row_is k n side d; line_there r; up_def k n side d l; list_of_def i d o; size_of_def d; is_drawn_def d; row_of_def k n side d;
  match d with
  | End _ -> nodes_from_def i s o (w :: l)
  | Fork (f, low, high) ->
    let j = i + 1Z + size_of low in
    nodes_there j (2Z * k + 1Z) (n + 2Z) (high_side f) high s o (up (2Z * k) (n + 2Z) (low_side f) low (w :: l));
    let b = { place = j; row = row_of (2Z * k + 1Z) (n + 2Z) (high_side f) high } in let p = list_of j high o in
    nodes_there (i + 1Z) (2Z * k) (n + 2Z) (low_side f) low (b :: s) p (w :: l);
    let a = { place = i + 1Z; row = row_of (2Z * k) (n + 2Z) (low_side f) low } in
    joined (i + 1Z) k n side f low high d j; nodes_from_def i (a :: b :: s) (list_of (i + 1Z) low p) (w :: l)
(* The text of a picture is read as the nodes of its tree. *)
let (text_there @ total) (p : {p : picture | is_picture p}) : {u : unit | nodes_said (text_of p) === Some (list_of 0Z p.tree [])} =
  is_picture_def p; text_of_def p; let side = Root p.image in let d = p.tree in is_side_def side; all_free_def 10 []; Reading_laws.many_none ([] : signs list);
  let l = lines_of 1Z 0Z side d [] in lines_free 1Z 0Z side d []; lines_cut [] l; nodes_said_def (text_of p); lines_are_up 1Z 0Z side d [] []; let m = up 1Z 0Z side d [] in onto_def [] m;
  many_turned l []; nodes_there 0Z 1Z 0Z side d [] [] []; let r = row_of 1Z 0Z side d in row_of_def 1Z 0Z side d; nodes_from_def (-1Z) [ { place = 0Z; row = r } ] (list_of 0Z d []) []; is_top_def r

(* {1 The way back}  The pile [s] with the drawings [ds] of its nodes: each first line is that of its drawing. *)

let[@def] fits (r : row) (d : drawn) : bool @ ghost = ghost_ (is_row r && is_drawn d && r === row_of r.number r.gap r.side d)
let[@def] rec all_fit (s : stub list) (ds : drawn list) : bool @ ghost = ghost_ (match s, ds with [], [] -> true | a :: s, d :: ds -> fits a.row d && all_fit s ds | _ -> false)
(* The lines and the nodes of all of them. *)
let[@def] rec lines_on (s : stub list) (ds : drawn list) : signs list = match s, ds with a :: s, d :: ds -> lines_of a.row.number a.row.gap a.row.side d (lines_on s ds) | _ -> []
let[@def] rec nodes_on (s : stub list) (ds : drawn list) : node list = match s, ds with a :: s, d :: ds -> list_of a.place d (nodes_on s ds) | _ -> []
(* The places follow one another from [i] on. *)
let[@def] rec seated (i : t) (s : stub list) (ds : drawn list) : bool = match s, ds with [], [] -> true | a :: s, d :: ds -> a.place = i && seated (i + size_of d) s ds | _ -> false

(* The line [r] with the drawings [low] and [high] below it. *)
let (fork_told @ total) (r : {r : row | is_row r && not r.star}) (a : stub) (b : stub) (low : {d : drawn | fits a.row d}) (high : {d : drawn | fits b.row d}) :
    {d : drawn | match split_of r a b with
      | None -> true
      | Some v ->
        (match d with
          | End _ -> false
          | Fork (f, x, y) ->
            x === low && y === high && fits r d && (match v with Split s -> feature_of f.asks === Some s.feature && decimal 9Z f.at_limit === Some s.limit && s.at_most = a.place && s.beyond = b.place | Leaf _ -> false)
            && a.row.number = 2Z * r.number && b.row.number = 2Z * r.number + 1Z && a.row.gap = r.gap + 2Z && b.row.gap = r.gap + 2Z && a.row.side === low_side f && b.row.side === high_side f)} =
  split_of_def r a b; is_row_def r; is_value_def r.star r.value; fits_def a.row low; fits_def b.row high;
  let made (asks : signs) (at_limit : signs) : {d : drawn | d === Fork ({ unused = { size = r.count; error = r.spread }; mean = r.value; asks; at_limit }, low, high)} =
    Fork ({ unused = { size = r.count; error = r.spread }; mean = r.value; asks; at_limit }, low, high) in
  match a.row.side, b.row.side with
  | Upto x, Above y ->
    let d = made x.name x.bound in let f = { unused = { size = r.count; error = r.spread }; mean = r.value; asks = x.name; at_limit = x.bound } in
    same_is x.name y.name; same_is x.bound y.bound; is_drawn_def d; is_unused_def f.unused; low_side_def f; high_side_def f; fits_def r d; row_of_def r.number r.gap r.side d; d
  | _ -> made [] []

let rec (drawn_back @ total) (i : t) (s : stub list) (ds : {ds : drawn list | all_fit s ds && seated (i + 1Z) s ds}) (l : {l : signs list | many l = i + 1Z}) :
    {p : picture | match nodes_from i s (nodes_on s ds) l with
      | Some nodes -> is_picture p && nodes === list_of 0Z p.tree [] && onto l (lines_on s ds) === lines_of 1Z 0Z (Root p.image) p.tree []
      | None -> true} =
  let o = nodes_on s ds in let g = lines_on s ds in nodes_from_def i s o l; onto_def l g; Reading_laws.many_none l; all_fit_def s ds; seated_def (i + 1Z) s ds; nodes_on_def s ds; lines_on_def s ds;
  let nothing : picture = { image = []; tree = End { end_unused = { size = []; error = [] }; leaf = [] } } in
  match l with
  | [] ->
    (match s, ds with
      | [ a ], d :: m ->
        all_fit_def [] m; nodes_on_def [] m; lines_on_def [] m; is_top_def a.row; fits_def a.row d; is_row_def a.row; is_side_def a.row.side;
        (match a.row.side with Root image -> let p = { image; tree = d } in is_picture_def p; p | Upto _ | Above _ -> nothing)
      | _ -> nothing)
  | w :: later ->
    line_back w; Reading_laws.many_step w later;
    (match row_in (cut_on 32 [] [] w) with
      | None -> nothing
      | Some r ->
        is_row_def r; is_value_def r.star r.value; let here = { place = i; row = r } in
        if r.star then begin
          let u = { size = r.count; error = r.spread } in let d = End { end_unused = u; leaf = r.value } in
          match decimal 6Z r.value with
          | None -> nothing
          | Some v ->
            is_drawn_def d; is_unused_def u; row_of_def r.number r.gap r.side d; fits_def r d; row_is r.number r.gap r.side d; size_of_def d; lines_of_def r.number r.gap r.side d g; list_of_def i d o;
            all_fit_def (here :: s) (d :: ds); seated_def i (here :: s) (d :: ds); lines_on_def (here :: s) (d :: ds); nodes_on_def (here :: s) (d :: ds); drawn_back (i - 1Z) (here :: s) (d :: ds) later
        end else
          (match s, ds with
            | a :: b :: s, low :: high :: ds ->
              all_fit_def (b :: s) (high :: ds); seated_def (i + 1Z + size_of low) (b :: s) (high :: ds); lines_on_def (b :: s) (high :: ds); nodes_on_def (b :: s) (high :: ds); split_of_def r a b; is_top_def a.row;
              (match split_of r a b with
                | None -> nothing
                | Some v ->
                  let d = fork_told r a b low high in
                  (match d with
                    | End _ -> nothing
                    | Fork (f, _, _) ->
                      fits_def r d; row_is r.number r.gap r.side d; size_of_def d; let g = lines_on s ds in let o = nodes_on s ds in lines_of_def r.number r.gap r.side d g; list_of_def i d o; low_side_def f; high_side_def f;
                      all_fit_def (here :: s) (d :: ds); seated_def i (here :: s) (d :: ds); lines_on_def (here :: s) (d :: ds); nodes_on_def (here :: s) (d :: ds); drawn_back (i - 1Z) (here :: s) (d :: ds) later))
            | a :: b :: s, [ _ ] -> all_fit_def (b :: s) []; nothing
            | _ -> nothing))
(* A text that says a list of nodes is the text of this picture, and the list is that of its tree. *)
let (text_back @ total) (w : signs) : {p : picture | match nodes_said w with Some nodes -> is_picture p && w === text_of p && nodes === list_of 0Z p.tree [] | None -> true} =
  nodes_said_def w;
  match cut_on 10 [] [] w with
  | [] :: l ->
    lines_back w l; all_fit_def [] []; seated_def (many l) [] []; nodes_on_def [] []; lines_on_def [] [];
    let p = drawn_back (many l - 1Z) [] [] l in text_of_def p; p
  | _ -> { image = []; tree = End { end_unused = { size = []; error = [] }; leaf = [] } }
