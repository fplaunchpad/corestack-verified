(* Section 12: the answer of pattern_spec.ml is right by pattern_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Plain
open Pattern_plain
open Place_laws
open Pattern_read_laws

(* {1 A condition} *)

type asked = { l : word list; w : t; x : entry list }
let[@def] is_asked (q : asked) : bool @ ghost = ghost_ (entries_here q.l 1Z q.w q.x && not (bad_entries q.l 1Z q.w) && is_from_to 0Z (word_at q.l 1Z) 1Z)
let[@def] is_condition_at (l : word list) (c : t) (y : condition) : bool @ ghost = ghost_ (
  y.figure_ === word_at l c && y.op === word_at l (c + 1Z) && y.up_ === word_at l (c + 2Z) && y.down_ === word_at l (c + 3Z) && is_condition (ten_to 300Z) (number_at l 3Z) y)

let rec (entry_there @ total) (l : word list) (f : t) (p : t) (x : {x : entry list | entries_here l f p x && not (bad_entries l f p)}) (g : {g : t | f <= g && g <= number_at l 3Z}) :
    {u : unit | let e = entry_at x (g - f + 1Z) in let q = figure_at l f p g in entry_here l g q e && not (bad_entry l g q)} =
  entries_here_def l f p x; bad_entries_def l f p; figure_at_def l f p g; entry_at_def x (g - f + 1Z); match x with [] -> () | _ :: r -> if g = f then () else entry_there l (f + 1Z) (entry_end l f p) r g
let (words_are @ total) (l : word list) (c : t) (y : {y : condition | is_condition_at l c y}) :
    {u : unit | number y.figure_ = number_at l c && number y.op = number_at l (c + 1Z) && number y.up_ = number_at l (c + 2Z) && number y.down_ = number_at l (c + 3Z)
      && 1Z <= number_at l c && number_at l c <= number_at l 3Z && 1Z <= number_at l (c + 1Z) && number_at l (c + 1Z) <= 6Z} =
  let top = ten_to 300Z in is_condition_at_def l c y; is_condition_def top (number_at l 3Z) y; argument_is l c 1Z (number_at l 3Z); argument_is l (c + 1Z) 1Z 6Z; argument_is l (c + 2Z) (0Z - top) top; argument_is l (c + 3Z) 1Z top

let (meets_is @ total) (l : word list) (c : t) (y : {y : condition | is_condition_at l c y}) (v : t) (x : {x : value | is_value_at l v x && not (bad_value l v)}) :
    {u : unit | x.r = number_at l (v + 2Z) && (match x.f with Some f -> x.r = 0Z && compares (number y.op) f (limit_of y) === meets l c v | None -> x.r <> 0Z && not (meets l c v))} =
  words_are l c y; value_is l v x; meets_def l c v; limit_of_def y;
  match x.f with Some f -> compares_def (number y.op) f (limit_of y); holds_is (number y.op) (number_at l v * number_at l (c + 3Z)) (number_at l (c + 2Z) * number_at l (v + 1Z)) | None -> ()
let rec (some_is @ total) (l : word list) (c : t) (y : {y : condition | is_condition_at l c y}) (v : t) (x : {x : value list | values_here l v x && not (bad_values l v (v + 3Z * how_many_values x))}) :
    {u : unit | let stop = v + 3Z * how_many_values x in some_holds (number y.op) (limit_of y) x === some_meets l c v stop && first_unknown x = first_mark l v stop} =
  let stop = v + 3Z * how_many_values x in values_here_def l v x; bad_values_def l v stop; how_many_values_def x; some_holds_def (number y.op) (limit_of y) x; first_unknown_def x; some_meets_def l c v stop; first_mark_def l v stop;
  match x with [] -> () | z :: r -> values_up r; meets_is l c y v z; some_is l c y (v + 3Z) r; or_else_def (number_at l (v + 2Z)) (first_mark l (v + 3Z) stop)

let (state_is @ total) (q : {q : asked | is_asked q}) (c : t) (y : {y : condition | is_condition_at q.l c y}) :
    {u : unit | let s = state (number_at q.l 1Z) q.x y in s.why = open_reason q.l q.w c && (if s.why = 0Z then s.v === Some (flag (is_met q.l q.w c)) else s.v === None && not (is_met q.l q.w c))} =
  is_asked_def q; let l = q.l in let w = q.w in let unknown = number_at l 1Z in words_are l c y; let g = number_at l c in entry_there l 1Z w q.x g; let e = entry_at q.x g in let p = figure_at l 1Z w g in let op = number y.op in let limit = limit_of y in
  state_def unknown q.x y; looks_at_def l w c; is_met_def l w c; open_reason_def l w c; entry_here_def l g p e; bad_entry_def l g p; entry_end_def l g p; known_def 0Z; known_def 1Z; argument_is l 1Z 0Z 1Z;
  match e with
  | One x -> of_one_def op limit x; meets_is l c y p x; missing_def x.r; (match x.f with Some f -> let b = compares op f limit in flag_is b; flag_def b; flag_def false; known_def (one_if b) | None -> flag_def false)
  | Any x -> of_any_def op limit x; some_is l c y (p + 2Z) x; over_def (first_unknown x) 0Z; missing_def (first_unknown x); flag_def true; flag_def false
  | Absent r -> missing_def r; flag_def false; word_is l (p + 1Z); bad_argument_def l (p + 1Z) 1Z 5Z; outside_def 1Z (number_at l (p + 1Z)) 5Z

(* {1 A pattern} *)

let rec (states_are @ total) (q : {q : asked | is_asked q}) (c : t) (y : {y : condition list | conditions_here q.l c y && are_conditions (ten_to 300Z) (number_at q.l 3Z) y}) :
    {u : unit | let s = states (number_at q.l 1Z) q.x y in let stop = conditions_end c y in some_fails s === one_is_wrong q.l q.w c stop && how_many_hold s = met_count q.l q.w c stop && first_missing s = first_open q.l q.w c stop} =
  let l = q.l in let w = q.w in let unknown = number_at l 1Z in let s = states unknown q.x y in let stop = conditions_end c y in
  states_def unknown q.x y; conditions_here_def l c y; are_conditions_def (ten_to 300Z) (number_at l 3Z) y; conditions_end_def c y; how_many_conditions_def y; some_fails_def s; how_many_hold_def s; first_missing_def s;
  one_is_wrong_def l w c stop; met_count_def l w c stop; first_open_def l w c stop;
  match y with
  | [] -> ()
  | z :: r ->
    how_many_up r; conditions_end_def (c + 4Z) r; is_condition_at_def l c z; state_is q c z; num_def (state unknown q.x z); states_are q (c + 4Z) r; or_else_def (open_reason l w c) (first_open l w (c + 4Z) stop);
    let b = is_met l w c in flag_def b; one_if_def true; one_if_def false
let (pattern_is @ total) (q : {q : asked | is_asked q}) (p : t) (y : {y : pattern | number_at q.l (p + 1Z) = how_many_conditions y.conditions && conditions_here q.l (p + 2Z) y.conditions && are_conditions (ten_to 300Z) (number_at q.l 3Z) y.conditions}) :
    {u : unit | let s = states (number_at q.l 1Z) q.x y.conditions in pattern_state s === over (pattern_reason q.l q.w p) (flag (not (is_wrong q.l q.w p))) && how_many_hold s = met_count q.l q.w (p + 2Z) (pattern_end q.l p)
      && (pattern_reason q.l q.w p = 0Z || not (is_wrong q.l q.w p))} =
  let l = q.l in let w = q.w in let s = states (number_at l 1Z) q.x y.conditions in states_are q (p + 2Z) y.conditions; conditions_end_def (p + 2Z) y.conditions; pattern_end_def l p; is_wrong_def l w p; pattern_reason_def l w p; pattern_state_def s;
  let r = first_missing s in over_def r 1Z; flag_def true; flag_def false; over_def 0Z 0Z; missing_def r; over_def r (flag true); known_def 0Z; known_def 1Z

let rec (patterns_told @ total) (q : {q : asked | is_asked q}) (p : t) (y : {y : pattern list | table_here q.l p y && is_table (ten_to 300Z) (number_at q.l 3Z) y}) (hold : t) (open_ : t) (a : t option list) (o : {o : t | 0Z <= o})
    (more : {r : t option list | tail a o === pattern_answers (number_at q.l 1Z) q.x y hold open_ r}) :
    {u : unit | let n = how_many_patterns y in patterns_say q.l a q.w p n o && gives a (o + 3Z * n) (hold + holding q.l q.w p n) && gives a (o + 3Z * n + 1Z) (open_ + left_open q.l q.w p n) && tail a (o + 3Z * n + 2Z) === more && 0Z <= n} =
  let l = q.l in let w = q.w in let n = how_many_patterns y in let unknown = number_at l 1Z in pattern_answers_def unknown q.x y hold open_ more; table_here_def l p y; is_table_def (ten_to 300Z) (number_at l 3Z) y; how_many_patterns_def y;
  patterns_say_def l a w p n o; holding_def l w p n; left_open_def l w p n;
  match y with
  | [] -> one_told a o hold (Some open_ :: more); one_told a (o + 1Z) open_ more
  | z :: r ->
    table_is l (pattern_end l p) r; pattern_is q p z; let s = states unknown q.x z.conditions in let x = pattern_state s in argument_is l p 0Z 1Z; let counts = number z.counted = 1Z in
    let why_ = pattern_reason l w p in let right = not (is_wrong l w p) in over_def why_ (flag right); missing_def why_; known_def (flag right); num_def x; flag_def right;
    let hold' = hold + one_if (counts && x.why = 0Z && num x = 1Z) in let open_later = open_ + one_if (counts && x.why <> 0Z) in
    flag_is (counts && x.why = 0Z && num x = 1Z); flag_is (counts && x.why <> 0Z);
    let g = pattern_answers unknown q.x r hold' open_later more in put_told a o x (Some (how_many_hold s) :: g); one_told a (o + 2Z) (how_many_hold s) g; over_told a o why_ (flag right);
    patterns_told q (pattern_end l p) r hold' open_later a (o + 3Z) more

(* {1 The answer} *)

let rec (all_told @ total) (l : {l : word list | is_from_to 0Z (word_at l 1Z) 1Z}) (y : {y : pattern list | table_here l (table_at l) y && is_table (ten_to 300Z) (number_at l 3Z) y && how_many_patterns y = number_at l 4Z}) (w : t)
    (x : {x : entry list list | watersheds_here l w x && not (bad_watersheds l w (how_many_watersheds x))}) (a : t option list) (o : {o : t | 1Z <= o && o <= size a && tail a o === watershed_answers (number_at l 1Z) y x}) :
    {u : unit | watersheds_say l a w (how_many_watersheds x) o && size a = o + how_many_watersheds x * (3Z * number_at l 4Z + 2Z)} =
  let n = how_many_watersheds x in watershed_answers_def (number_at l 1Z) y x; watersheds_here_def l w x; how_many_watersheds_def x; bad_watersheds_def l w n; watersheds_say_def l a w n o; tail_size a o; size_def [];
  match x with
  | [] -> ()
  | e :: r ->
    watersheds_are l (watershed_end l w) r; let q = { l; w; x = e } in is_asked_def q; let p = table_at l in let more = watershed_answers (number_at l 1Z) y r in patterns_told q p y 0Z 0Z a o more; watershed_says_def l a w o;
    let each = 3Z * number_at l 4Z + 2Z in let last = o + each - 1Z in gives_def a last (left_open l w p (number_at l 4Z)); tail_step a last; tail_size a last; size_def (tail a last); size_up more;
    all_told l y (watershed_end l w) r a (o + each)

(* Without a figure the watersheds take no word. *)
let rec (no_words @ total) (l : word list) (w : t) (n : t) : {u : unit | not (number_at l 3Z = 0Z) || watersheds_fit l w n === (w = amount l)} =
  watersheds_fit_def l w n; entries_fit_def l 1Z w; watershed_end_def l w; figure_at_def l 1Z w (number_at l 3Z + 1Z);
  if n <= 0Z then () else no_words l (watershed_end l w) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

let (pattern_told @ total) (l : word list) : {u : unit | let a = pattern_reply l in settled (pattern_question l) (pattern_argument l) (pattern_size l) (pattern_range l) (pattern_says l a) a} =
  let a = pattern_reply l in settled_def (pattern_question l) (pattern_argument l) (pattern_size l) (pattern_range l) (pattern_says l a) a;
  pattern_reply_def l; pattern_question_def l; pattern_argument_def l; pattern_size_def l; pattern_range_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; word_is l 4Z; amount_rest l 5Z; amount_up rest; let n = number_at l 2Z in let figures = number_at l 3Z in let patterns = number_at l 4Z in
    if is_number l 2Z && is_number l 3Z && is_number l 4Z && 0Z <= n && 0Z <= figures && 0Z <= patterns then begin
      kinds_read l 1Z; watersheds_at_def l; table_at_def l;
      match kinds_of figures rest with
      | No_kinds -> ()
      | Kinds (kinds, b) ->
        table_read l (table_at l) patterns;
        (match table_of patterns b with
         | No_table -> ()
         | Table (table, b) ->
           if figures = 0Z then begin
             no_words l (watersheds_at l) n; amount_rest l (watersheds_at l); amount_def b; (match b with [] -> () | _ :: more -> amount_up more);
             table_is l (table_at l) table; argument_is l 1Z 0Z 1Z; outside_def 1Z figures 1_000Z end
           else begin
           watersheds_read l kinds (watersheds_at l) n;
           (match watersheds_of kinds n b with
            | No_watersheds -> ()
            | Watersheds all ->
              table_is l (table_at l) table; watersheds_are l (watersheds_at l) all; argument_is l 1Z 0Z 1Z; outside_def 1Z figures 1_000Z;
              if pattern_argument l || pattern_size l || pattern_range l then () else begin pattern_says_def l a; size_def a; size_up (tail a 1Z); all_told l table (watersheds_at l) all a 1Z end) end)
    end else ()
  | _ -> ()

(* {1 No other answer} *)

let rec (patterns_one @ total) (l : word list) (a : t option list) (b : t option list) (w : t) (p : t) (n : {n : t | 0Z <= n}) (o : {o : t | 0Z <= o && same_before a b o && patterns_say l a w p n o && patterns_say l b w p n o}) :
    {u : unit | same_before a b (o + 3Z * n)} =
  patterns_say_def l a w p n o; patterns_say_def l b w p n o;
  if n = 0Z then () else begin figure_more a b o (pattern_reason l w p) (flag (not (is_wrong l w p))); one_more a b (o + 2Z) (met_count l w (p + 2Z) (pattern_end l p)); patterns_one l a b w (pattern_end l p) (n - 1Z) (o + 3Z) end
[@@decreases n]
let rec (watersheds_one @ total) (l : {l : word list | 0Z <= number_at l 4Z}) (a : t option list) (b : t option list) (w : t) (n : {n : t | 0Z <= n}) (o : {o : t | 0Z <= o && same_before a b o && watersheds_say l a w n o && watersheds_say l b w n o}) :
    {u : unit | same_before a b (o + n * (3Z * number_at l 4Z + 2Z))} =
  watersheds_say_def l a w n o; watersheds_say_def l b w n o;
  if n = 0Z then () else begin
    let p = table_at l in let k = number_at l 4Z in watershed_says_def l a w o; watershed_says_def l b w o; patterns_one l a b w p k o; one_more a b (o + 3Z * k) (holding l w p k); one_more a b (o + 3Z * k + 1Z) (left_open l w p k);
    watersheds_one l a b (watershed_end l w) (n - 1Z) (o + 3Z * k + 2Z) end
[@@decreases n]
let (pattern_one @ total) (l : {l : word list | pattern_question l}) (a : {a : t option list | gives a 0Z 0Z && pattern_says l a}) (b : {b : t option list | gives b 0Z 0Z && pattern_says l b}) : {u : unit | a === b} =
  pattern_question_def l; pattern_says_def l a; pattern_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; watersheds_one l a b (watersheds_at l) (number_at l 2Z) 1Z; same_list a b

(* {1 The published table} *)

let[@def transparent] word_of (v : t) : word = Word (Some v)
let (two_front @ total) (a : t) (b : t) (l : t list) (rest : word list) : {u : unit | in_front (a :: b :: l) rest === word_of a :: word_of b :: in_front l rest} = in_front_def (a :: b :: l) rest; in_front_def (b :: l) rest
let (condition_front @ total) (f : t) (op : t) (up : t) (down : t) (l : t list) (rest : word list) : {u : unit | in_front (f :: op :: up :: down :: l) rest === condition_words f op up down (in_front l rest)} =
  condition_words_def f op up down (in_front l rest); two_front f op (up :: down :: l) rest; two_front up down l rest
let (pattern_front @ total) (counted : t) (n : t) (l : t list) (rest : word list) : {u : unit | in_front (counted :: n :: l) rest === pattern_words counted n (in_front l rest)} = pattern_words_def counted n (in_front l rest); two_front counted n l rest
let (kinds_front @ total) (l : t list) (rest : word list) : {u : unit | in_front (0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 1Z :: 1Z :: 0Z :: l) rest === kind_words 1Z (in_front l rest)} =
  let r = in_front l rest in let l11 = 1Z :: 1Z :: 0Z :: l in let l9 = 0Z :: 0Z :: l11 in let l7 = 0Z :: 0Z :: l9 in let l5 = 0Z :: 0Z :: l7 in let l3 = 0Z :: 0Z :: l5 in
  two_front 0Z 0Z l3 rest; two_front 0Z 0Z l5 rest; two_front 0Z 0Z l7 rest; two_front 0Z 0Z l9 rest; two_front 0Z 0Z l11 rest; two_front 1Z 1Z (0Z :: l) rest; in_front_def (0Z :: l) rest;
  kind_words_def 1Z r; kind_words_def 2Z r; kind_words_def 3Z r; kind_words_def 4Z r; kind_words_def 5Z r; kind_words_def 6Z r; kind_words_def 7Z r; kind_words_def 8Z r; kind_words_def 9Z r; kind_words_def 10Z r;
  kind_words_def 11Z r; kind_words_def 12Z r; kind_words_def 13Z r; kind_words_def 14Z r
let (published_words_told @ total) (rest : word list) : {u : unit | published_words rest === in_front (published ()) rest} =
  published_words_def rest; published_def (); hectare_def (); in_front_def [] rest;
  let c81 = 13Z :: 4Z :: 100Z :: 1Z :: [] in condition_front 13Z 4Z 100Z 1Z [] rest; let p8 = 0Z :: 1Z :: c81 in pattern_front 0Z 1Z c81 rest;
  let c72 = 12Z :: 3Z :: 33Z :: 1Z :: p8 in condition_front 12Z 3Z 33Z 1Z p8 rest; let c71 = 11Z :: 3Z :: 17Z :: 1Z :: c72 in condition_front 11Z 3Z 17Z 1Z c72 rest; let p7 = 0Z :: 2Z :: c71 in pattern_front 0Z 2Z c71 rest;
  let c61 = 10Z :: 5Z :: 1Z :: 1Z :: p7 in condition_front 10Z 5Z 1Z 1Z p7 rest; let p6 = 1Z :: 1Z :: c61 in pattern_front 1Z 1Z c61 rest;
  let c51 = 9Z :: 3Z :: 5_000_000_000Z :: 1Z :: p6 in condition_front 9Z 3Z 5_000_000_000Z 1Z p6 rest; let p5 = 1Z :: 1Z :: c51 in pattern_front 1Z 1Z c51 rest;
  let c42 = 8Z :: 3Z :: 3_000_000_000Z :: 1Z :: p5 in condition_front 8Z 3Z 3_000_000_000Z 1Z p5 rest; let c41 = 7Z :: 3Z :: 3_000_000_000Z :: 1Z :: c42 in condition_front 7Z 3Z 3_000_000_000Z 1Z c42 rest; let p4 = 1Z :: 2Z :: c41 in pattern_front 1Z 2Z c41 rest;
  let c32 = 6Z :: 1Z :: -1Z :: 1Z :: p4 in condition_front 6Z 1Z (-1Z) 1Z p4 rest; let c31 = 5Z :: 4Z :: 30Z :: 100Z :: c32 in condition_front 5Z 4Z 30Z 100Z c32 rest; let p3 = 1Z :: 2Z :: c31 in pattern_front 1Z 2Z c31 rest;
  let c22 = 4Z :: 5Z :: 2Z :: 1Z :: p3 in condition_front 4Z 5Z 2Z 1Z p3 rest; let c21 = 3Z :: 5Z :: 2Z :: 1Z :: c22 in condition_front 3Z 5Z 2Z 1Z c22 rest; let p2 = 1Z :: 2Z :: c21 in pattern_front 1Z 2Z c21 rest;
  let c12 = 2Z :: 1Z :: -1Z :: 1Z :: p2 in condition_front 2Z 1Z (-1Z) 1Z p2 rest; let c11 = 1Z :: 2Z :: 0Z :: 1Z :: c12 in condition_front 1Z 2Z 0Z 1Z c12 rest; let p1 = 1Z :: 2Z :: c11 in pattern_front 1Z 2Z c11 rest;
  let k = 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 0Z :: 1Z :: 1Z :: 0Z :: p1 in kinds_front p1 rest; two_front 13Z 8Z k rest
let (published_is @ total) (l : word list) : {u : unit | in_full l === with_published l} =
  in_full_def l; with_published_def l;
  match l with
  | _ :: _ :: _ :: rest -> published_words_told rest
  | _ -> ()
