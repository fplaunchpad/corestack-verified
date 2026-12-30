(* The conditions, the patterns and the answer: engine_spec.ml works out what patterns_plain.ml says, and no other answer is right. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Plain
open Grid_plain
open Names_plain
open Pattern_plain
open Lines_plain
open Patterns_plain
open Place_laws
open Grid_laws
open Names_laws
open Pattern_read_laws
open Stand_laws
open Refuse_laws
open Layer_laws
open Reduce_laws
open Kind_laws

(* {1 What is asked}  A question that is not refused, without its columns and names. *)

type question = { l : word list; lists : lists; wanted : wanted list; q : given; unknown : t }
let[@def] is_question (k : question) : bool @ ghost = ghost_ (
  let l = k.l in
  k.unknown = number_at l 3Z && 0Z <= k.unknown && k.unknown <= 1Z && k.q.unrated = number_at l 4Z && k.q.crit = number_at l 5Z && columns_stand l 11Z (number_at l 6Z) && not (bad_years l 11Z (number_at l 6Z))
  && are_figures l k.wanted && lists_here l (lists_at l) k.lists && 0Z <= lists_at l && layers_here l (layers_at l) k.q.values && how_many_layers k.q.values = number_at l 8Z && 0Z <= layers_at l)
let[@def transparent] is_watershed (k : question) (h : here) : bool @ ghost = ghost_ (is_question k && h.l === k.l && is_here h)
let[@def transparent] own_in (k : question) (h : here) : own = { rows = h.rows_; names = h.names_; villages = list_at k.lists h.w }

let[@def] rec wanted_in (l : wanted list) (i : t) : wanted = match l with [] -> { kind = Odd; gaps = Odd; extra = Odd; columns = [] } | x :: more -> if i <= 1Z then x else wanted_in more (i - 1Z)
let rec (figure_there @ total) (l : word list) (q : given) (own : own) (p : t) (f : {f : wanted list | wanteds_here l p f && not (bad_wanteds l p (how_many_wanted f))}) (i : {i : t | 1Z <= i && i <= how_many_wanted f}) :
    {u : unit | let e = wanteds_end l p (i - 1Z) in let x = wanted_in f i in Pattern_spec.entry_at (figures_of q own f) i === figure_of q own x && is_wanted_at l e x && not (bad_wanted l e)} =
  wanteds_here_def l p f; bad_wanteds_def l p (how_many_wanted f); how_many_wanted_def f; wanteds_end_def l p (i - 1Z); wanted_in_def f i; figures_of_def q own f; Pattern_spec.entry_at_def (figures_of q own f) i;
  match f with [] -> () | _ :: more -> if i = 1Z then () else figure_there l q own (wanted_end l p) more (i - 1Z)

(* {1 A condition}  Its words stand at place [c]. *)

let[@def] is_condition_here (l : word list) (c : t) (y : Pattern_spec.condition) : bool @ ghost = ghost_ (
  y.Pattern_spec.figure_ === word_at l c && y.Pattern_spec.op === word_at l (c + 1Z) && y.Pattern_spec.up_ === word_at l (c + 2Z) && y.Pattern_spec.down_ === word_at l (c + 3Z) && Pattern_spec.is_condition (Pattern_spec.ten_to 300Z) (number_at l 9Z) y)
let (condition_says @ total) (l : word list) (c : t) (y : {y : Pattern_spec.condition | is_condition_here l c y}) :
    {u : unit | let limit = Pattern_spec.limit_of y in number y.Pattern_spec.figure_ = number_at l c && number y.Pattern_spec.op = number_at l (c + 1Z) && limit.Pattern_spec.up = number_at l (c + 2Z) && limit.Pattern_spec.down = number_at l (c + 3Z)
      && 1Z <= number_at l c && number_at l c <= number_at l 9Z && 1Z <= number_at l (c + 1Z) && number_at l (c + 1Z) <= 6Z} =
  let top = Pattern_spec.ten_to 300Z in is_condition_here_def l c y; Pattern_spec.is_condition_def top (number_at l 9Z) y; Pattern_spec.limit_of_def y; argument_is l c 1Z (number_at l 9Z); argument_is l (c + 1Z) 1Z 6Z; argument_is l (c + 2Z) (0Z - top) top; argument_is l (c + 3Z) 1Z top

(* The state [s] is the one that is said of place [c]. *)
let[@def] is_state (l : word list) (w : t) (c : t) (s : cell) : bool @ ghost = ghost_ (
  s.why = unknown_why l w c && (if s.why = 0Z then s.v === Some (flag (is_fulfilled l w c)) else s.v === None && not (is_fulfilled l w c)))
let[@def transparent] settled_state (unknown : t) (s : cell) : cell = if s.why <> 0Z && unknown = 1Z then known 0Z else s
(* A state is told by whether the condition is fulfilled and by the reason why it would be unknown. *)
let (state_told @ total) (l : word list) (w : t) (c : t) (unknown : {k : t | k = number_at l 3Z && 0Z <= k && k <= 1Z}) (r : t) (b : {b : bool | b === is_fulfilled l w c && (r = 0Z || not b) && (unknown = 1Z || b || unknown_why l w c = r)}) :
    {u : unit | is_state l w c (settled_state unknown (over r (one_if b)))} =
  over_def r (one_if b); missing_def r; known_def (one_if b); known_def 0Z; one_if_def b; flag_def b; is_state_def l w c (settled_state unknown (over r (one_if b))); unknown_why_def l w c
let (villages_state @ total) (k : question) (h : {h : here | is_watershed k h}) (c : t) (y : {y : Pattern_spec.condition | is_condition_here k.l c y})
    (x : {x : wanted | let p = asks k.l c in is_wanted_at k.l p x && not (bad_wanted k.l p) && number_at k.l p = 8Z}) :
    {u : unit | let l = k.l in let op = number y.Pattern_spec.op in let limit = Pattern_spec.limit_of y in is_state l h.w c (settled_state k.unknown (match village_figure (values_at k.q.values (first_of x.columns)) (list_at k.lists h.w) with
      | Pattern_spec.One v -> Pattern_spec.of_one op limit v | Pattern_spec.Any v -> Pattern_spec.of_any op limit v | Pattern_spec.Absent r -> missing r))} =
  let l = k.l in let w = h.w in let p = asks l c in is_question_def k; is_here_def h; condition_says l c y; let limit = Pattern_spec.limit_of y in let op = number y.Pattern_spec.op in
  is_wanted_at_def l p x; bad_wanted_def l p; let cs = x.columns in wanted_end_def l p; bad_number_def 8Z (words cs); how_many_things_def l 8Z; beyond_def l (p + 4Z) (p + 5Z) (number_at l 8Z); argument_is l (p + 4Z) 1Z (number_at l 8Z);
  first_of_def cs; words_def cs; Latest_laws.words_stand_def l (p + 4Z) cs; let v = number_at l (p + 4Z) in layer_there l (layers_at l) k.q.values v; layer_at_def l v; let values = values_at k.q.values v in let place = layer_at l v in
  let villages = list_at k.lists w in village_figure_def values villages; list_is l k.lists w; let q = home_of l w in is_fulfilled_def l w c; unknown_why_def l w c;
  match villages with
  | Unlisted r -> or_else_def (list_why l w) (first_silent l place (q + 2Z) (list_end l q)); over_def r (one_if false); one_if_def false; state_told l w c k.unknown r false
  | Listed a ->
    let z = { l; c; p = place; op; limit; x = values } in is_asked_at_def z; none_passes_def z []; all_known_def z []; some_village z [] (q + 2Z) a; first_village z [] (q + 2Z) a; let e = amounts_of values (different [] a) in Pattern_spec.of_any_def op limit e;
    let r = Pattern_spec.first_unknown e in or_else_def 0Z r; one_if_def false; one_if_def true; over_def 0Z (one_if true); known_def 1Z;
    if Pattern_spec.some_holds op limit e then state_told l w c k.unknown 0Z true else state_told l w c k.unknown r false
let (number_state @ total) (k : question) (h : {h : here | is_watershed k h}) (c : t) (y : {y : Pattern_spec.condition | is_condition_here k.l c y})
    (x : {x : wanted | let p = asks k.l c in is_wanted_at k.l p x && not (bad_wanted k.l p) && number_at k.l p <> 8Z}) :
    {u : unit | is_state k.l h.w c (settled_state k.unknown (Pattern_spec.of_one (number y.Pattern_spec.op) (Pattern_spec.limit_of y) (as_value (single_figure k.q (own_in k h) x))))} =
  let l = k.l in let w = h.w in let p = asks l c in is_question_def k; condition_says l c y; let limit = Pattern_spec.limit_of y in let op = number y.Pattern_spec.op in let z = { h; p; f = x; q = k.q } in is_figure_here_def z; number_tells z (list_at k.lists w);
  let e = single_figure k.q (own_in k h) x in tells_def l w p e; as_value_def e; Pattern_spec.of_one_def op limit (as_value e); is_fulfilled_def l w c; unknown_why_def l w c; one_if_def false;
  if e.lack <> 0Z then begin over_def e.lack (one_if false); state_told l w c k.unknown e.lack false end
  else begin
    let f = { Pattern_spec.up = e.top; down = e.under } in Pattern_spec.compares_def op f limit; fulfils_def l c e.top e.under; holds_is op (e.top * limit.Pattern_spec.down) (limit.Pattern_spec.up * e.under); let b = Pattern_spec.compares op f limit in over_def 0Z (one_if b); state_told l w c k.unknown 0Z b end
let[@def transparent] entries_of (k : question) (h : here) : Pattern_spec.entry list = figures_of k.q (own_in k h) k.wanted
let (state_is @ total) (k : question) (h : {h : here | is_watershed k h}) (c : t) (y : {y : Pattern_spec.condition | is_condition_here k.l c y}) : {u : unit | is_state k.l h.w c (Pattern_spec.state k.unknown (entries_of k h) y)} =
  let l = k.l in is_question_def k; condition_says l c y; let g = number_at l c in figure_there l k.q (own_in k h) (wanteds_at l) k.wanted g; let x = wanted_in k.wanted g in asks_def l c; wanted_at_def l g; let p = asks l c in is_wanted_at_def l p x; argument_is l p 8Z 8Z;
  Pattern_spec.state_def k.unknown (entries_of k h) y; figure_of_def k.q (own_in k h) x;
  if number_at l p = 8Z then villages_state k h c y x else number_state k h c y x

(* {1 A pattern} *)

let rec (states_are @ total) (k : question) (h : {h : here | is_watershed k h}) (c : t) (y : {y : Pattern_spec.condition list | conditions_here k.l c y && Pattern_spec.are_conditions (Pattern_spec.ten_to 300Z) (number_at k.l 9Z) y}) :
    {u : unit | let s = Pattern_spec.states k.unknown (entries_of k h) y in let stop = conditions_end c y in
      Pattern_spec.some_fails s === one_fails k.l h.w c stop && Pattern_spec.how_many_hold s = fulfilled k.l h.w c stop && first_missing s = first_unclear k.l h.w c stop} =
  let l = k.l in let w = h.w in let x = entries_of k h in let s = Pattern_spec.states k.unknown x y in let stop = conditions_end c y in
  Pattern_spec.states_def k.unknown x y; conditions_here_def l c y; Pattern_spec.are_conditions_def (Pattern_spec.ten_to 300Z) (number_at l 9Z) y; conditions_end_def c y; Pattern_spec.how_many_conditions_def y; Pattern_spec.some_fails_def s; Pattern_spec.how_many_hold_def s; first_missing_def s;
  one_fails_def l w c stop; fulfilled_def l w c stop; first_unclear_def l w c stop;
  match y with
  | [] -> ()
  | z :: r ->
    how_many_up r; conditions_end_def (c + 4Z) r; is_condition_here_def l c z; state_is k h c z; let a = Pattern_spec.state k.unknown x z in is_state_def l w c a; num_def a; states_are k h (c + 4Z) r; or_else_def (unknown_why l w c) (first_unclear l w (c + 4Z) stop);
    flag_def (is_fulfilled l w c); one_if_def true; one_if_def false
let[@def] is_pattern_here (l : word list) (p : t) (y : Pattern_spec.pattern) : bool @ ghost = ghost_ (
  y.Pattern_spec.counted === word_at l p && number_at l (p + 1Z) = Pattern_spec.how_many_conditions y.Pattern_spec.conditions && conditions_here l (p + 2Z) y.Pattern_spec.conditions && Pattern_spec.are_conditions (Pattern_spec.ten_to 300Z) (number_at l 9Z) y.Pattern_spec.conditions)
let (pattern_is @ total) (k : question) (h : {h : here | is_watershed k h}) (p : t) (y : {y : Pattern_spec.pattern | is_pattern_here k.l p y}) :
    {u : unit | let l = k.l in let s = Pattern_spec.states k.unknown (entries_of k h) y.Pattern_spec.conditions in let x = Pattern_spec.pattern_state s in let r = unclear_in l h.w p in let b = holds_at l h.w p in
      x === over r (flag b) && x === pattern_in k.unknown y (entries_of k h) && Pattern_spec.how_many_hold s = fulfilled l h.w (p + 2Z) (pattern_end l p) && x.why = r && (r <> 0Z || num x = flag b) && (r = 0Z || (num x = 0Z && not b))} =
  let l = k.l in let w = h.w in let c = y.Pattern_spec.conditions in is_pattern_here_def l p y; let s = Pattern_spec.states k.unknown (entries_of k h) c in states_are k h (p + 2Z) c; conditions_end_def (p + 2Z) c; pattern_end_def l p; fails_in_def l w p; unclear_in_def l w p; holds_at_def l w p; Pattern_spec.pattern_state_def s;
  pattern_in_def k.unknown y (entries_of k h); let m = first_missing s in let b = holds_at l w p in flag_def b; let r = unclear_in l w p in over_def m 1Z; over_def r (flag b); missing_def r; known_def 0Z; known_def 1Z; num_def (Pattern_spec.pattern_state s)

(* {1 The answer} *)

let[@def] is_table_here (l : word list) (p : t) (y : Pattern_spec.pattern list) : bool @ ghost = ghost_ (table_here l p y && Pattern_spec.is_table (Pattern_spec.ten_to 300Z) (number_at l 9Z) y)
let (next_pattern @ total) (l : word list) (p : t) (y : {y : Pattern_spec.pattern list | is_table_here l p y}) :
    {u : unit | match y with [] -> true | z :: more -> is_pattern_here l p z && is_table_here l (pattern_end l p) more && number z.Pattern_spec.counted = number_at l p && 0Z <= how_many_patterns more && how_many_patterns y = 1Z + how_many_patterns more} =
  is_table_here_def l p y; table_here_def l p y; Pattern_spec.is_table_def (Pattern_spec.ten_to 300Z) (number_at l 9Z) y; how_many_patterns_def y;
  match y with [] -> () | z :: more -> is_pattern_here_def l p z; is_table_here_def l (pattern_end l p) more; argument_is l p 0Z 1Z; table_right l (pattern_end l p) more
let rec (patterns_put @ total) (k : question) (h : {h : here | is_watershed k h}) (p : t) (y : {y : Pattern_spec.pattern list | is_table_here k.l p y}) (hold : t) (open_ : t) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | let l = k.l in let n = how_many_patterns y in is_written (Pattern_spec.pattern_answers k.unknown (entries_of k h) y hold open_ r) (pattern_items l h.w p n (Number (hold + intensity l h.w p n) :: Number (open_ + unclear l h.w p n) :: items))} =
  let l = k.l in let w = h.w in let x = entries_of k h in let n = how_many_patterns y in next_pattern l p y; Pattern_spec.pattern_answers_def k.unknown x y hold open_ r; intensity_def l w p n; unclear_def l w p n; how_many_patterns_def y;
  let last = Number (hold + intensity l w p n) :: Number (open_ + unclear l w p n) :: items in pattern_items_def l w p n last;
  match y with
  | [] -> number_put open_ r items; number_put hold (Some open_ :: r) (Number open_ :: items)
  | z :: more ->
    pattern_is k h p z; let s = Pattern_spec.states k.unknown x z.Pattern_spec.conditions in let a = Pattern_spec.pattern_state s in let counts = number z.Pattern_spec.counted = 1Z in let reason = unclear_in l w p in let b = holds_at l w p in
    flag_def b; one_if_def (counts && a.why = 0Z && num a = 1Z); one_if_def (counts && a.why <> 0Z); flag_def (counts && b); flag_def (counts && reason <> 0Z); holds_at_def l w p;
    let hold' = hold + one_if (counts && a.why = 0Z && num a = 1Z) in let open_later = open_ + one_if (counts && a.why <> 0Z) in patterns_put k h (pattern_end l p) more hold' open_later r items;
    let g = Pattern_spec.pattern_answers k.unknown x more hold' open_later r in let later = pattern_items l w (pattern_end l p) (n - 1Z) last in
    number_put (Pattern_spec.how_many_hold s) g later; whole_put reason (flag b) a (Some (Pattern_spec.how_many_hold s) :: g) (Number (fulfilled l w (p + 2Z) (pattern_end l p)) :: later)

(* {1 From one watershed to the next} *)

let rec (rows_next @ total) (l : word list) (w : {w : t | w <= number_at l 2Z}) (p : t) (x : {x : column list | columns_ready l w p x}) :
    {u : unit | own_rows l w p (first_rows x) && how_many_own (first_rows x) = how_many_columns x && columns_ready l (w + 1Z) p (later_rows x) && how_many_columns (later_rows x) = how_many_columns x} =
  columns_ready_def l w p x; first_rows_def x; later_rows_def x; own_rows_def l w p (first_rows x); how_many_own_def (first_rows x); how_many_columns_def x; columns_ready_def l (w + 1Z) p (later_rows x); how_many_columns_def (later_rows x);
  match x with
  | [] -> ()
  | c :: more -> let y = c.years in rows_stand_def l (p + 1Z + 2Z * (y * (w - 1Z))) y c.rows_; how_many_rows_def c.rows_; let _ : {u : unit | y * w = y + y * (w - 1Z)} = () in how_many_rows_def []; rows_next l w (column_end l p) more
let[@def] rec named_ready (l : word list) (w : t) (p : t) (x : Names_spec.name list list) : bool @ ghost = ghost_ (match x with
  | [] -> true
  | c :: more -> are_names_of l w p c && not (some_bad_name l p (number_at l 2Z)) && named_ready l w (names_end l p (number_at l 2Z)) more)
let rec (named_first @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (p : t) (x : {x : Names_spec.name list list | named_here l 1Z p x && not (some_bad_name l p (how_many_named x * number_at l 2Z))}) : {u : unit | named_ready l 1Z p x && 0Z <= how_many_named x} =
  let w = number_at l 2Z in let k = how_many_named x in named_right l p x; named_here_def l 1Z p x; how_many_named_def x; named_ready_def l 1Z p x;
  match x with [] -> () | _ :: more -> named_right l (names_end l p w) more; let _ : {u : unit | k * w = w + (k - 1Z) * w} = () in not_less (k - 1Z) w; names_behind l p w ((k - 1Z) * w); named_first l (names_end l p w) more
let rec (names_next @ total) (l : word list) (w : {w : t | 1Z <= w && w <= number_at l 2Z}) (p : t) (x : {x : Names_spec.name list list | named_ready l w p x}) :
    {u : unit | own_names l w p (first_names x) && how_many_names (first_names x) = how_many_named x && named_ready l (w + 1Z) p (later_names x) && how_many_named (later_names x) = how_many_named x} =
  let all = number_at l 2Z in named_ready_def l w p x; first_names_def x; later_names_def x; own_names_def l w p (first_names x); how_many_names_def (first_names x); how_many_named_def x; named_ready_def l (w + 1Z) p (later_names x); how_many_named_def (later_names x);
  match x with
  | [] -> ()
  | c :: more ->
    let q = names_end l p (w - 1Z) in are_names_of_def l w p c; names_here_def l q c; how_many_names_def c; names_behind l p (w - 1Z) 1Z; names_end_def l q 1Z; names_end_def l (name_end l q) 0Z; names_behind l p (w - 1Z) (all - w + 1Z); some_bad_name_def l q (all - w + 1Z); some_bad_name_def l q 1Z; some_bad_name_def l (name_end l q) 0Z;
    how_many_names_def []; names_here_def l (name_end l q) []; are_names_of_def l (w + 1Z) p (match c with [] -> [] | _ :: r -> r); names_next l w (names_end l p all) more

(* The columns and names of the watersheds from [w] on. *)
type left = { w_ : t; columns : column list; names : Names_spec.name list list }
let[@def] is_left (k : question) (x : left) : bool @ ghost = ghost_ (
  let l = k.l in is_question k && 1Z <= x.w_ && columns_ready l x.w_ 11Z x.columns && how_many_columns x.columns = number_at l 6Z && (number_at l 2Z < x.w_ || (named_ready l x.w_ (names_at l) x.names && how_many_named x.names = number_at l 7Z)))
let[@def transparent] here_of (k : question) (x : left) : here = { l = k.l; w = x.w_; rows_ = first_rows x.columns; names_ = first_names x.names }
let[@def transparent] later_of (x : left) : left = { w_ = x.w_ + 1Z; columns = later_rows x.columns; names = later_names x.names }
let[@def transparent] figures_left (k : question) (x : left) : Pattern_spec.entry list list = watersheds_from k.q k.lists k.wanted x.w_ (number_at k.l 2Z) x.columns x.names
let (left_step @ total) (k : question) (x : {x : left | is_left k x}) :
    {u : unit | if number_at k.l 2Z < x.w_ then figures_left k x === [] else is_watershed k (here_of k x) && is_left k (later_of x) && figures_left k x === entries_of k (here_of k x) :: figures_left k (later_of x)} =
  let l = k.l in is_left_def k x; watersheds_from_def k.q k.lists k.wanted x.w_ (number_at l 2Z) x.columns x.names;
  if number_at l 2Z < x.w_ then () else begin rows_next l x.w_ 11Z x.columns; names_next l x.w_ (names_at l) x.names; is_here_def (here_of k x); is_left_def k (later_of x) end

let rec (watersheds_put @ total) (k : question) (x : {x : left | is_left k x}) (y : {y : Pattern_spec.pattern list | is_table_here k.l (patterns_at k.l) y && how_many_patterns y = number_at k.l 10Z}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (watersheds_answers k.unknown y (figures_left k x) r) (watershed_items k.l x.w_ items)} =
  let l = k.l in let w = x.w_ in left_step k x; watersheds_answers_def k.unknown y (figures_left k x) r; watershed_items_def l w items;
  if number_at l 2Z < w then () else begin
    watersheds_put k (later_of x) y r items; patterns_put k (here_of k x) (patterns_at l) y 0Z 0Z (watersheds_answers k.unknown y (figures_left k (later_of x)) r) (watershed_items l (w + 1Z) items) end
[@@decreases if number_at k.l 2Z < x.w_ then 0Z else number_at k.l 2Z - x.w_ + 1Z]
let rec (places_are @ total) (k : question) (x : {x : left | is_left k x}) (p : t) (y : {y : Pattern_spec.pattern | is_pattern_here k.l p y}) :
    {u : unit | let e = figures_left k x in let n = holds_in k.unknown y e in n = places_held k.l p x.w_ && 0Z <= n && (0Z < n) === held_somewhere k.l p x.w_ && unknown_in k.unknown y e = places_unclear k.l p x.w_} =
  let l = k.l in let w = x.w_ in left_step k x; let e = figures_left k x in holds_in_def k.unknown y e; unknown_in_def k.unknown y e; places_held_def l p w; places_unclear_def l p w; held_somewhere_def l p w;
  if number_at l 2Z < w then () else begin
    places_are k (later_of x) p y; let h = here_of k x in pattern_is k h p y; let s = pattern_in k.unknown y (entries_of k h) in let b = holds_at l w p in flag_def b; one_if_def (s.why = 0Z && num s = 1Z); one_if_def (s.why <> 0Z); flag_def (unclear_in l w p <> 0Z); holds_at_def l w p end
[@@decreases if number_at k.l 2Z < x.w_ then 0Z else number_at k.l 2Z - x.w_ + 1Z]
let rec (tehsil_put @ total) (k : question) (x : {x : left | is_left k x && x.w_ = 1Z}) (p : t) (y : {y : Pattern_spec.pattern list | is_table_here k.l p y}) : {u : unit | is_written (tehsil k.unknown y (figures_left k x)) (tehsil_items k.l p (how_many_patterns y))} =
  let l = k.l in let e = figures_left k x in let n = how_many_patterns y in next_pattern l p y; tehsil_def k.unknown y e; tehsil_items_def l p n; how_many_patterns_def y;
  match y with
  | [] -> is_written_def [] []
  | z :: more ->
    tehsil_put k x (pattern_end l p) more; places_are k x p z; let r = tehsil k.unknown more e in let items = tehsil_items l (pattern_end l p) (n - 1Z) in let m = holds_in k.unknown z e in one_if_def (0Z < m); let b = held_somewhere l p 1Z in flag_def b;
    number_put (flag b) r items; number_put (places_unclear l p 1Z) (Some (flag b) :: r) (Number (flag b) :: items); number_put m (Some (places_unclear l p 1Z) :: Some (flag b) :: r) (Number (places_unclear l p 1Z) :: Number (flag b) :: items)

(* {1 The whole answer} *)

let (header @ total) (l : word list) (rest : {r : word list | r === rest_at l 3Z && 3Z <= amount l}) :
    {u : unit | match rest with
      | unknown :: unrated :: crit :: Word (Some c) :: Word (Some n) :: Word (Some v) :: Word (Some f) :: Word (Some p) :: more ->
        unknown === word_at l 3Z && unrated === word_at l 4Z && crit === word_at l 5Z && c = number_at l 6Z && n = number_at l 7Z && v = number_at l 8Z && f = number_at l 9Z && p = number_at l 10Z && more === rest_at l 11Z && 11Z <= amount l
        && is_number l 6Z && is_number l 7Z && is_number l 8Z && is_number l 9Z && is_number l 10Z
      | _ -> not (is_number l 6Z && is_number l 7Z && is_number l 8Z && is_number l 9Z && is_number l 10Z)} =
  step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z; step l 10Z; word_is l 6Z; word_is l 7Z; word_is l 8Z; word_is l 9Z; word_is l 10Z
let rec (columns_ahead @ total) (l : {l : word list | 0Z <= number_at l 2Z}) (p : t) (n : {n : t | columns_stand l p n}) : {u : unit | p <= columns_end l p n} =
  columns_stand_def l p n; columns_end_def l p n; is_length_def l p; column_end_def l p; if n <= 0Z then () else begin not_less (number_at l p) (number_at l 2Z); columns_ahead l (column_end l p) (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (names_ahead @ total) (l : word list) (p : t) (n : {n : t | names_fit l p n}) : {u : unit | p <= names_end l p n} =
  names_fit_def l p n; names_end_def l p n; is_name_def l p; name_end_def l p; if n <= 0Z then () else names_ahead l (name_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (lists_ahead @ total) (l : word list) (p : t) (n : {n : t | lists_stand l p n}) : {u : unit | p <= lists_end l p n} =
  lists_stand_def l p n; lists_end_def l p n; is_length_def l (p + 1Z); list_end_def l p; if n <= 0Z then () else lists_ahead l (list_end l p) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (places_ahead @ total) (l : {l : word list | 0Z <= number_at l 2Z && parts_stand l}) : {u : unit | 11Z <= names_at l && 0Z <= lists_at l && 0Z <= layers_at l} =
  parts_stand_def l; names_at_def l; lists_at_def l; layers_at_def l; columns_ahead l 11Z (number_at l 6Z); names_ahead l (names_at l) (all_names_there l); if number_at l (lists_at l) = 0Z then () else lists_ahead l (lists_at l + 2Z) (number_at l (lists_at l + 1Z))

let (figures_shown @ total) (l : {l : word list | 0Z <= number_at l 2Z && parts_stand l && not (engine_argument l) && not (engine_size l) && not (engine_range l)}) (q : {q : engine | is_read_as l q}) :
    {u : unit | is_written (engine_answer (number (word_at l 3Z)) q.table (engine_figures (number_at l 2Z) (number (word_at l 4Z)) (number (word_at l 5Z)) q)) (engine_items l)} =
  let w = number_at l 2Z in arguments_are l q; sizes_are l q; ranges_are l q; places_ahead l; parts_stand_def l; engine_argument_def l; engine_size_def l; engine_range_def l; is_read_as_def l q; argument_is l 3Z 0Z 1Z; argument_is l 4Z 0Z 1Z; argument_is l 5Z 0Z 1_000_000_000Z;
  let unknown = number_at l 3Z in let k = { l; lists = q.lists_; wanted = q.wanted_; q = { unrated = number_at l 4Z; crit = number_at l 5Z; values = q.values_ }; unknown } in is_question_def k; engine_figures_def w (number_at l 4Z) (number_at l 5Z) q;
  let x = { w_ = 1Z; columns = q.columns_; names = q.names_ } in (if w = 0Z then () else begin all_names_there_def l; named_first l (names_at l) q.names_ end); is_left_def k x;
  table_right l (patterns_at l) q.table; is_table_here_def l (patterns_at l) q.table; let e = figures_left k x in engine_answer_def unknown q.table e; engine_items_def l;
  tehsil_put k x (patterns_at l) q.table; watersheds_put k x q.table (tehsil unknown q.table e) (tehsil_items l (patterns_at l) (number_at l 10Z))

let (engine_told @ total) (l : {l : word list | 2Z <= amount l}) : {u : unit | Rule_plain.engine_right l (engine_reply l)} =
  let a = engine_reply l in engine_reply_def l; Rule_plain.engine_right_def l a; answer_is a; word_is l 2Z; argument_is l 2Z 0Z 100_000Z; amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z;
  settled_def (can_be_read l) (engine_argument l) (engine_size l) (engine_range l) (engine_says l a) a; can_be_read_def l;
  if bad_argument l 2Z 0Z 100_000Z then () else begin
    bad_argument_def l 2Z 0Z 100_000Z; outside_def 0Z (number_at l 2Z) 100_000Z; let rest = rest_at l 3Z in odd_is l 3Z; header l rest; parts_stand_def l; is_length_def l 6Z; is_length_def l 7Z; is_length_def l 8Z; is_length_def l 9Z; is_length_def l 10Z; lengths_right_def l;
    if some_strange l 3Z || not (lengths_right l) then ()
    else begin
      engine_read l; counts_in_def l;
      match engine_of (number_at l 2Z) (counts_in l) (rest_at l 11Z) with
      | None -> ()
      | Some q ->
        arguments_are l q; if engine_argument l then () else begin sizes_are l q; if engine_size l then () else begin ranges_are l q; if engine_range l then () else begin
          figures_shown l q; engine_says_def l a; size_def a; size_up (tail a 1Z); tail_step a 0Z; written_shows a 1Z (engine_items l) end end end end end
