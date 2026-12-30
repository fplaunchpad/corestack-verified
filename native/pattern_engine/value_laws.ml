(* Laws for a reader about the figures of a watershed, in the words of figure_plain.ml: which villages of its list make a condition hold, and what a year adds. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Figure_plain
open Figure_laws

(* {1 The amount of a village} *)

let rec (lines_are @ total) (k : t) (l : {l : value_line list | no_odd l}) (v : word) :
    {u : unit | (amounts_at k l === []) === not (has_line k l) && (match v with Word (Some v) -> all_same_words (Word (Some v)) (amounts_at k l) === each_line k v l | _ -> true)} =
  no_odd_def l; amounts_at_def k l; has_line_def k l; all_same_words_def v (amounts_at k l);
  (match v with Word (Some v) -> each_line_def k v l | _ -> ());
  match l with
  | [] -> ()
  | x :: more -> lines_are k more v; is_key_def k x.village; is_for_def k x.village; same_word_def v x.amount; (match v with Word (Some v) -> is_the_number_def v x.amount | _ -> ()); all_same_words_def v (x.amount :: amounts_at k more)
(* A village has the amount [v] exactly when the layer has a line for it, and each of its lines has [v]. *)
let rec (none_of_odd @ total) (k : t) (l : {l : value_line list | no_odd l}) : {u : unit | match amounts_at k l with Odd :: _ -> false | _ -> true} = no_odd_def l; amounts_at_def k l; match l with [] -> () | _ :: more -> none_of_odd k more
let (amount_told @ total) (l : {l : value_line list | no_odd l}) (k : t) (v : t) : {u : unit | (amount_of (Layer l) k === known v) === (has_line k l && each_line k v l)} =
  amount_of_def (Layer l) k; lines_are k l (Word (Some v)); known_def v; missing_def 2Z; missing_def 3Z; missing_def 4Z; let a = amounts_at k l in all_same_words_def (Word (Some v)) a;
  match a with [] -> () | w :: rest -> same_word_def (Word (Some v)) w; number_def w; known_def (number w);
    (match w with Word (Some u) -> if u = v then () else () | Word None -> () | Odd -> none_of_odd k l)

(* {1 The villages of a watershed} *)

let[@def] rec seen_meets (values : values) (c : condition) (l : t list) : bool = match l with [] -> false | v :: more -> amount_meets values c v || seen_meets values c more
let[@def] rec seen_silent (values : values) (l : t list) : bool = match l with [] -> false | v :: more -> (amount_of values v).why <> 0Z || seen_silent values more
let rec (seen_holds @ total) (values : values) (c : condition) (v : t) (l : {l : t list | seen_in v l}) : {u : unit | (not (amount_meets values c v) || seen_meets values c l) && ((amount_of values v).why = 0Z || seen_silent values l)} =
  seen_in_def v l; seen_meets_def values c l; seen_silent_def values l; match l with [] -> () | w :: more -> if v = w then () else seen_holds values c v more
let rec (villages_are @ total) (values : values) (c : condition) (seen : t list) (l : word list) :
    {u : unit | let e = amounts_of values (different seen l) in (one_meets c e || seen_meets values c seen) === (one_village_meets values c l || seen_meets values c seen) && (one_silent e || seen_silent values seen) === (one_village_silent values l || seen_silent values seen)} =
  let d = different seen l in different_def seen l; amounts_of_def values d; one_meets_def c (amounts_of values d); one_silent_def (amounts_of values d); one_village_meets_def values c l; one_village_silent_def values l;
  match l with
  | [] -> ()
  | w :: more ->
    let v = number w in number_def w; village_meets_def values c w; village_silent_def values w;
    if v < 1Z then villages_are values c seen more
    else if seen_in v seen then begin seen_holds values c v seen; villages_are values c seen more end
    else begin
      villages_are values c (v :: seen) more; seen_meets_def values c (v :: seen); seen_silent_def values (v :: seen); let a = amount_of values v in let e = exactly a in exactly_def a; as_value_def e; value_meets_def c (as_value e); no_value_def (as_value e); amount_meets_def values c v end
(* A condition on villages holds exactly when one village of the list has a known amount that meets it, wherever it stands and however often. It is undecided when none has
   and the amount of one is not known. So one is enough, and an entry that is no village counts for nothing. *)
let (villages_told @ total) (values : values) (c : condition) (l : word list) :
    {u : unit | match village_figure values (Listed l) with Any e -> one_meets c e === one_village_meets values c l && one_silent e === one_village_silent values l && are_whole e | _ -> false} =
  village_figure_def values (Listed l); villages_are values c [] l; seen_meets_def values c []; seen_silent_def values []; amounts_whole values (different [] l)
(* One more village, at any place, never undoes a condition that holds. *)
let rec (village_put @ total) (values : values) (c : condition) (front : word list) (w : word) (back : word list) :
    {u : unit | let l = behind front back in let more = behind front (w :: back) in
      one_village_meets values c more === (one_village_meets values c l || village_meets values c w) && one_village_silent values more === (one_village_silent values l || village_silent values w)} =
  behind_def front back; behind_def front (w :: back); let l = behind front back in let more = behind front (w :: back) in one_village_meets_def values c l; one_village_meets_def values c more; one_village_silent_def values l; one_village_silent_def values more;
  match front with [] -> () | _ :: f -> village_put values c f w back
let rec (among_told @ total) (values : values) (c : condition) (v : {v : t | 1Z <= v}) (l : {l : word list | is_among v l}) :
    {u : unit | (not (village_meets values c (Word (Some v))) || one_village_meets values c l) && (not (village_silent values (Word (Some v))) || one_village_silent values l)} =
  is_among_def v l; one_village_meets_def values c l; one_village_silent_def values l; match l with [] -> () | w :: more -> is_for_def v w; village_meets_def values c w; village_silent_def values w; if is_for v w then () else among_told values c v more
(* A village that is in the list, a number below 1 and the mark change nothing. *)
let (village_again @ total) (values : values) (c : condition) (front : word list) (w : word) (back : {b : word list | match w with Word (Some v) -> v < 1Z || is_among v (behind front b) | _ -> true}) :
    {u : unit | let l = behind front back in let more = behind front (w :: back) in one_village_meets values c more === one_village_meets values c l && one_village_silent values more === one_village_silent values l} =
  village_put values c front w back; village_meets_def values c w; village_silent_def values w; match w with Word (Some v) -> if v < 1Z then () else among_told values c v (behind front back) | _ -> ()

(* {1 Means and totals} *)

let rec (cells_up @ total) (l : cell list) : {u : unit | 0Z <= known_cells l && known_cells l <= many l && 0Z <= many l && (known_cells l = many l) === (first_missing l = 0Z)} =
  known_cells_def l; many_def l; first_missing_def l; match l with [] -> () | c :: more -> cells_up more; is_known_def c; if_so_def (is_known c)
let rec (sums_told @ total) (l : cell list) : {u : unit | let e = single l in used_pairs e = known_cells l && product_sum e = known_sum l && y_sum e = known_cells l && first_gap_of e = first_missing l && (e === []) === (l === [])} =
  let e = single l in single_def l; used_pairs_def e; product_sum_def e; y_sum_def e; first_gap_of_def e; known_cells_def l; known_sum_def l; first_missing_def l;
  match l with [] -> () | c :: more -> sums_told more; gap_of_def { x = c; y = known 1Z }; known_def 1Z; num_def (known 1Z); is_known_def c; if_so_def (is_known c); one_if_def (is_known c)
let (gaps_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (l : cell list) : {u : unit | (why_pairs gaps (single l) = 0Z) === is_given gaps (known_cells l) (many l)} =
  let e = single l in sums_told l; cells_up l; why_pairs_def gaps e; is_given_def gaps (known_cells l) (many l); many_def l; known_cells_def l; single_def l; match l with [] -> () | c :: more -> cells_up more; if_so_def (is_known c)
(* A mean is there when a cell at least is known, with [strict] when all are. It is then the sum of the known ones by their number, however few these are. *)
let (mean_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (l : cell list) : {u : unit | let e = mean_of gaps (single l) in (e.lack = 0Z) === is_given gaps (known_cells l) (many l) && e.top = known_sum l && e.under = known_cells l} =
  let e = single l in sums_told l; gaps_told gaps l; mean_of_def gaps e; answered_def (why_pairs gaps e) (0Z < y_sum e) (product_sum e) (y_sum e); is_given_def gaps (known_cells l) (many l)
let (sum_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (l : cell list) : {u : unit | let e = total_of gaps (single l) in (e.lack = 0Z) === is_given gaps (known_cells l) (many l) && e.top = known_sum l && e.under = 1Z} =
  let e = single l in sums_told l; gaps_told gaps l; total_of_def gaps e; answered_def (why_pairs gaps e) true (product_sum e) 1Z
let rec (before_told @ total) (a : cell list) (b : cell list) : {u : unit | let l = before a b in known_cells l = known_cells a + known_cells b && known_sum l = known_sum a + known_sum b && many l = many a + many b} =
  let l = before a b in before_def a b; known_cells_def l; known_cells_def a; known_sum_def l; known_sum_def a; many_def l; many_def a; match a with [] -> () | _ :: more -> before_told more b
let rec (joined_told @ total) (l : cell list list) : {u : unit | let a = joined l in known_cells a = all_known_cells l && known_sum a = all_known_sum l && many a = all_cells l} =
  joined_def l; all_known_cells_def l; all_known_sum_def l; all_cells_def l; known_cells_def []; known_sum_def []; many_def ([] : cell list); match l with [] -> () | r :: more -> joined_told more; before_told r (joined more)
(* A total is there on the same terms, over the cells of all its columns together. *)
let (total_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (l : cell list list) :
    {u : unit | let e = total_of gaps (single (joined l)) in (e.lack = 0Z) === is_given gaps (all_known_cells l) (all_cells l) && e.top = all_known_sum l && e.under = 1Z} = joined_told l; sum_told gaps (joined l)
(* One more year, at any place, adds its own value when it is known, and else only one cell that is not. *)
let rec (year_put @ total) (front : cell list) (c : cell) (back : cell list) :
    {u : unit | let l = behind front back in let more = behind front (c :: back) in known_cells more = known_cells l + if_so (is_known c) && known_sum more = known_sum l + (if is_known c then num c else 0Z) && many more = many l + 1Z} =
  behind_def front back; behind_def front (c :: back); let l = behind front back in let more = behind front (c :: back) in known_cells_def l; known_cells_def more; known_sum_def l; known_sum_def more; many_def l; many_def more; match front with [] -> () | _ :: f -> year_put f c back
let rec (values_told @ total) (l : cell list) : {u : unit | length (values (single l)) = known_cells l} =
  let e = single l in single_def l; values_def e; length_def (values e); known_cells_def l; match l with [] -> () | c :: more -> values_told more; gap_of_def { x = c; y = known 1Z }; known_def 1Z; is_known_def c; if_so_def (is_known c)
(* A trend is there when five years at least are known, with [strict] when all are too. *)
let (trend_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (crit : t) (l : cell list) : {u : unit | ((trend_of 1Z gaps crit (single l)).lack = 0Z) === (is_given gaps (known_cells l) (many l) && 5Z <= known_cells l)} =
  let e = single l in values_told l; gaps_told gaps l; trend_of_def 1Z gaps crit e; let v = values e in answered_def (why_pairs gaps e) (5Z <= length v) (trend_sign crit v) 1Z
let (turned @ total) (x : t) (y : t) (a : t) (b : t) (d : t) (u : t) : {r : unit | a * (y * d) + b * (x * d + y * u) = x * (b * d) + y * (a * d + b * u) && b * (y * d) = y * (b * d)} = ()
let (turned_ @ total) (x : t) (y : t) (a : t) (b : t) (d : t) (u : t) (d' : t) (u' : t) (e : t) (w : {w : t | d' = y * d && u' = x * d + y * u && e = b * d && w = a * d + b * u}) : {r : unit | a * d' + b * u' = x * e + y * w} =
  turned x y a b d u; let _ : {r : unit | a * d' = a * (y * d)} = () in let _ : {r : unit | b * u' = b * (x * d + y * u)} = () in let _ : {r : unit | x * e = x * (b * d)} = () in ()
let (swapped @ total) (a : t) (b : t) (d : t) : {r : unit | a * (b * d) = b * (a * d)} = ()
(* One more year of a share, at any place, adds its own quotient to the sum of the quotients and 1 to their number when both cells are known and the second is above 0. *)
let rec (year_beside @ total) (a : cell list) (b : {b : cell list | many a = many b}) (x : cell) (y : cell) (c : cell list) (d : cell list) :
    {u : unit | let l = behind a c in let m = behind b d in let p = behind a (x :: c) in let q = behind b (y :: d) in
      quotients_many p q = quotients_many l m + if_so (is_divided x y) && known_beside p q = known_beside l m + if_so (is_known x && is_known y) && quotients_down p q = (if is_divided x y then num y else 1Z) * quotients_down l m} =
  let l = behind a c in let m = behind b d in let p = behind a (x :: c) in let q = behind b (y :: d) in behind_def a c; behind_def b d; behind_def a (x :: c); behind_def b (y :: d); many_def a; many_def b;
  quotients_many_def l m; quotients_many_def p q; known_beside_def l m; known_beside_def p q; quotients_down_def l m; quotients_down_def p q;
  match a, b with
  | [], [] -> ()
  | g :: a, h :: b -> year_beside a b x y c d; let own = if is_divided x y then num y else 1Z in let one = if is_divided g h then num h else 1Z in let down = quotients_down (behind a c) (behind b d) in swapped one own down
  | [], _ :: b -> cells_up b | _ :: a, [] -> cells_up a
let rec (quotient_put @ total) (a : cell list) (b : {b : cell list | many a = many b}) (x : cell) (y : cell) (c : cell list) (d : cell list) :
    {u : unit | let l = behind a c in let m = behind b d in let p = behind a (x :: c) in let q = behind b (y :: d) in quotients_up p q = (if is_divided x y then num x * quotients_down l m + num y * quotients_up l m else quotients_up l m)} =
  let l = behind a c in let m = behind b d in let p = behind a (x :: c) in let q = behind b (y :: d) in behind_def a c; behind_def b d; behind_def a (x :: c); behind_def b (y :: d); many_def a; many_def b;
  quotients_down_def l m; quotients_up_def l m; quotients_up_def p q;
  match a, b with
  | [], [] -> ()
  | g :: a, h :: b ->
    quotient_put a b x y c d; year_beside a b x y c d; let down = quotients_down (behind a c) (behind b d) in let up = quotients_up (behind a c) (behind b d) in
    if is_divided g h then (if is_divided x y then
        turned_ (num x) (num y) (num g) (num h) down up (quotients_down (behind a (x :: c)) (behind b (y :: d))) (quotients_up (behind a (x :: c)) (behind b (y :: d))) (quotients_down l m) (quotients_up l m) else ()) else ()
  | [], _ :: b -> cells_up b | _ :: a, [] -> cells_up a

(* {1 Years in which several columns reach a limit} *)

let rec (one_year_is @ total) (n : {n : t | 1Z <= n}) (l : {l : cell list list | each_has n l}) :
    {u : unit | let y = one_year l in (first_missing y = 0Z) === year_known 1Z l && (not (year_known 1Z l) || known_sum y = year_amount 1Z l) && (y === []) === (l === []) && each_has (n - 1Z) (later_years l) && (later_years l === []) === (l === [])} =
  let y = one_year l in one_year_def l; later_years_def l; each_has_def n l; each_has_def (n - 1Z) (later_years l); first_missing_def y; known_sum_def y; year_known_def 1Z l; year_amount_def 1Z l;
  match l with [] -> () | r :: more -> one_year_is n more; many_def r; cell_number_def 1Z r; is_known_def (cell_number 1Z r)
let rec (later_is @ total) (n : {n : t | 1Z <= n}) (j : {j : t | 1Z <= j}) (l : {l : cell list list | each_has n l}) : {u : unit | year_known j (later_years l) === year_known (j + 1Z) l && year_amount j (later_years l) = year_amount (j + 1Z) l} =
  later_years_def l; each_has_def n l; year_known_def j (later_years l); year_known_def (j + 1Z) l; year_amount_def j (later_years l); year_amount_def (j + 1Z) l; match l with [] -> () | r :: more -> later_is n j more; many_def r; cell_number_def (j + 1Z) r
let rec (later_counts @ total) (limit : t) (n : {n : t | 1Z <= n}) (j : {j : t | 0Z <= j}) (l : {l : cell list list | each_has n l}) :
    {u : unit | known_years l (j + 1Z) = known_years (later_years l) j + if_so (year_known 1Z l) && years_at_least limit l (j + 1Z) = years_at_least limit (later_years l) j + if_so (year_known 1Z l && limit <= year_amount 1Z l)} =
  let m = later_years l in known_years_def l (j + 1Z); known_years_def m j; years_at_least_def limit l (j + 1Z); years_at_least_def limit m j; known_years_def l 0Z; years_at_least_def limit l 0Z; if j = 0Z then () else begin later_is n j l; later_counts limit n (j - 1Z) l end
[@@decreases if j <= 0Z then 0Z else j]
let rec (tests_told @ total) (limit : t) (n : {n : t | 0Z <= n}) (l : {l : cell list list | each_has n l && not (l === [])}) :
    {u : unit | let y = year_tests limit n l in known_cells y = known_years l n && known_sum y = years_at_least limit l n && many y = n} =
  let y = year_tests limit n l in year_tests_def limit n l; known_cells_def y; known_sum_def y; many_def y; known_years_def l n; years_at_least_def limit l n;
  if n <= 0Z then () else begin
    one_year_is n l; later_counts limit n (n - 1Z) l; tests_told limit (n - 1Z) (later_years l); let a = one_year l in sums_told a; cells_up a; many_def a; known_cells_def a; let e = single a in let t = total_of 0Z e in total_of_def 0Z e; why_pairs_def 0Z e; answered_def (why_pairs 0Z e) true (product_sum e) 1Z;
    as_cell_def t; over_def t.lack t.top; missing_def t.lack; known_def t.top; let s = as_cell t in num_def s; let b = limit <= num s in let c = over s.why (one_if b) in over_def s.why (one_if b); missing_def s.why; known_def (one_if b); num_def c; is_known_def c; one_if_def b; if_so_def (is_known c);
    if_so_def (year_known 1Z l && limit <= year_amount 1Z l); if_so_def (year_known 1Z l) end
[@@decreases if n <= 0Z then 0Z else n]
(* The number of years is there when the sum of one year at least is known, with [strict] when that of each is. It counts the years whose known sum reaches the limit. *)
let (years_told @ total) (gaps : {g : t | 0Z <= g && g <= 1Z}) (limit : t) (n : {n : t | 0Z <= n}) (l : {l : cell list list | each_has n l && not (l === [])}) :
    {u : unit | let e = total_of gaps (single (year_tests limit n l)) in (e.lack = 0Z) === is_given gaps (known_years l n) n && e.top = years_at_least limit l n && e.under = 1Z} = tests_told limit n l; sum_told gaps (year_tests limit n l)
let rec (cell_behind @ total) (r : cell list) (x : cell) (j : {j : t | 1Z <= j && j <= many r + 1Z}) : {u : unit | cell_number j (behind r [ x ]) === (if j = many r + 1Z then x else cell_number j r) && many (behind r [ x ]) = many r + 1Z} =
  let l = behind r [ x ] in behind_def r [ x ]; many_def r; many_def l; many_def ([] : cell list); cell_number_def j l; cell_number_def j r;
  match r with [] -> many_def [ x ] | _ :: more -> cells_up more; if j = 1Z then cell_behind more x 1Z else cell_behind more x (j - 1Z)
let rec (rows_up @ total) (l : cell list list) : {u : unit | 0Z <= many l} = many_def l; match l with [] -> () | _ :: r -> rows_up r
let rec (year_behind @ total) (n : {n : t | 0Z <= n}) (l : {l : cell list list | each_has n l}) (c : {c : cell list | many c = many l}) (j : {j : t | 1Z <= j && j <= n + 1Z}) :
    {u : unit | let m = one_year_more l c in each_has (n + 1Z) m && year_known j m === (if j = n + 1Z then all_are_known c else year_known j l) && year_amount j m = (if j = n + 1Z then amount_together c else year_amount j l)} =
  let m = one_year_more l c in one_year_more_def l c; each_has_def n l; each_has_def (n + 1Z) m; year_known_def j m; year_known_def j l; year_amount_def j m; year_amount_def j l; all_are_known_def c; amount_together_def c; many_def l; many_def c;
  match l, c with r :: more, x :: later -> cell_behind r x j; year_behind n more later j | [], x :: later -> cells_up later | _ :: more, [] -> rows_up more | [], [] -> ()
let rec (years_behind @ total) (limit : t) (n : {n : t | 0Z <= n}) (l : {l : cell list list | each_has n l}) (c : {c : cell list | many c = many l}) (j : {j : t | j <= n}) : {u : unit | let m = one_year_more l c in known_years m j = known_years l j && years_at_least limit m j = years_at_least limit l j} =
  let m = one_year_more l c in known_years_def m j; known_years_def l j; years_at_least_def limit m j; years_at_least_def limit l j; if j <= 0Z then () else begin year_behind n l c j; years_behind limit n l c (j - 1Z) end
[@@decreases if j <= 0Z then 0Z else j]
(* One more year adds 1 when all its cells are known and reach the limit together, and leaves the count of the others as it is. *)
let (one_year_adds @ total) (limit : t) (n : {n : t | 0Z <= n}) (l : {l : cell list list | each_has n l}) (c : {c : cell list | many c = many l}) :
    {u : unit | let m = one_year_more l c in each_has (n + 1Z) m && known_years m (n + 1Z) = known_years l n + if_so (all_are_known c) && years_at_least limit m (n + 1Z) = years_at_least limit l n + if_so (all_are_known c && limit <= amount_together c)} =
  let m = one_year_more l c in years_behind limit n l c n; year_behind n l c (n + 1Z); known_years_def m (n + 1Z); years_at_least_def limit m (n + 1Z)

(* {1 Lines and names} *)

(* A line is there for a value, for two that differ and for a blank. It is not for no line. For the others it is not known. *)
let (there_told @ total) (c : cell) : {u : unit | let e = exactly (is_there c) in e.lack = (if c.why = 1Z || c.why = 5Z || c.why < 0Z || 5Z < c.why then c.why else 0Z) && (e.lack <> 0Z || (e.top = (if c.why = 2Z then 0Z else 1Z) && e.under = 1Z))} =
  is_there_def c; exactly_def (is_there c); known_def 1Z; known_def 0Z; missing_def c.why; num_def (is_there c)
(* With `blank`, which is [unrated] = 1, a text with the code 4, not assessed, gives the same figure as a blank name. *)
let (unrated_is_blank @ total) (q : {q : given | q.unrated = 1Z}) (f : {f : wanted | number f.kind = 7Z && number f.extra = 1Z}) (own : own) (other : own) :
    {u : unit | not (Names_spec.code_of 1Z (name_at own.names (first_of f.columns)) === known 4Z && Names_spec.code_of 1Z (name_at other.names (first_of f.columns)) === missing 4Z) || figure_of q own f === figure_of q other f} =
  figure_of_def q own f; figure_of_def q other f; single_figure_def q own f; single_figure_def q other f; let i = first_of f.columns in rated_def 1Z 1Z (Names_spec.code_of 1Z (name_at own.names i)); rated_def 1Z 1Z (Names_spec.code_of 1Z (name_at other.names i)); known_def 4Z; missing_def 4Z; num_def (known 4Z)
let[@def] rec as_words (l : t list) : word list = match l with [] -> [] | v :: more -> Word (Some v) :: as_words more
let rec (same_itself @ total) (l : t list) : {u : unit | Names_spec.same_letters l l} = Names_spec.same_letters_def l l; match l with [] -> () | _ :: more -> same_itself more
(* Behind a letter, letters without a space are written with small ones. *)
let[@def] rec small (l : t list) : t list = match l with [] -> [] | v :: more -> Names_spec.folded v :: small more
let[@def] rec no_space (l : t list) : bool = match l with [] -> true | v :: more -> Names_spec.folded v <> 32Z && no_space more
let rec (letters_go_on @ total) (l : {l : t list | no_space l}) : {u : unit | Names_spec.tidy 1Z (as_words l) === small l} =
  as_words_def l; no_space_def l; small_def l; Names_spec.tidy_def 1Z (as_words l); match l with [] -> () | v :: more -> number_def (Word (Some v)); letters_go_on more
(* The text of the state for an area that was not assessed, Not Accessed, has the code 4, and a blank text has the reason 4. *)
let[@def] not_accessed (u : unit) : t list = [ 78Z; 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]
let (not_accessed_is @ total) (u : unit) : {u : unit | Names_spec.code_of 1Z (Names_spec.Text (as_words (not_accessed ()))) === known 4Z && Names_spec.code_of 1Z (Names_spec.Text []) === missing 4Z} =
  not_accessed_def (); let end_ = [ 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] in
  as_words_def [ 78Z; 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.tidy_def 0Z (as_words [ 78Z; 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); number_def (Word (Some 78Z)); Names_spec.folded_def 78Z;
  as_words_def [ 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.tidy_def 1Z (as_words [ 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); number_def (Word (Some 111Z)); Names_spec.folded_def 111Z;
  as_words_def [ 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.tidy_def 1Z (as_words [ 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); number_def (Word (Some 116Z)); Names_spec.folded_def 116Z;
  as_words_def [ 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.tidy_def 1Z (as_words [ 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); number_def (Word (Some 32Z)); Names_spec.folded_def 32Z;
  as_words_def [ 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.tidy_def 2Z (as_words [ 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); number_def (Word (Some 65Z)); Names_spec.folded_def 65Z;
  no_space_def [ 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; small_def [ 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.folded_def 99Z; no_space_def [ 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; small_def [ 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.folded_def 99Z; no_space_def [ 101Z; 115Z; 115Z; 101Z; 100Z ]; small_def [ 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.folded_def 101Z; no_space_def [ 115Z; 115Z; 101Z; 100Z ]; small_def [ 115Z; 115Z; 101Z; 100Z ]; Names_spec.folded_def 115Z; no_space_def [ 115Z; 101Z; 100Z ]; small_def [ 115Z; 101Z; 100Z ]; Names_spec.folded_def 115Z; no_space_def [ 101Z; 100Z ]; small_def [ 101Z; 100Z ]; Names_spec.folded_def 101Z; no_space_def [ 100Z ]; small_def [ 100Z ]; Names_spec.folded_def 100Z; no_space_def []; small_def []; letters_go_on end_;
  let text = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] in
  Names_spec.code_of_def 1Z (Names_spec.Text (as_words (not_accessed ()))); Names_spec.classes_def (); Names_spec.no_data_def (); Names_spec.same_letters_def text [];
  Names_spec.same_letters_def [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ]; Names_spec.same_letters_def [ 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ]; Names_spec.same_letters_def [ 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 32Z; 100Z; 97Z; 116Z; 97Z ]; 
  Names_spec.same_letters_def [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 115Z; 97Z; 102Z; 101Z ]; Names_spec.same_letters_def [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; Names_spec.same_letters_def [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; Names_spec.same_letters_def [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ]; Names_spec.same_letters_def [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.same_letters_def [ 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.same_letters_def [ 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.same_letters_def [ 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.same_letters_def [ 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; Names_spec.same_letters_def [ 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] [ 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; same_itself text;
  Names_spec.looked_up_def text [ { Names_spec.letters = [ 115Z; 97Z; 102Z; 101Z ]; code = 0Z }; { Names_spec.letters = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 1Z }; { Names_spec.letters = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 2Z }; { Names_spec.letters = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ]; code = 3Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ];
  Names_spec.looked_up_def text [ { Names_spec.letters = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 1Z }; { Names_spec.letters = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 2Z }; { Names_spec.letters = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ]; code = 3Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ];
  Names_spec.looked_up_def text [ { Names_spec.letters = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ]; code = 2Z }; { Names_spec.letters = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ]; code = 3Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ];
  Names_spec.looked_up_def text [ { Names_spec.letters = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ]; code = 3Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ];
  Names_spec.looked_up_def text [ { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z }; { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ];
  Names_spec.looked_up_def text [ { Names_spec.letters = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; code = 4Z } ];
  Names_spec.code_of_def 1Z (Names_spec.Text []); Names_spec.tidy_def 0Z []; Names_spec.same_letters_def [] []
