"""The mistakes picked for villages. Each is a list of changes: from which depth on it is made, the file below native/villages, the text, the new text.
Depth 1 is the code, 2 adds the definition, 3 adds the second statement and the laws. `once` marks a mistake whose code is the definition itself."""
M = {}

# 1. The first year of the period is another year.
M[1] = [
 (1, 'works.ml', 'else if y < t.a.first_year ||', 'else if y <= t.a.first_year ||'),
 (2, 'figures.ml', 'else if work_year t i < t.a.first_year ||', 'else if work_year t i <= t.a.first_year ||'),
 (3, 'works_meaning.ml', 'y <> -1 && t.a.first_year <= y && y <= t.a.last_year', 'y <> -1 && t.a.first_year < y && y <= t.a.last_year'),
 (3, 'works_meaning.ml', 'if w.w_watershed = region && w.w_year = year && in_column', 'if w.w_watershed = region && in_years t w.w_year && w.w_year = year && in_column'),
 (3, 'works_meaning.ml', 'pair_counts t p && w.w_year = year && in_column', 'pair_counts t p && in_years t w.w_year && w.w_year = year && in_column'),
 (3, 'works_meaning.ml', '((link_region t) s) l = region && w.w_year = year && in_column', '((link_region t) s) l = region && in_years t w.w_year && w.w_year = year && in_column'),
 (3, 'works_meaning.ml', 'here_def t s region year c l; category_def t i;', 'here_def t s region year c l; category_def t i; in_years_def t w.w_year;')]

# 2. The sum of a category goes on by 9 places a year, where the table has 8.
M[2] = [
 (1, 'works.ml', '(s + get cells (8 * i + c)) end', '(s + get cells (9 * i + c)) end'),
 (2, 'results.ml', 'item cells (8 * (n - 1) + c)', 'item cells (9 * (n - 1) + c)'),
 # the bound of the sum needs each place that is read, also those outside the table, which read as 0
 (2, 'works.ml', '(fact : ((j : {j : int | 0 <= j && j < 8 * n}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :\n    {u : unit | 0 <= over_years',
                 '(fact : ((j : {j : int | 0 <= j}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :\n    {u : unit | 0 <= over_years'),
 (2, 'works.ml', 'begin fact (8 * (n - 1) + c); over_years_range', 'begin fact (9 * (n - 1) + c); over_years_range'),
 (2, 'works.ml', 'ghost_ (over_years_range cells c years (fun j -> cell_small j));', 'ghost_ (over_years_range cells c years (fun j -> if j < width then cell_small j else item_def cells j));'),
 (3, 'works_meaning.ml', 'let[@def] of_column :', 'let[@def] mod9 (j : int) = Int.Refined.rem j 9\nlet[@def] of_column :'),
 (3, 'works_meaning.ml', 'fun c j x -> if mod8 j = c then x else 0', 'fun c j x -> if mod9 j = c then x else 0'),
 (3, 'works_meaning.ml', '''    {u : unit | from (of_column c) cells j = (if mod8 j = c then item cells j else 0) + from (of_column c) cells (j + 1)} =
  from_def (of_column c) cells j; Vox_iarray.at_get cells j; item_def cells j; of_column_def c j (Iarray.Refined.get cells j)

let (column @ total) (y : {y : int | 0 <= y && y < 100}) (k : {k : int | 0 <= k && k <= 7}) : {u : unit | mod8 (8 * y + k) = k} = mod8_def (8 * y + k)
''', '''    {u : unit | from (of_column c) cells j = (if mod9 j = c then item cells j else 0) + from (of_column c) cells (j + 1)} =
  from_def (of_column c) cells j; Vox_iarray.at_get cells j; item_def cells j; of_column_def c j (Iarray.Refined.get cells j)

(* Beyond the table there is nothing, and it reads as 0. *)
let (any_cell @ total) (cells : int iarray) (c : int) (j : {j : int | 0 <= j}) :
    {u : unit | from (of_column c) cells j = (if mod9 j = c then item cells j else 0) + from (of_column c) cells (j + 1)} =
  if j < Iarray.length cells then one_cell cells c j else begin from_def (of_column c) cells j; from_def (of_column c) cells (j + 1); item_def cells j end

let (column @ total) (y : {y : int | 0 <= y && y < 100}) (k : {k : int | 0 <= k && k <= 8}) : {u : unit | mod9 (9 * y + k) = k} = mod9_def (9 * y + k)
'''),
 (3, 'works_meaning.ml', '''(y : {y : int | 0 <= y && y < 100 && 8 * y + 8 <= Iarray.length cells}) :
    {u : unit | from (of_column c) cells (8 * y) = item cells (8 * y + c) + from (of_column c) cells (8 * y + 8)} =
  let j = 8 * y in
  one_cell cells c j; one_cell cells c (j + 1); one_cell cells c (j + 2); one_cell cells c (j + 3);
  one_cell cells c (j + 4); one_cell cells c (j + 5); one_cell cells c (j + 6); one_cell cells c (j + 7);
  column y 0; column y 1; column y 2; column y 3; column y 4; column y 5; column y 6; column y 7
''', '''(y : {y : int | 0 <= y && y < 100}) :
    {u : unit | from (of_column c) cells (9 * y) = item cells (9 * y + c) + from (of_column c) cells (9 * y + 9)} =
  let j = 9 * y in
  any_cell cells c j; any_cell cells c (j + 1); any_cell cells c (j + 2); any_cell cells c (j + 3);
  any_cell cells c (j + 4); any_cell cells c (j + 5); any_cell cells c (j + 6); any_cell cells c (j + 7); any_cell cells c (j + 8);
  column y 0; column y 1; column y 2; column y 3; column y 4; column y 5; column y 6; column y 7; column y 8
'''),
 (3, 'works_meaning.ml', '''over_years cells c y + from (of_column c) cells (8 * y) = over_years cells c years} =
  if y = years then from_def (of_column c) cells (8 * y)''', '''over_years cells c y + from (of_column c) cells (9 * y) = over_years cells c years} =
  if y = years then from_def (of_column c) cells (9 * y)'''),
 (3, 'works_meaning.ml', 'Works.over_years_range x.cells c (years t) (fun j -> cell_range t s (i + 1) x.cells j);',
                         'Works.over_years_range x.cells c (years t) (fun j -> if j < 8 * years t then cell_range t s (i + 1) x.cells j else item_def x.cells j);'),
 (3, 'one_outcome.ml', 'over_years_range u.cells c (years t) (fun j -> Works_meaning.cell_range t s (i + 1) u.cells j);', 'over_years_range u.cells c (years t) (fun j -> if j < 8 * years t then Works_meaning.cell_range t s (i + 1) u.cells j else item_def u.cells j);'),
 (3, 'shares_range.ml', """(* The works of one category are among all works. *)
let rec (category_in_all @ total)""", """(* More places have at least as many works. *)
let rec (more_places @ total) (cells : int iarray) (a : {a : int | 0 <= a}) (b : {b : int | a <= b && b <= 800})
    (each : ((j : {j : int | 0 <= j && j < b}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :
    {u : unit | 0 <= added_up cells a && added_up cells a <= added_up cells b && added_up cells b <= 1_000_000 * b} =
  added_up_def cells b; if a = b then (if b = 0 then () else begin each (b - 1); more_places cells (a - 1) (b - 1) (fun j -> each j); added_up_def cells a end) else begin each (b - 1); more_places cells a (b - 1) (fun j -> each j) end
[@@decreases let b : int = b in if 0 < b then b else 0]
let[@def] end_of (c : int) (y : int) (last : int) : int = if y = 0 then 0 else if 9 * y - 8 + c <= last then 9 * y - 8 + c else last
let rec (category_in_front @ total) (cells : int iarray) (c : {c : int | 0 <= c && c <= 7}) (y : {y : int | 0 <= y && y <= 100}) (last : {n : int | 0 <= n && n <= 800 && n = Iarray.length cells})
    (each : ((j : {j : int | 0 <= j && j < last}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :
    {u : unit | 0 <= over_years cells c y && over_years cells c y <= added_up cells (end_of c y last)} =
  over_years_def cells c y; end_of_def c y last; added_up_def cells 0;
  if y = 0 then () else begin
    let j = 9 * (y - 1) + c in let e = end_of c (y - 1) last in end_of_def c (y - 1) last; category_in_front cells c (y - 1) last (fun j -> each j);
    if j < last then begin added_up_def cells (j + 1); each j; more_places cells e j (fun j -> each j) end else begin item_def cells j; Vox_iarray.at_outside cells j; more_places cells e last (fun j -> each j) end end
[@@decreases let y : int = y in y]
(* The works of one category are among all works. *)
let (category_in_all @ total)"""),
 (3, 'shares_range.ml', '0 <= y && y <= 100 && 8 * y <= Iarray.length cells})', '0 <= y && y <= 100 && 8 * y = Iarray.length cells})'),
 (3, 'shares_range.ml', """  over_years_def cells c y; let n = 8 * y in
  added_up_def cells n;
  if y = 0 then () else begin
    added_up_def cells (n - 1); added_up_def cells (n - 2); added_up_def cells (n - 3); added_up_def cells (n - 4);
    added_up_def cells (n - 5); added_up_def cells (n - 6); added_up_def cells (n - 7);
    each (n - 1); each (n - 2); each (n - 3); each (n - 4); each (n - 5); each (n - 6); each (n - 7); each (n - 8);
    category_in_all cells c (y - 1) (fun j -> each j)
  end
[@@decreases let y : int = y in y]
""", """  let n = 8 * y in category_in_front cells c y n (fun j -> each j); end_of_def c y n; more_places cells (end_of c y n) n (fun j -> each j)
""")]

# 3. A missing count of a row adds 0 to the sum of the rows.
M[3] = [
 (1, 'people.ml', 'let v = if l = 0 || 0 < g then -1 else s in', 'let v = if l = 0 then -1 else s in'),
 (2, 'tables.ml', 'if ((row_count t) c) i = -1 then 1 else 0', 'if ((row_count t) c) i = -1 then 0 else 0'),
 # the definition has no gap that counts, so the code asks for them as the definition does
 (2, 'people.ml', 'let v = if l = 0 then -1 else s in', 'let v = if l = 0 || 0 < g then -1 else s in'),
 (3, 'people_meaning.ml', 'if o.r_village = v && in_row c o = -1 then 1 else 0', 'if o.r_village = v && in_row c o = -1 then 0 else 0')]

# 4. A village whose SC are missing takes part all the same.
M[4] = [
 (1, 'carry.ml', '0 <= count_in t r 0 k && 0 <= count_in t r 1 k && 0 <= count_in t r 2 k && 0 <= count_in t r 3 k', '0 <= count_in t r 0 k && 0 <= count_in t r 1 k && 0 <= count_in t r 3 k'),
 (2, 'figures.ml', '0 <= count t 0 village && 0 <= count t 1 village && 0 <= count t 2 village && 0 <= count t 3 village', '0 <= count t 0 village && 0 <= count t 1 village && 0 <= count t 3 village'),
 (3, 'people_meaning.ml', 'f.people <> -1 && f.literate <> -1 && f.sc <> -1 && f.st <> -1', 'f.people <> -1 && f.literate <> -1 && f.st <> -1')]

# 5. The last point cannot be kept by a body.
M[5] = [
 (1, 'water.ml', '''  let n = Iarray.length t.points in let m = Iarray.length t.bodies + 1 in
  let losses = Fill.tabulate (is_loss t) n (fun i ->''', '''  let all = Iarray.length t.points in let m = Iarray.length t.bodies + 1 in
  let n = if all = 0 then 0 else all - 1 in
  let choices = Fill.tabulate (is_choice t) n (fun i -> Keyed.known (is_choice t) choices all i) (Keyed.space room n) in
  let losses = Fill.tabulate (is_loss t) n (fun i ->'''),
 (1, 'water.ml', 'let a = Keyed.known (is_area t) areas n i in\n    let c = Keyed.known (is_choice t) choices n i in', 'let a = Keyed.known (is_area t) areas all i in\n    let c = Keyed.known (is_choice t) choices n i in'),
 (1, 'water.ml', 'Keyed.is_best_def false choices losses places n k l; kept_def t k;', 'Keyed.is_best_def false choices losses places n k l; kept_def t k; Keyed.best_def false (choice t) (loss t) place k (all - 1); Keyed.best_def false (choice t) (loss t) place k n;'),
 (2, 'figures.ml', '(loss t) place body (Iarray.length t.points) + 1', '(loss t) place body (Iarray.length t.points - 1) + 1'),
 (3, 'water_meaning.ml', 'Vox_iarray.at t.points j === Some p && Vox_iarray.at r.points j === Some (i + 1)})', 'Vox_iarray.at t.points j === Some p && Vox_iarray.at r.points j === Some (i + 1) && j < Iarray.length t.points - 1})'),
 (3, 'water_meaning.ml', 'Vox_iarray.at_outside t.points j; let n = Iarray.length t.points in let body = i + 1 in', 'Vox_iarray.at_outside t.points j; let n = Iarray.length t.points - 1 in let body = i + 1 in'),
 (3, 'water_meaning.ml', 'b.point = 0 || (1 <= b.point && Vox_iarray', 'b.point = 0 || (1 <= b.point && b.point < Iarray.length t.points && Vox_iarray'),
 (3, 'water_meaning.ml', 'kept_def t (i + 1); let n = Iarray.length t.points in\n  Keyed.best_range', 'kept_def t (i + 1); let n = if Iarray.length t.points = 0 then 0 else Iarray.length t.points - 1 in\n  Keyed.best_def false (choice t) (loss t) place (i + 1) (Iarray.length t.points - 1); Keyed.best_def false (choice t) (loss t) place (i + 1) n; Keyed.best_range')]

# 6. The works are read one place early: the first number of a work is the last one of the work before it, or the length.
M[6] = [
 (1, 'reading.ml', 'let j = k + 1 + 3 * i in let v = { w_watershed', 'let j = k + 3 * i in let v = { w_watershed'),
 (2, 'format.ml', 'let j : int = k + 1 + 3 * i in o.w_watershed', 'let j : int = k + 3 * i in o.w_watershed'),
 (3, 'format_meaning.ml', '3 -> 3 * line | 4 -> 3 * line | 5', '3 -> 3 * line | 4 -> 3 * line - 1 | 5'),
 (3, 'format_meaning.ml', '| 2 -> 5 * line | 3 | 4 | 9 -> 3 * line | _ -> 2 * line) + column) in', '| 2 -> 5 * line | 3 | 9 -> 3 * line | 4 -> 3 * line - 1 | _ -> 2 * line) + column) in')]

# 7. Every list of pairs has to be in the order of the second and then of the first number. The code runs the definition.
ONCE = {7}
M[7] = [
 (1, 'tables.ml', 'before (pair_one l (i - 1)) (pair_two l (i - 1)) p.one p.two)', 'before (pair_two l (i - 1)) (pair_one l (i - 1)) p.two p.one)'),
 (3, 'bounds.ml', '(i = 0 || pair_one l (i - 1) < pair_one l i || (pair_one l (i - 1) = pair_one l i && pair_two l (i - 1) < pair_two l i))} =\n  pairs_right_def', '(i = 0 || pair_two l (i - 1) < pair_two l i || (pair_two l (i - 1) = pair_two l i && pair_one l (i - 1) < pair_one l i))} =\n  pairs_right_def'),
 (3, 'bounds.ml', 'before_def (pair_one l (i - 1)) (pair_two l (i - 1)) p.one p.two', 'before_def (pair_two l (i - 1)) (pair_one l (i - 1)) p.two p.one'),
 (3, 'status_meaning.ml', 'Some q -> q.one < p.one || (q.one = p.one && q.two < p.two)', 'Some q -> q.two < p.two || (q.two = p.two && q.one < p.one)'),
 (3, 'status_meaning.ml', 'before_def (pair_one l (j - 1)) (pair_two l (j - 1)) p.one p.two', 'before_def (pair_two l (j - 1)) (pair_one l (j - 1)) p.two p.one'),
 (3, 'works_laws.ml', '''&& (i = 0 || pair_one l (i - 1) < pair_one l i || (pair_one l (i - 1) = pair_one l i && pair_two l (i - 1) < pair_two l i))} = Bounds.pair_at''', '''&& (i = 0 || pair_two l (i - 1) < pair_two l i || (pair_two l (i - 1) = pair_two l i && pair_one l (i - 1) < pair_one l i))} = Bounds.pair_at'''),
 (3, 'works_laws.ml', '''    Totals.single true (pair_one l) (pair_two l)''', '''    Totals.single false (pair_one l) (pair_two l)''')]

# 8. Every share is rounded to the nearest number.
M[8] = [
 (1, 'carry.ml', 'Shares.share_of Rounding.Down', 'Shares.share_of Rounding.Nearest'),
 (2, 'figures.ml', 'Shares.is_share Rounding.Down', 'Shares.is_share Rounding.Nearest'),
 (3, 'one_outcome.ml', 'Shares.share_unique Rounding.Down', 'Shares.share_unique Rounding.Nearest'),
 (3, 'again.ml', '  (* q <= 10,000 * a / b < q + 1 *)', '  (* q - 1/2 <= 10,000 * a / b < q + 1/2 *)'),
 (3, 'again.ml', 'of_int q * of_int b <= of_int 10_000 * of_int a && of_int 10_000 * of_int a < (of_int q + of_int 1) * of_int b',
                 'of_int 2 * of_int q * of_int b <= of_int 2 * of_int 10_000 * of_int a + of_int b && of_int 2 * of_int 10_000 * of_int a < of_int 2 * of_int q * of_int b + of_int b'),
 (3, 'again.ml', 'Shares.is_share_def Rounding.Down', 'Shares.is_share_def Rounding.Nearest'),
 (3, 'again.ml', 'Rounding.rounds_def Rounding.Down (Shares.scaled Shares.Per_ten_thousand a) b q; Rounding.Exact.down_def', 'Rounding.rounds_def Rounding.Nearest (Shares.scaled Shares.Per_ten_thousand a) b q; Rounding.Exact.nearest_def'),
 (3, 'shares_range.ml', 'Shares.is_share_def Rounding.Down', 'Shares.is_share_def Rounding.Nearest'),
 (3, 'shares_range.ml', 'Shares.share_range Rounding.Down', 'Shares.share_range Rounding.Nearest')]

# 9. The rest of a village is taken from its people, and not from hundredths of a person.
M[9] = [
 (1, 'carry.ml', 'then -1 else 100 * x0 - g)', 'then -1 else x0 - g)'),
 (2, 'figures.ml', 'then -1 else 100 * count t 0 village - given', 'then -1 else count t 0 village - given'),
 (3, 'people_laws.ml', '0 <= rest t v && rest t v + all_got t v (Iarray.length t.watersheds) = 100 * count t 0 v}', '0 <= rest t v && rest t v + all_got t v (Iarray.length t.watersheds) = count t 0 v}'),
 (3, 'people_meaning.ml', 't.overlaps 0 = 100 * v.living.people)}', 't.overlaps 0 = v.living.people)}')]

# 10. Of two rows with as many people the last one stands for the village.
M[10] = [
 (1, 'figures.ml', '(* {1 Part A. Villages of a watershed} *)', '(* The same with a minus, for ties that go to the last one. *)\nlet[@def] back : (int -> int) @ total stateless = fun i -> 0 - i\n\n(* {1 Part A. Villages of a watershed} *)'),
 (1, 'columns.ml', '| Place | One', '| Place | Back | One'),
 (1, 'columns.ml', '  | Place -> Figures.place i\n', '  | Place -> Figures.place i\n  | Back -> Figures.back i\n'),
 (1, 'columns.ml', '      | Place -> item a i = Figures.place i\n', '      | Place -> item a i = Figures.place i\n      | Back -> item a i = Figures.back i\n'),
 (1, 'people.ml', 'let names = Columns.column room t Columns.Place n in', 'let names = Columns.column room t Columns.Back n in'),
 (1, 'people.ml', 'Columns.at t Columns.Place names i', 'Columns.at t Columns.Back names i'),
 (2, 'people.ml', '((row_count t) 0) place k n', '((row_count t) 0) back k n'),
 (2, 'figures.ml', '((row_count t) 0) place village', '((row_count t) 0) back village'),
 (2, 'bounds.ml', '((row_count t) 0) place v n', '((row_count t) 0) back v n'),
 (3, 'people_meaning.ml', '(* The row [l] has more people than [people], or as many and does not come after [j]. *)', '(* The row [l] has more people than [people], or as many and does not come before [j]. *)'),
 (3, 'people_meaning.ml', '(people = o.r_people && l <= j)', '(people = o.r_people && j <= l)'),
 (3, 'people_meaning.ml', '((row_count t) 0) place (i + 1)', '((row_count t) 0) back (i + 1)', 4),
 (3, 'people_meaning.ml', 'fullest_def t (i + 1); place_def j;', 'fullest_def t (i + 1); back_def j;'),
 (3, 'people_meaning.ml', '  place_def l; fuller_def', '  back_def l; fuller_def'),
 (3, 'shares_range.ml', '((row_count t) 0) place v', '((row_count t) 0) back v')]

# 11. The gaps of a watershed are those of the village with its number.
M[11] = [
 (1, 'carry.ml', 'By_key.sums_as (is_gaps t) s.of_watershed a', 'By_key.sums_as (is_gaps t) s.of_village a'),
 (1, 'carry.ml', 'By_key.same_sum (item s.of_watershed) (item a) (overlap_watershed t) (stays_out t)', 'By_key.same_sum (item s.of_village) (item a) (overlap_village t) (stays_out t)'),
 (2, 'figures.ml', 'By_key.sum (overlap_watershed t) (stays_out t) watershed', 'By_key.sum (overlap_village t) (stays_out t) watershed'),
 (3, 'people_meaning.ml', 'if o.o_watershed = w && whole_known v.living = taking then 1', 'if (if taking then o.o_watershed else o.o_village) = w && whole_known v.living = taking then 1'),
 (3, 'people_meaning.ml', 't.overlaps (overlap_watershed t) (stays_out t) w', 't.overlaps (overlap_village t) (stays_out t) w')]

# 12. A body in several regions counts as in one.
M[12] = [
 (1, 'water.ml', 'fun l k v -> v = regions_of l k', 'fun l k v -> v = By_key.count (pair_one l) k (Iarray.length l)'),
 (1, 'water.ml', 'is_regions_def l k v; regions_of_def l k; By_key', 'is_regions_def l k v; By_key'),
 (1, 'water.ml', 'is_regions_def t.body_watersheds k a; is_regions_def t.body_villages k b;', 'is_regions_def t.body_watersheds k a; is_regions_def t.body_villages k b; regions_of_def t.body_watersheds k; regions_of_def t.body_villages k;'),
 (1, 'water.ml', '{ in_watersheds = a; in_villages = b; point = p }', '{ in_watersheds = (if a = 0 then 0 else 1); in_villages = (if b = 0 then 0 else 1); point = p }'),
 (2, 'figures.ml', '(body : int) = By_key.count (pair_one l) body (Iarray.length l)', '(body : int) = if By_key.count (pair_one l) body (Iarray.length l) = 0 then 0 else 1'),
 (3, 'water_meaning.ml', 'regions_of l body = from (of_first body) l 0} =', 'By_key.count (pair_one l) body (Iarray.length l) = from (of_first body) l 0 && regions_of l body = (if from (of_first body) l 0 = 0 then 0 else 1)} ='),
 (3, 'water_meaning.ml', 'b.in_watersheds = from (of_first (i + 1)) t.body_watersheds 0 && b.in_villages = from (of_first (i + 1)) t.body_villages 0)',
                         'b.in_watersheds = (if from (of_first (i + 1)) t.body_watersheds 0 = 0 then 0 else 1) && b.in_villages = (if from (of_first (i + 1)) t.body_villages 0 = 0 then 0 else 1))')]
