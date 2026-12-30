(* When a question is refused, and with which reason, in the words of asked_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Asked_plain

let rec (strange_is @ total) (l : word list) : {u : unit | some_odd l === strange l} = some_odd_def l; strange_def l; match l with [] -> () | _ :: more -> strange_is more
let (from_is @ total) (a : t) (w : word) (b : t) : {u : unit | is_from_to a w b === between a w b && number w = the_number w} = is_from_to_def a w b; between_def a w b; number_def w; the_number_def w
let rec (words_long @ total) (l : word list) : {u : unit | words l = long l} = words_def l; long_def l; match l with [] -> () | _ :: more -> words_long more
let rec (among_is @ total) (high : t) (l : word list) : {u : unit | all_among high l === each_between 1Z l high} = all_among_def high l; each_between_def 1Z l high; match l with [] -> () | w :: more -> from_is 1Z w high; among_is high more
let rec (has_is @ total) (v : t) (l : word list) : {u : unit | among v l === has_number v l} = among_def v l; has_number_def v l; match l with [] -> () | w :: more -> from_is 0Z w 0Z; has_is v more
let rec (different_is @ total) (l : word list) : {u : unit | none_twice l === all_different l} = none_twice_def l; all_different_def l; match l with [] -> () | w :: more -> from_is 0Z w 0Z; has_is (number w) more; different_is more
let rec (years_is @ total) (l : column list) (i : t) : {u : unit | years_at l i = years_of_column l i} = years_at_def l i; years_of_column_def l i; match l with [] -> () | _ :: more -> years_is more (i - 1Z)
let rec (same_is @ total) (c : column list) (y : t) (l : word list) : {u : unit | same_years c y l === each_of_years c y l} = same_years_def c y l; each_of_years_def c y l; match l with [] -> () | w :: more -> from_is 0Z w 0Z; years_is c (number w); same_is c y more
let[@def transparent] sizes_of (n : stock) : sizes = { columns_there = n.of_columns; names_there = n.of_names; values_there = n.of_layers }
let (figure_is @ total) (c : column list) (n : stock) (f : wanted) : {u : unit | is_wanted c (sizes_of n) f === figure_is_right c n f} =
  is_wanted_def c (sizes_of n) f; figure_is_right_def c n f; from_is 1Z f.kind 8Z; from_is 0Z f.gaps 1Z; let kind = number f.kind in right_extra_def kind f.extra; from_is (-10_000_000_000_000_000Z) f.extra 10_000_000_000_000_000Z; from_is 0Z f.extra 1Z; from_is 0Z f.extra 0Z;
  words_long f.columns; right_number_def kind (words f.columns); things_def (sizes_of n) kind; among_is (things (sizes_of n) kind) f.columns; right_columns_def c kind f.columns; different_is f.columns; first_of_def f.columns; years_is c (first_of f.columns); same_is c (years_at c (first_of f.columns)) f.columns;
  long_def f.columns; match f.columns with [] -> () | w :: _ -> from_is 0Z w 0Z
let rec (figures_is @ total) (c : column list) (n : stock) (l : wanted list) : {u : unit | are_wanted c (sizes_of n) l === figures_are_right c n l} = are_wanted_def c (sizes_of n) l; figures_are_right_def c n l; match l with [] -> () | f :: more -> figure_is c n f; figures_is c n more
let rec (zeros_is @ total) (n : t) : {u : unit | ten_to n = with_zeros n} = ten_to_def n; with_zeros_def n; if n <= 0Z then () else zeros_is (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (conditions_is @ total) (top : t) (f : t) (l : condition list) : {u : unit | are_conditions top f l === conditions_are_right top f l && how_many_conditions l = long l} =
  are_conditions_def top f l; conditions_are_right_def top f l; how_many_conditions_def l; long_def l; match l with [] -> () | c :: more -> is_condition_def top f c; from_is 1Z c.figure_ f; from_is 1Z c.op 6Z; from_is (0Z - top) c.up_ top; from_is 1Z c.down_ top; conditions_is top f more
let rec (table_is @ total) (top : t) (f : t) (l : pattern list) : {u : unit | is_table top f l === table_is_right top f l && none_long l === table_has_size l} =
  is_table_def top f l; table_is_right_def top f l; none_long_def l; table_has_size_def l; match l with [] -> () | p :: more -> from_is 0Z p.counted 1Z; conditions_is top f p.conditions; table_is top f more
let rec (years_size @ total) (l : column list) : {u : unit | right_years l === years_have_size l} = right_years_def l; years_have_size_def l; match l with [] -> () | _ :: more -> years_size more
let rec (lines_size @ total) (l : list_line list) : {u : unit | short_lines l === lists_have_size l && list_keys l === list_keys_right l} =
  short_lines_def l; lists_have_size_def l; list_keys_def l; list_keys_right_def l; match l with [] -> () | x :: more -> is_right_key_def x.watershed; is_a_key_def x.watershed; (match x.bag with Blank -> () | Full a -> words_long a); lines_size more
let rec (letters_is @ total) (l : word list) : {u : unit | Names_spec.are_letters l === each_between 0Z l 1_114_111Z} = Names_spec.are_letters_def l; each_between_def 0Z l 1_114_111Z; match l with [] -> () | w :: more -> from_is 0Z w 1_114_111Z; letters_is more
let rec (names_is @ total) (l : Names_spec.name list) : {u : unit | Names_spec.are_names l === names_are_right l && Names_spec.short_names l === names_have_size l} =
  Names_spec.are_names_def l; Names_spec.short_names_def l; names_are_right_def l; names_have_size_def l; match l with [] -> () | n :: more -> (match n with Names_spec.Unnamed w -> from_is 1Z w 5Z | Names_spec.Text a -> letters_is a; words_long a); names_is more
let rec (all_names_is @ total) (l : Names_spec.name list list) : {u : unit | all_names l === all_names_right l && all_short_names l === all_names_size l} =
  all_names_def l; all_names_right_def l; all_short_names_def l; all_names_size_def l; match l with [] -> () | n :: more -> names_is n; all_names_is more
let rec (cells_is @ total) (low : t) (l : cell list) : {u : unit | are_cells low 100_000_000_000_000Z l === cells_are_right low l} =
  are_cells_def low 100_000_000_000_000Z l; cells_are_right_def low l; match l with [] -> () | c :: more -> is_cell_def low 100_000_000_000_000Z c; cell_is_right_def low c; cells_is low more
let rec (rows_is @ total) (low : t) (l : cell list list) : {u : unit | rows_fit low l === rows_are_right low l} = rows_fit_def low l; rows_are_right_def low l; match l with [] -> () | r :: more -> cells_is low r; rows_is low more
let rec (divisor_is @ total) (i : t) (l : wanted list) : {u : unit | is_second i l === is_divisor i l} =
  is_second_def i l; is_divisor_def i l; match l with [] -> () | f :: more -> from_is 0Z f.kind 0Z; second_of_def f.columns; (match f.columns with _ :: w :: _ -> from_is 0Z w 0Z | _ -> ()); divisor_is i more
let rec (columns_is @ total) (f : wanted list) (i : t) (l : column list) : {u : unit | columns_fit f i l === columns_are_right f i l} =
  columns_fit_def f i l; columns_are_right_def f i l; match l with [] -> () | c :: more -> divisor_is i f; rows_is (if is_second i f then 0Z else -100_000_000_000_000Z) c.rows_; columns_is f (i + 1Z) more
let rec (amounts_is @ total) (l : value_line list) : {u : unit | value_lines l === amounts_right l} =
  value_lines_def l; amounts_right_def l; match l with [] -> () | x :: more -> is_right_key_def x.village; is_a_key_def x.village; is_the_mark_def x.amount; from_is (-100_000_000_000_000Z) x.amount 100_000_000_000_000Z; amounts_is more
let rec (layers_is @ total) (l : values list) : {u : unit | layers_fit l === layers_right l} = layers_fit_def l; layers_right_def l; match l with [] -> () | x :: more -> (match x with No_layer -> () | Layer y -> amounts_is y); layers_is more

let (one_word @ total) (k : t) : {u : unit | Plain.alone (refuse k) k && Plain.gives (refuse k) 0Z k} =
  let a = refuse k in refuse_def k; Plain.alone_def a k; Plain.size_def a; Plain.size_def ([] : t option list); Plain.gives_def a 0Z k; Plain.out_def a 0Z

(* How the answer to any line begins. No question is 2: other first words, a number of watersheds that is no word of the format, a strange word, a count below 0, and a line whose
   words do not come out as a question. A number of watersheds that is a number or the mark and out of its range is 11 in front of all this. Else the first limit that is not kept
   decides, and with all of them kept the answer is 0 and more. *)
let (each_beginning @ total) (l : word list) (a : {a : t option list | Rule_plain.right l a}) :
    {u : unit | match l with
      | Word (Some five) :: Word (Some entry) :: w :: tail ->
        if not (five = 5Z && entry = 315Z) then Plain.alone a 2Z
        else if strange (w :: []) then Plain.alone a 2Z
        else if not (between 0Z w 100_000Z) then Plain.alone a 11Z
        else if strange tail then Plain.alone a 2Z
        else (match tail with
          | unknown :: unrated :: crit :: Word (Some c) :: Word (Some n) :: Word (Some v) :: Word (Some f) :: Word (Some p) :: rest ->
            if c < 0Z || n < 0Z || v < 0Z || f < 0Z || p < 0Z then Plain.alone a 2Z
            else (match engine_of (the_number w) { some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } rest with
              | None -> Plain.alone a 2Z
              | Some q -> let k = verdict w unknown unrated crit { of_columns = c; of_names = n; of_layers = v } f p q in if k = 0Z then Plain.gives a 0Z 0Z else Plain.alone a k)
          | _ -> Plain.alone a 2Z)
      | _ -> Plain.alone a 2Z} =
  Rule_laws.reply_is_right l; let r = Question_spec.reply l in Rule_laws.one_answer l a r; Question_spec.reply_def l; engine_reply_def l; Rule_plain.is_engine_def l; Rule_laws.first_words l; one_word 2Z; one_word 11Z; one_word 12Z; one_word 13Z;
  match l with
  | _ :: _ :: w :: tail ->
    from_is 0Z w 100_000Z; strange_is tail; let none : word list = [] in strange_def (w :: none); strange_def none;
    (match tail with
     | unknown :: unrated :: crit :: Word (Some c) :: Word (Some n) :: Word (Some v) :: Word (Some f) :: Word (Some p) :: rest ->
       from_is 0Z unknown 1Z; from_is 0Z unrated 1Z; from_is 0Z crit 1_000_000_000Z; let k = { some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } in let s = { of_columns = c; of_names = n; of_layers = v } in
       (match engine_of (number w) k rest with
        | None -> ()
        | Some q ->
          verdict_def w unknown unrated crit s f p q; arguments_right_def s f q; sizes_right_def f p q; ranges_right_def q; right_arguments_def k q; right_sizes_def k q; right_ranges_def q; figures_is q.columns_ s q.wanted_; zeros_is 300Z; table_is (ten_to 300Z) f q.table; years_size q.columns_; all_names_is q.names_;
          lists_short_def q.lists_; (match q.lists_ with No_lists -> () | Lists x -> lines_size x); columns_is q.wanted_ 1Z q.columns_; layers_is q.values_; Plain.gives_def a 0Z 0Z; Plain.out_def a 0Z)
     | _ -> ())
  | _ -> ()
