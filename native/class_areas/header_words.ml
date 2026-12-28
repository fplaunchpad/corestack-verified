(* The numbers of a header a second time: for each thing the list of its numbers, one list behind the other.
   This is for tables of every length, and for what is read as well as for what is written. *)
open Area_spec
open Tables
open Format

let[@def] rec join (a : words) (b : words) : words = match a with [] -> b | v :: later -> v :: join later b

(* {1 What stands for what} *)

let[@def] range_words (a : range) : words = [a.lo; a.hi]

let[@def] rec ranges_words (l : range list) : words = match l with [] -> [] | a :: later -> join (range_words a) (ranges_words later)

(* The number of things in a list, or -1 for a list with more of them than the largest [int]. *)
let[@def] count : ('a : immutable_data). 'a list @ immutable total -> int = fun l -> match Bigint.to_int_opt (Refusal.size_of l) with Some n -> n | None -> -1

(* Map, number of ranges, ranges. *)
let[@def] test_words (t : test) : words = join [t.map; count t.ranges] (ranges_words t.ranges)
let[@def] rec tests_words (l : test list) : words = match l with [] -> [] | t :: later -> join (test_words t) (tests_words later)

(* 1 when all tests have to hold and 2 when one is enough. *)
let[@def] selection_words (s : selection) : words = join [s.word; count s.tests] (tests_words s.tests)
let[@def] every_test_of (tests : test list) : words = 1 :: count tests :: tests_words tests
let[@def] one_test_of (tests : test list) : words = 2 :: count tests :: tests_words tests

(* Weight, selection. *)
let[@def] rec terms_words (l : term list) : words = match l with [] -> [] | t :: later -> t.weight :: join (selection_words t.what) (terms_words later)

(* 0 for a figure without land below, 1 before the selection of that land. *)
let[@def] figure_words (f : figure) : words =
  count f.terms :: join (terms_words f.terms) (match f.below with Some b -> 1 :: selection_words b | None -> [0])
let[@def] rec figures_words (l : figure list) : words = match l with [] -> [] | f :: later -> join (figure_words f) (figures_words later)

let[@def] form_words (f : form) : words =
  match f with
  | Entry Streams -> [31]
  | Entry (Ever_cropped last_year) -> [117; last_year]
  | Entry (Intensity (last_year, wanted)) -> join [118; last_year; count wanted] wanted
  | Entry Forest_gain -> [201]
  | Entry Forest_edge -> [208]
  | Entry Trees_in_shrubs -> [211]
  | Entry Density -> [214; 1]
  | Entry Height -> [214; 2]
  | Entry Tree_change -> [214; 3]
  | Entry Soil -> [241]
  | Entry (Classes ranges) -> join [337; count ranges] (ranges_words ranges)
  | Entry (Ever_classes (years, ranges)) -> join [338; years; count ranges] (ranges_words ranges)
  | Any_table (fill, figures) -> join [0; count fill] (join fill (count figures :: figures_words figures))

(* Watersheds, rows, columns, maps, and the area of a pixel in each row. *)
let[@def] header_words (j : job) : words = join (form_words j.form) (join [j.w; j.h; j.d; j.k] j.areas)

(* {1 It is what [format.ml] writes} *)

let rec (join_twice @ total) (a : words) (b : words) (c : words) : {u : unit | join (join a b) c === join a (join b c)} =
  join_def a b; join_def (join a b) c; join_def a (join b c); match a with [] -> () | _ :: later -> join_twice later b c

let rec (join_none @ total) (a : words) : {u : unit | join a [] === a} = join_def a []; match a with [] -> () | _ :: later -> join_none later

let rec (count_is @ total) : ('a : immutable_data). (l : 'a list) @ immutable total ->
    {u : unit | len l = count l && (if Bigint.( <= ) (Refusal.size_of l) 4_611_686_018_427_387_903Z then Bigint.of_int (len l) = Refusal.size_of l else len l = -1)} = fun l ->
  len_def l; count_def l; Refusal.size_of_def l; Refusal.counts_up l; match l with [] -> () | _ :: later -> Refusal.counts_up later; count_is later; count_def later

let rec (ints_are @ total) (l : int list) (rest : words) : {u : unit | put_things put_int l rest === join l rest} =
  put_things_def put_int l rest; join_def l rest; match l with [] -> () | v :: later -> ints_are later rest; put_int_def v (put_things put_int later rest)

let (two @ total) (a : int) (b : int) (rest : words) : {u : unit | join [a; b] rest === a :: b :: rest} = join_def [a; b] rest; join_def [b] rest; join_def [] rest
let (three @ total) (a : int) (b : int) (c : int) (rest : words) : {u : unit | join [a; b; c] rest === a :: b :: c :: rest} = join_def [a; b; c] rest; two b c rest

let rec (ranges_are @ total) (l : range list) (rest : words) : {u : unit | put_things put_range l rest === join (ranges_words l) rest} =
  put_things_def put_range l rest; ranges_words_def l; join_def [] rest;
  match l with
  | [] -> ()
  | a :: later ->
    ranges_are later rest; put_range_def a (put_things put_range later rest); range_words_def a; join_twice (range_words a) (ranges_words later) rest; two a.lo a.hi (join (ranges_words later) rest)

let (test_is @ total) (t : test) (rest : words) : {u : unit | put_test t rest === join (test_words t) rest} =
  put_test_def t rest; put_list_def put_range t.ranges rest; test_words_def t; count_is t.ranges; ranges_are t.ranges rest;
  join_twice [t.map; count t.ranges] (ranges_words t.ranges) rest; two t.map (count t.ranges) (join (ranges_words t.ranges) rest)

let rec (tests_are @ total) (l : test list) (rest : words) : {u : unit | put_things put_test l rest === join (tests_words l) rest} =
  put_things_def put_test l rest; tests_words_def l; join_def [] rest;
  match l with [] -> () | t :: later -> tests_are later rest; test_is t (put_things put_test later rest); join_twice (test_words t) (tests_words later) rest

let (selection_is @ total) (s : selection) (rest : words) : {u : unit | put_selection s rest === join (selection_words s) rest} =
  put_selection_def s rest; put_list_def put_test s.tests rest; selection_words_def s; count_is s.tests; tests_are s.tests rest;
  join_twice [s.word; count s.tests] (tests_words s.tests) rest; two s.word (count s.tests) (join (tests_words s.tests) rest)

(* The number of a selection is that of the words all and any in the tables. *)
let (all_and_any @ total) (tests : test list) : {u : unit | selection_words (all tests) === every_test_of tests && selection_words (any tests) === one_test_of tests} =
  all_def tests; any_def tests; selection_words_def (all tests); selection_words_def (any tests); every_test_of_def tests; one_test_of_def tests; two 1 (count tests) (tests_words tests); two 2 (count tests) (tests_words tests)

let rec (terms_are @ total) (l : term list) (rest : words) : {u : unit | put_things put_term l rest === join (terms_words l) rest} =
  put_things_def put_term l rest; terms_words_def l; join_def (terms_words l) rest;
  match l with
  | [] -> ()
  | t :: later ->
    let after = put_things put_term later rest in
    terms_are later rest; put_term_def t after; selection_is t.what after; join_twice (selection_words t.what) (terms_words later) rest

let (figure_is @ total) (f : figure) (rest : words) : {u : unit | put_figure f rest === join (figure_words f) rest} =
  let last = (match f.below with Some b -> 1 :: selection_words b | None -> [0]) in
  put_figure_def f rest; put_below_def f.below rest; put_list_def put_term f.terms (put_below f.below rest); count_is f.terms; terms_are f.terms (put_below f.below rest);
  figure_words_def f; join_def (figure_words f) rest; join_twice (terms_words f.terms) last rest; join_def last rest; join_def [] rest;
  match f.below with None -> () | Some b -> selection_is b rest

let rec (figures_are @ total) (l : figure list) (rest : words) : {u : unit | put_things put_figure l rest === join (figures_words l) rest} =
  put_things_def put_figure l rest; figures_words_def l; join_def [] rest;
  match l with [] -> () | f :: later -> figures_are later rest; figure_is f (put_things put_figure later rest); join_twice (figure_words f) (figures_words later) rest

let (form_is @ total) (f : form) (rest : words) : {u : unit | put_form f rest === join (form_words f) rest} =
  put_form_def f rest; form_words_def f; join_def (form_words f) rest; join_def [] rest;
  match f with
  | Any_table (fill, figures) ->
    let last = count figures :: figures_words figures in
    put_list_def put_int fill (put_list put_figure figures rest); put_list_def put_figure figures rest; count_is fill; count_is figures; figures_are figures rest; ints_are fill (put_list put_figure figures rest);
    join_twice [0; count fill] (join fill last) rest; two 0 (count fill) (join (join fill last) rest); join_twice fill last rest; join_def last rest
  | Entry c -> match c with
    | Ever_cropped y -> two 117 y rest
    | Density -> two 214 1 rest
    | Height -> two 214 2 rest
    | Tree_change -> two 214 3 rest
    | Intensity (y, wanted) -> put_list_def put_int wanted rest; count_is wanted; ints_are wanted rest; join_twice [118; y; count wanted] wanted rest; three 118 y (count wanted) (join wanted rest)
    | Classes l -> put_list_def put_range l rest; count_is l; ranges_are l rest; join_twice [337; count l] (ranges_words l) rest; two 337 (count l) (join (ranges_words l) rest)
    | Ever_classes (n, l) -> put_list_def put_range l rest; count_is l; ranges_are l rest; join_twice [338; n; count l] (ranges_words l) rest; three 338 n (count l) (join (ranges_words l) rest)
    | _ -> ()

let (job_is @ total) (j : job) : {u : unit | put_job j === header_words j} =
  let grid = [j.w; j.h; j.d; j.k] in
  put_job_def j; header_words_def j; ints_are j.areas []; join_none j.areas; form_is j.form (join grid j.areas);
  join_def grid j.areas; three j.h j.d j.k j.areas
