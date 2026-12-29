(* A line says a question exactly when it is written for it: [reading (written n)] is [n], and a line with a question is [written] for that one. *)
open Bigint
open Word_spec
open Asked_spec

let (flag_is @ total) (b : bool) : {u : unit | flag_in (flag_word b) === Some b} = flag_word_def b; flag_in_def (flag_word b)
let (flag_back @ total) (w : word) : {u : unit | match flag_in w with Some b -> w === flag_word b | None -> true} = flag_in_def w; match flag_in w with Some b -> flag_word_def b | None -> ()
let (kind_is @ total) (k : kind) : {u : unit | kind_in (kind_word k) === Some k} = kind_word_def k; kind_in_def (kind_word k); match k with Difference | Soil | Modified | Kernel -> ()
let (kind_back @ total) (w : word) : {u : unit | match kind_in w with Some k -> w === kind_word k | None -> true} = kind_in_def w; match kind_in w with Some k -> kind_word_def k | None -> ()

let rec (numbers_up @ total) (l : t list) : {u : unit | 0Z <= many_numbers l} = many_numbers_def l; match l with [] -> () | _ :: r -> numbers_up r
let rec (tests_up @ total) (l : test list) : {u : unit | 0Z <= many_tests l} = many_tests_def l; match l with [] -> () | _ :: r -> tests_up r
let rec (lines_up @ total) (l : line list) : {u : unit | 0Z <= many_lines l} = many_lines_def l; match l with [] -> () | _ :: r -> lines_up r
let rec (bands_up @ total) (l : weighted list) : {u : unit | 0Z <= many_bands l} = many_bands_def l; match l with [] -> () | _ :: r -> bands_up r

let rec (numbers_there @ total) (n : t list) (l : word list) : {u : unit | take_numbers (many_numbers n) (put_numbers n l) === Some { numbers_ = n; behind_numbers = l }} =
  many_numbers_def n; put_numbers_def n l; take_numbers_def (many_numbers n) (put_numbers n l); match n with [] -> () | _ :: r -> numbers_up r; numbers_there r l
let rec (numbers_back @ total) (n : t) (l : word list) : {u : unit | match take_numbers n l with Some g -> l === put_numbers g.numbers_ g.behind_numbers && n = many_numbers g.numbers_ | None -> true} =
  take_numbers_def n l;
  match take_numbers n l with
  | None -> ()
  | Some g -> many_numbers_def g.numbers_; put_numbers_def g.numbers_ g.behind_numbers; if n = 0Z then () else (match l with Word (Some _) :: r -> numbers_back (n - 1Z) r | _ -> ())
let rec (tests_there @ total) (n : test list) (l : word list) : {u : unit | take_tests (many_tests n) (put_tests n l) === Some { tests_ = n; behind_tests = l }} =
  many_tests_def n; put_tests_def n l; take_tests_def (many_tests n) (put_tests n l);
  match n with [] -> () | t :: r -> tests_up r; numbers_there t.allowed (put_tests r l); tests_there r l
let rec (tests_back @ total) (n : t) (l : word list) : {u : unit | match take_tests n l with Some g -> l === put_tests g.tests_ g.behind_tests && n = many_tests g.tests_ | None -> true} =
  take_tests_def n l;
  match take_tests n l with
  | None -> ()
  | Some g ->
    many_tests_def g.tests_; put_tests_def g.tests_ g.behind_tests;
    if n <= 0Z then () else (match l with
      | Word _ :: Word (Some _) :: Word (Some k) :: r -> numbers_back k r; (match take_numbers k r with Some h -> tests_back (n - 1Z) h.behind_numbers | None -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
let rec (lines_there @ total) (n : line list) (l : word list) : {u : unit | take_lines (many_lines n) (put_lines n l) === Some { lines_ = n; behind_lines = l }} =
  many_lines_def n; put_lines_def n l; take_lines_def (many_lines n) (put_lines n l); match n with [] -> () | t :: r -> lines_up r; flag_is t.back; lines_there r l
let rec (lines_back @ total) (n : t) (l : word list) : {u : unit | match take_lines n l with Some g -> l === put_lines g.lines_ g.behind_lines && n = many_lines g.lines_ | None -> true} =
  take_lines_def n l;
  match take_lines n l with
  | None -> ()
  | Some g ->
    many_lines_def g.lines_; put_lines_def g.lines_ g.behind_lines;
    if n = 0Z then () else (match l with f :: Word (Some _) :: Word (Some _) :: Word (Some _) :: r -> flag_back f; lines_back (n - 1Z) r | _ -> ())
let (limits_there @ total) (n : limits option) (l : word list) : {u : unit | take_limits (put_limits n l) === Some { limits_ = n; behind_limits = l }} =
  put_limits_def n l; take_limits_def (put_limits n l); flag_in_def (Word (Some 0Z)); flag_in_def (Word (Some 1Z)); match n with None -> () | Some _ -> ()
let (limits_back @ total) (l : word list) : {u : unit | match take_limits l with Some g -> l === put_limits g.limits_ g.behind_limits | None -> true} =
  take_limits_def l; match take_limits l with None -> () | Some g -> put_limits_def g.limits_ g.behind_limits; (match l with f :: _ -> flag_back f; flag_word_def true; flag_word_def false | [] -> ())
let (band_there @ total) (n : band) (l : word list) : {u : unit | take_band (put_band n l) === Some { band_ = n; behind_band = l }} =
  put_band_def n l; take_band_def (put_band n l); lines_there n.lines (put_limits n.limits l); limits_there n.limits l
let (band_back @ total) (l : word list) : {u : unit | match take_band l with Some g -> l === put_band g.band_ g.behind_band | None -> true} =
  take_band_def l;
  match take_band l with
  | None -> ()
  | Some g -> put_band_def g.band_ g.behind_band; (match l with Word _ :: Word (Some n) :: r -> lines_back n r; (match take_lines n r with Some h -> limits_back h.behind_lines | None -> ()) | _ -> ())
let rec (bands_there @ total) (n : weighted list) (l : word list) : {u : unit | take_bands (many_bands n) (put_bands n l) === Some { bands_ = n; behind_bands = l }} =
  many_bands_def n; put_bands_def n l; take_bands_def (many_bands n) (put_bands n l); match n with [] -> () | t :: r -> bands_up r; band_there t.of_band (put_bands r l); bands_there r l
let rec (bands_back @ total) (n : t) (l : word list) : {u : unit | match take_bands n l with Some g -> l === put_bands g.bands_ g.behind_bands && n = many_bands g.bands_ | None -> true} =
  take_bands_def n l;
  match take_bands n l with
  | None -> ()
  | Some g ->
    many_bands_def g.bands_; put_bands_def g.bands_ g.behind_bands;
    if n <= 0Z then () else (match l with Word (Some _) :: r -> band_back r; (match take_band r with Some h -> bands_back (n - 1Z) h.behind_band | None -> ()) | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
let (all_there @ total) (n : test list) (l : word list) : {u : unit | take_all_tests (put_all_tests n l) === Some { tests_ = n; behind_tests = l }} = put_all_tests_def n l; take_all_tests_def (put_all_tests n l); tests_there n l
let (all_back @ total) (l : word list) : {u : unit | match take_all_tests l with Some g -> l === put_all_tests g.tests_ g.behind_tests | None -> true} =
  take_all_tests_def l; match take_all_tests l with None -> () | Some g -> put_all_tests_def g.tests_ g.behind_tests; (match l with Word (Some n) :: r -> tests_back n r | _ -> ())

(* {1 The question of a line} *)

let (index_there @ total) (i : index) : {u : unit | reading (written (Pair i)) === Some (Pair i)} =
  let l = written (Pair i) in written_def (Pair i); reading_def l; put_scale_def i.index_scale (put_all_tests i.index_tests (put_band i.p (put_band i.q [])));
  kind_is i.kind; flag_is (not i.strict); flag_is i.zeroed; all_there i.index_tests (put_band i.p (put_band i.q [])); band_there i.p (put_band i.q []); band_there i.q [];
  match l with _ :: r -> reading_index_def r | [] -> ()
let (sum_there @ total) (s : sum) : {u : unit | reading (written (Sum s)) === Some (Sum s)} =
  let l = written (Sum s) in let behind = Word (Some (many_bands s.bands)) :: put_bands s.bands [] in
  written_def (Sum s); reading_def l; put_scale_def s.sum_scale (Word (Some s.plus) :: Word (Some s.over_all) :: put_all_tests s.sum_tests behind);
  flag_is (not s.sum_strict); all_there s.sum_tests behind; bands_there s.bands []; match l with _ :: r -> reading_sum_def r | [] -> ()
let (written_is_read @ total) (n : question) : {u : unit | reading (written n) === Some n} =
  match n with
  | Clear t -> written_def n; reading_def (written n); all_there t []
  | Value (s, v) -> written_def n; reading_def (written n); put_scale_def s (put_band v []); band_there v []
  | Pair i -> index_there i
  | Sum s -> sum_there s
let (index_back @ total) (r : word list) : {u : unit | match reading_index r with Some n -> Word (Some 3Z) :: r === written n | None -> true} =
  reading_index_def r;
  match reading_index r with
  | Some (Pair i as n) ->
    written_def n; put_scale_def i.index_scale (put_all_tests i.index_tests (put_band i.p (put_band i.q [])));
    (match r with
      | k :: u :: z :: Word (Some _) :: Word (Some _) :: r -> kind_back k; flag_back u; flag_back z; all_back r;
        (match take_all_tests r with Some g -> band_back g.behind_tests; (match take_band g.behind_tests with Some h -> band_back h.behind_band | None -> ()) | None -> ())
      | _ -> ())
  | _ -> ()
let (sum_back @ total) (r : word list) : {u : unit | match reading_sum r with Some n -> Word (Some 4Z) :: r === written n | None -> true} =
  reading_sum_def r;
  match reading_sum r with
  | Some (Sum s as n) ->
    written_def n; put_scale_def s.sum_scale (Word (Some s.plus) :: Word (Some s.over_all) :: put_all_tests s.sum_tests (Word (Some (many_bands s.bands)) :: put_bands s.bands []));
    (match r with
      | u :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: r -> flag_back u; all_back r;
        (match take_all_tests r with Some g -> (match g.behind_tests with Word (Some n) :: r -> bands_back n r | _ -> ()) | None -> ())
      | _ -> ())
  | _ -> ()
let (read_is_written @ total) (l : word list) : {u : unit | match reading l with Some n -> l === written n | None -> true} =
  reading_def l;
  match l with
  | Word (Some k) :: r ->
    if k = 1Z then begin all_back r; match reading l with Some n -> written_def n | None -> () end
    else if k = 2Z then
      (match r with
        | Word (Some _) :: Word (Some _) :: q -> band_back q; (match reading l with Some (Value (s, v) as n) -> written_def n; put_scale_def s (put_band v []) | _ -> ())
        | _ -> ())
    else if k = 3Z then index_back r else if k = 4Z then sum_back r else ()
  | _ -> ()
