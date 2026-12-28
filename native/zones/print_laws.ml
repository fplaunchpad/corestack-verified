(* What a reader finds in the printed page and in the bytes of NUMBERS, and which figure stands where. *)
open Bigint
open Decimal
open Print
open Words
open Program_spec

(* {1 A reader}  It cuts a text at each line feed and at each blank, and knows nothing of what is written. *)

(* The text up to the next cut, what else is in its line, and the lines after that. *)
type read = { word : text; words : text list; lines : text list list }
let[@def] rec reads (l : text) : read =
  match l with
  | [] -> { word = []; words = []; lines = [] }
  | c :: rest ->
    let r = reads rest in
    if Stdlib.( = ) c 10 then { word = []; words = []; lines = (r.word :: r.words) :: r.lines }
    else if Stdlib.( = ) c 32 then { word = []; words = r.word :: r.words; lines = r.lines }
    else { word = c :: r.word; words = r.words; lines = r.lines }

(* What was read are these words and then these numbers, each written in the one way of [one_way]. *)
let[@def] rec are_numbers (found : text list) (l : t list) : bool @ ghost =
  ghost_ (match found, l with [], [] -> true | w :: found, v :: l -> whole w === Some v && Decimal_laws.one_way w && are_numbers found l | _ -> false)
let[@def] rec are_words (found : text list) (name : text list) (l : t list) : bool @ ghost =
  ghost_ (match name with [] -> are_numbers found l | n :: name -> (match found with w :: found -> w === n && are_words found name l | [] -> false))
(* After the last line feed there is nothing. *)
let[@def] rec are_lines (found : text list list) (l : line list) : bool @ ghost =
  ghost_ (match found, l with [ [ [] ] ], [] -> true | f :: found, x :: l -> are_words f x.name x.numbers && are_lines found l | _ -> false)

(* {1 What is printed is found} *)

(* Neither a blank nor a line feed nor a return. *)
let[@def] rec no_cut (w : text) = match w with [] -> true | c :: rest -> not (Stdlib.( = ) c 10) && not (Stdlib.( = ) c 32) && not (Stdlib.( = ) c 13) && no_cut rest
let[@def] rec all_uncut (l : text list) = match l with [] -> true | w :: rest -> no_cut w && all_uncut rest

let rec (word_read @ total) (w : {w : text | no_cut w}) (rest : text) :
    {u : unit | let r = reads rest in reads (put w rest) === { word = put w r.word; words = r.words; lines = r.lines }} =
  ghost_ (no_cut_def w; put_def w rest; put_def w (reads rest).word; match w with [] -> () | c :: more -> word_read more rest; reads_def (put w rest))
let rec (put_nothing @ total) (w : text) : {u : unit | put w [] === w} = ghost_ (put_def w []; match w with [] -> () | _ :: rest -> put_nothing rest)

let rec (after_put @ total) (v : {v : t | 0Z <= v}) (l : {l : text | no_cut l}) (rest : text) :
    {u : unit | written_after v (put l rest) === put (written_after v l) rest && no_cut (written_after v l)} =
  ghost_ (written_after_def v (put l rest); written_after_def v l; let c = letter v in letter_def v; put_def (c :: l) rest; no_cut_def (c :: l);
    if v < 10Z then () else after_put (v / 10Z) (c :: l) rest)
[@@decreases if v < 0Z then 0Z else v]
let (written_put @ total) (v : t) (rest : text) : {u : unit | written v rest === put (written v []) rest && no_cut (written v [])} =
  ghost_ (written_def v rest; written_def v []; let a = if v < 0Z then ~-v else v in no_cut_def []; put_def [] rest; after_put a [] rest;
    let l = written_after a [] in put_def (45 :: l) rest; no_cut_def (45 :: l))

(* The rest of a line, from the blank before a number on. *)
let rec (numbers_read @ total) (l : t list) (rest : text) :
    {u : unit | let r = reads (numbers_text l (10 :: rest)) in let s = reads rest in r.word === [] && are_numbers r.words l && r.lines === (s.word :: s.words) :: s.lines} =
  ghost_ (numbers_text_def l (10 :: rest);
    match l with
    | [] -> reads_def (10 :: rest); are_numbers_def [] []
    | v :: more -> numbers_read more rest; let tail = numbers_text more (10 :: rest) in let w = written v [] in
      written_put v tail; word_read w tail; put_nothing w; reads_def (32 :: written v tail); Decimal_laws.written_one_way v; are_numbers_def (w :: (reads tail).words) l)
let rec (words_read @ total) (l : {l : text list | all_uncut l}) (n : t list) (tail : {tail : text | (reads tail).word === [] && are_numbers (reads tail).words n}) :
    {u : unit | let r = reads (words_text l tail) in r.word === [] && are_words r.words l n && r.lines === (reads tail).lines} =
  ghost_ (words_text_def l tail; all_uncut_def l; let r = reads (words_text l tail) in are_words_def r.words l n;
    match l with
    | [] -> ()
    | w :: more -> words_read more n tail; let later = words_text more tail in word_read w later; put_nothing w; reads_def (32 :: put w later))

let[@def] named (l : line) = match l.name with [] -> false | _ -> all_uncut l.name
let[@def] rec all_named (l : line list) = match l with [] -> true | x :: rest -> named x && all_named rest
let (line_read @ total) (l : {l : line | named l}) (rest : text) :
    {u : unit | let r = reads (line_text l rest) in let s = reads rest in are_words (r.word :: r.words) l.name l.numbers && r.lines === (s.word :: s.words) :: s.lines} =
  ghost_ (named_def l; line_text_def l rest; all_uncut_def l.name; let r = reads (line_text l rest) in are_words_def (r.word :: r.words) l.name l.numbers;
    let tail = numbers_text l.numbers (10 :: rest) in numbers_read l.numbers rest;
    match l.name with [] -> () | w :: more -> words_read more l.numbers tail; word_read w (words_text more tail); put_nothing w)
let rec (lines_read @ total) (l : {l : line list | all_named l}) : {u : unit | let r = reads (page_text l) in are_lines ((r.word :: r.words) :: r.lines) l} =
  ghost_ (page_text_def l; all_named_def l; let r = reads (page_text l) in are_lines_def ((r.word :: r.words) :: r.lines) l;
    match l with [] -> reads_def [] | x :: more -> lines_read more; line_read x (page_text more))

(* The program writes one line after the other, each with [line_text] and nothing behind it. *)
let rec (put_put @ total) (a : text) (b : text) (rest : text) : {u : unit | put (put a b) rest === put a (put b rest)} =
  ghost_ (put_def a b; put_def (put a b) rest; put_def a (put b rest); match a with [] -> () | _ :: more -> put_put more b rest)
let rec (numbers_put @ total) (l : t list) (rest : text) : {u : unit | numbers_text l (10 :: rest) === put (numbers_text l [ 10 ]) rest} =
  ghost_ (numbers_text_def l (10 :: rest); numbers_text_def l [ 10 ]; put_def [ 10 ] rest; put_def [] rest;
    match l with [] -> () | v :: more -> numbers_put more rest; let a = numbers_text more [ 10 ] in written_put v (put a rest); written_put v a; put_put (written v []) a rest; put_def (32 :: written v a) rest)
let rec (words_put @ total) (l : text list) (a : text) (rest : text) : {u : unit | words_text l (put a rest) === put (words_text l a) rest} =
  ghost_ (words_text_def l (put a rest); words_text_def l a; match l with [] -> () | w :: more -> words_put more a rest; put_put w (words_text more a) rest; put_def (32 :: put w (words_text more a)) rest)
let (line_by_line @ total) (l : line) (more : line list) : {u : unit | page_text (l :: more) === put (line_text l []) (page_text more) && page_text [] === []} =
  ghost_ (page_text_def (l :: more); page_text_def []; let rest = page_text more in line_text_def l rest; line_text_def l []; numbers_put l.numbers rest; let a = numbers_text l.numbers [ 10 ] in
    match l.name with [] -> () | w :: names -> words_put names a rest; put_put w (words_text names a) rest)

(* {1 The words}  None of them has a blank or a line feed in it. *)

(* The first five letters, and then the others. *)
let (five @ total) (w : text) : {u : unit | Stdlib.( = ) (no_cut w) (match w with [] -> true | c :: w -> not (Stdlib.( = ) c 10 || Stdlib.( = ) c 32 || Stdlib.( = ) c 13) && (match w with [] -> true | c :: w -> not (Stdlib.( = ) c 10 || Stdlib.( = ) c 32 || Stdlib.( = ) c 13) && (match w with [] -> true | c :: w -> not (Stdlib.( = ) c 10 || Stdlib.( = ) c 32 || Stdlib.( = ) c 13) && (match w with [] -> true | c :: w -> not (Stdlib.( = ) c 10 || Stdlib.( = ) c 32 || Stdlib.( = ) c 13) && (match w with [] -> true | c :: w -> not (Stdlib.( = ) c 10 || Stdlib.( = ) c 32 || Stdlib.( = ) c 13) && no_cut w)))))} =
  ghost_ (no_cut_def w; match w with [] -> () | _ :: w -> (no_cut_def w; match w with [] -> () | _ :: w -> (no_cut_def w; match w with [] -> () | _ :: w -> (no_cut_def w; match w with [] -> () | _ :: w -> (no_cut_def w; match w with [] -> () | _ :: w -> no_cut_def w)))))
let (input_words @ total) () : {u : unit | no_cut (w_bodies ()) && no_cut (w_outlines ()) && no_cut (w_window ()) && no_cut (w_circle ()) && no_cut (w_all ()) && no_cut (w_but_last ()) && no_cut (w_ignore ()) && no_cut (w_strict ()) && no_cut (w_none ()) && no_cut (w_second ()) && no_cut (w_whole ()) && no_cut (w_accept ()) && no_cut (w_refuse ()) && no_cut (w_stored ()) && no_cut (w_shape ()) && no_cut (w_watershed ()) && no_cut (w_body ())} =
  ghost_ (w_bodies_def (); five (w_bodies ()); five [ 115 ];
    w_outlines_def (); five (w_outlines ()); five [ 110; 101; 115 ];
    w_window_def (); five (w_window ()); five [ 119 ];
    w_circle_def (); five (w_circle ()); five [ 101 ];
    w_all_def (); five (w_all ());
    w_but_last_def (); five (w_but_last ()); five [ 97; 115; 116 ];
    w_ignore_def (); five (w_ignore ()); five [ 101 ];
    w_strict_def (); five (w_strict ()); five [ 116 ];
    w_none_def (); five (w_none ());
    w_second_def (); five (w_second ()); five [ 100 ];
    w_whole_def (); five (w_whole ()); no_cut_def [];
    w_accept_def (); five (w_accept ()); five [ 116 ];
    w_refuse_def (); five (w_refuse ()); five [ 101 ];
    w_stored_def (); five (w_stored ()); five [ 100 ];
    w_shape_def (); five (w_shape ()); no_cut_def [];
    w_watershed_def (); five (w_watershed ()); five [ 115; 104; 101; 100 ];
    w_body_def (); five (w_body ()))
let (output_words @ total) () : {u : unit | no_cut (w_accepted ()) && no_cut (w_too_wide ()) && no_cut (w_too_large ()) && no_cut (w_centre ()) && no_cut (w_zone ()) && no_cut (w_inside ()) && no_cut (w_years ()) && no_cut (w_refused ()) && no_cut (w_unreadable ())} =
  ghost_ (w_accepted_def (); five (w_accepted ()); five [ 116; 101; 100 ];
    w_too_wide_def (); five (w_too_wide ()); five [ 105; 100; 101 ];
    w_too_large_def (); five (w_too_large ()); five [ 97; 114; 103; 101 ];
    w_centre_def (); five (w_centre ()); five [ 101 ];
    w_zone_def (); five (w_zone ());
    w_inside_def (); five (w_inside ()); five [ 101 ];
    w_years_def (); five (w_years ()); no_cut_def [];
    w_refused_def (); five (w_refused ()); five [ 101; 100 ];
    w_unreadable_def (); five (w_unreadable ()); five [ 100; 97; 98; 108; 101 ]; no_cut_def [])
let (reasons @ total) () : {u : unit | no_cut (w_no_map ()) && no_cut (w_do_not_fit ()) && no_cut (w_step ()) && no_cut (w_grid_out_of_range ()) && no_cut (w_pixel_area ()) && no_cut (w_least ()) && no_cut (w_few_corners ()) && no_cut (w_corner_out_of_range ())} =
  ghost_ (w_no_map_def (); five (w_no_map ()); five [ 112 ];
    w_do_not_fit_def (); five (w_do_not_fit ()); five [ 116; 95; 102; 105; 116 ]; no_cut_def [];
    w_step_def (); five (w_step ());
    w_grid_out_of_range_def (); five (w_grid_out_of_range ()); five [ 111; 117; 116; 95; 111; 102; 95; 114; 97; 110; 103; 101 ]; five [ 102; 95; 114; 97; 110; 103; 101 ]; five [ 103; 101 ];
    w_pixel_area_def (); five (w_pixel_area ()); five [ 95; 97; 114; 101; 97 ]; no_cut_def [];
    w_least_def (); five (w_least ()); no_cut_def [];
    w_few_corners_def (); five (w_few_corners ()); five [ 111; 114; 110; 101; 114; 115 ]; five [ 115 ];
    w_corner_out_of_range_def (); five (w_corner_out_of_range ()); five [ 114; 95; 111; 117; 116; 95; 111; 102; 95; 114; 97; 110; 103; 101 ]; five [ 95; 111; 102; 95; 114; 97; 110; 103; 101 ]; five [ 97; 110; 103; 101 ])
let (more_reasons @ total) () : {u : unit | no_cut (w_no_area ()) && no_cut (w_area_out_of_range ()) && no_cut (w_centre_out_of_range ()) && no_cut (w_missing_end ()) && no_cut (w_not_a_date ()) && no_cut (w_first_after_last ()) && no_cut (w_no_full_year ()) && no_cut (w_not_full_years ())} =
  ghost_ (w_no_area_def (); five (w_no_area ()); five [ 101; 97 ];
    w_area_out_of_range_def (); five (w_area_out_of_range ()); five [ 111; 117; 116; 95; 111; 102; 95; 114; 97; 110; 103; 101 ]; five [ 102; 95; 114; 97; 110; 103; 101 ]; five [ 103; 101 ];
    w_centre_out_of_range_def (); five (w_centre_out_of_range ()); five [ 101; 95; 111; 117; 116; 95; 111; 102; 95; 114; 97; 110; 103; 101 ]; five [ 95; 111; 102; 95; 114; 97; 110; 103; 101 ]; five [ 97; 110; 103; 101 ];
    w_missing_end_def (); five (w_missing_end ()); five [ 110; 103; 95; 101; 110; 100 ]; five [ 100 ];
    w_not_a_date_def (); five (w_not_a_date ()); five [ 95; 100; 97; 116; 101 ]; no_cut_def [];
    w_first_after_last_def (); five (w_first_after_last ()); five [ 95; 97; 102; 116; 101; 114; 95; 108; 97; 115; 116 ]; five [ 114; 95; 108; 97; 115; 116 ]; five [ 116 ];
    w_no_full_year_def (); five (w_no_full_year ()); five [ 108; 108; 95; 121; 101; 97; 114 ]; five [ 97; 114 ];
    w_not_full_years_def (); five (w_not_full_years ()); five [ 117; 108; 108; 95; 121; 101; 97; 114; 115 ]; five [ 101; 97; 114; 115 ])

let (one_word @ total) (w : text) (numbers : t list) : {u : unit | Stdlib.( = ) (named { name = [ w ]; numbers }) (no_cut w)} =
  ghost_ (named_def { name = [ w ]; numbers }; all_uncut_def [ w ]; all_uncut_def [])
let (two_words @ total) (w : text) (x : text) (numbers : t list) : {u : unit | Stdlib.( = ) (named { name = [ w; x ]; numbers }) (no_cut w && no_cut x)} =
  ghost_ (named_def { name = [ w; x ]; numbers }; all_uncut_def [ w; x ]; all_uncut_def [ x ]; all_uncut_def [])
let (named_as @ total) (l : line) : {u : unit | match l.name with [ w ] -> Stdlib.( = ) (named l) (no_cut w) | [ w; x ] -> Stdlib.( = ) (named l) (no_cut w && no_cut x) | _ -> true} =
  ghost_ (match l.name with [ w ] -> one_word w l.numbers | [ w; x ] -> two_words w x l.numbers | _ -> ())
let rec (bodies_named @ total) (k : t) (l : zoned list) : {u : unit | all_named (body_lines k l)} =
  ghost_ (body_lines_def k l; all_named_def (body_lines k l); match l with [] -> () | z :: rest -> input_words (); output_words (); body_line_def k z; named_as (body_line k z); bodies_named (k + 1Z) rest)
let rec (outlines_named @ total) (k : t) (l : Outline_spec.answer list) : {u : unit | all_named (outline_lines k l)} =
  ghost_ (outline_lines_def k l; all_named_def (outline_lines k l);
    match l with [] -> () | r :: rest -> output_words (); reasons (); more_reasons (); outline_line_def k r; named_as (outline_line k r); outlines_named (k + 1Z) rest)
(* Whatever the answer is, a reader finds each of its lines, word by word and number by number, and nothing else. *)
let (page_told @ total) (a : answer) : {u : unit | let r = reads (page_text (lines_of a)) in are_lines ((r.word :: r.words) :: r.lines) (lines_of a)} =
  ghost_ (lines_of_def a; input_words (); output_words (); reasons (); more_reasons (); let l = lines_of a in all_named_def l; all_named_def [];
    (match a with
     | Maps (Bodies_spec.Found _, z) -> bodies_named 0Z z
     | Maps (Bodies_spec.Refused r, _) -> reason_line_def r
     | Shapes l -> outlines_named 0Z l
     | _ -> ());
    (match l with [] -> () | x :: more -> named_as x; all_named_def more; (match more with [] -> () | y :: _ -> named_as y));
    lines_read l)

(* {1 The figures in their order}  The tables of README.md. *)

let (body_told @ total) (k : t) (z' : zoned) :
    {u : unit | match z'.body, z'.zone with
      | Maps_spec.Body (pixels, f), Some (s, z) -> body_line k z' === { name = [ w_body () ]; numbers =
          [ k; of_int pixels; f.area; f.x; f.y; s.east; s.north; (if s.sure_scales then 1Z else 0Z); z.radius; (if z.sure_radius then 1Z else 0Z); z.zone_area; (if z.beyond then 1Z else 0Z); (if z.sure_area then 1Z else 0Z) ] }
      | Maps_spec.Body _, None -> true
      | Maps_spec.Too_wide pixels, _ -> body_line k z' === { name = [ w_too_wide () ]; numbers = [ k; of_int pixels ] }
      | Maps_spec.Too_large pixels, _ -> body_line k z' === { name = [ w_too_large () ]; numbers = [ k; of_int pixels ] }} =
  ghost_ (body_line_def k z'; match z'.zone with Some (s, z) -> scale_numbers_def s (zone_numbers z []); zone_numbers_def z []; flag_def s.sure_scales; flag_def z.sure_radius; flag_def z.beyond; flag_def z.sure_area | None -> ())
let (outline_told @ total) (k : t) (r : Outline_spec.answer) :
    {u : unit | match r with
      | Outline_spec.Zone (o, area, z) -> let s = o.scales in outline_line k r === { name = [ w_zone () ]; numbers =
          [ k; o.centre.cx; o.centre.cy; o.shape_area; area; s.east; s.north; (if s.sure_scales then 1Z else 0Z); z.radius; (if z.sure_radius then 1Z else 0Z); z.zone_area; (if z.beyond then 1Z else 0Z); (if z.sure_area then 1Z else 0Z) ] }
      | Outline_spec.Centre o -> outline_line k r === { name = [ w_centre () ]; numbers = [ k; o.centre.cx; o.centre.cy ] }
      | Outline_spec.Area_out_of_range _ -> outline_line k r === { name = [ w_refused (); w_area_out_of_range () ]; numbers = [ k ] }
      | Outline_spec.Refused why -> outline_line k r === { numbers = [ k ]; name = [ w_refused (); (match why with
          | Outline_spec.No_area -> w_no_area () | Outline_spec.Too_wide -> w_too_wide () | Outline_spec.Corner_out_of_range -> w_corner_out_of_range () | Outline_spec.Few_corners -> w_few_corners ()) ] }} =
  ghost_ (outline_line_def k r; match r with Outline_spec.Zone (o, _, z) -> let s = o.scales in scale_numbers_def s (zone_numbers z []); zone_numbers_def z []; flag_def s.sure_scales; flag_def z.sure_radius; flag_def z.beyond; flag_def z.sure_area | _ -> ())
let (circle_told @ total) (s : Zone_spec.scales) (z : Zone_spec.zone) (l : bool list) :
    {u : unit | lines_of (Circle_is (Circled (s, z, l))) === [
        { name = [ w_circle () ]; numbers = [ s.east; s.north; (if s.sure_scales then 1Z else 0Z); z.radius; (if z.sure_radius then 1Z else 0Z); z.zone_area; (if z.beyond then 1Z else 0Z); (if z.sure_area then 1Z else 0Z) ] };
        { name = [ w_inside () ]; numbers = flags l } ]} =
  ghost_ (lines_of_def (Circle_is (Circled (s, z, l))); scale_numbers_def s (zone_numbers z []); zone_numbers_def z []; flag_def s.sure_scales; flag_def z.sure_radius; flag_def z.beyond; flag_def z.sure_area)
let (years_told @ total) (first : t) (last : t) : {u : unit | lines_of (Years (Window_spec.Years (first, last))) === [ { name = [ w_years () ]; numbers = [ first; last ] } ]} =
  ghost_ (lines_of_def (Years (Window_spec.Years (first, last))))

(* A refusal of the whole run is one line: its reason and no number. *)
let (refusal_told @ total) (z : zoned list) (r : Maps_spec.reason) (w : Window_spec.wrong) :
    {u : unit | (let line (word : text) = [ { name = [ w_refused (); word ]; numbers = [] } ] in
        lines_of (Maps (Bodies_spec.Refused r, z)) === line (match r with
          | Maps_spec.Bad_least -> w_least () | Maps_spec.Bad_pixel_area -> w_pixel_area () | Maps_spec.Grid_out_of_range -> w_grid_out_of_range ()
          | Maps_spec.Bad_step -> w_step () | Maps_spec.Do_not_fit -> w_do_not_fit () | Maps_spec.No_map -> w_no_map ())
        && lines_of (Years (Window_spec.Refused w)) === line (match w with
          | Window_spec.Not_full_years -> w_not_full_years () | Window_spec.No_full_year -> w_no_full_year () | Window_spec.First_after_last -> w_first_after_last ()
          | Window_spec.Not_a_date -> w_not_a_date () | Window_spec.Missing_end -> w_missing_end ())
        && lines_of (Circle_is Centre_out_of_range) === line (w_centre_out_of_range ()) && lines_of (Circle_is Area_out_of_range) === line (w_area_out_of_range ()))
      && lines_of Unreadable === [ { name = [ w_unreadable () ]; numbers = [] } ]} =
  ghost_ (lines_of_def (Maps (Bodies_spec.Refused r, z)); reason_line_def r; lines_of_def (Years (Window_spec.Refused w)); lines_of_def (Circle_is Centre_out_of_range); lines_of_def (Circle_is Area_out_of_range); lines_of_def Unreadable)

(* Line [k] of a list, from 0 on. *)
let[@def] rec nth_line (l : line list) (k : t) : line option = match l with [] -> None | x :: rest -> if k = 0Z then Some x else nth_line rest (k - 1Z)
let[@def] rec nth_body (l : zoned list) (k : t) : zoned option = match l with [] -> None | x :: rest -> if k = 0Z then Some x else nth_body rest (k - 1Z)
let[@def] rec nth_answer (l : Outline_spec.answer list) (k : t) : Outline_spec.answer option = match l with [] -> None | x :: rest -> if k = 0Z then Some x else nth_answer rest (k - 1Z)
let[@def] rec nth_flag (l : bool list) (k : t) : bool option = match l with [] -> None | x :: rest -> if k = 0Z then Some x else nth_flag rest (k - 1Z)
let[@def] rec nth_number (l : t list) (k : t) : t option = match l with [] -> None | x :: rest -> if k = 0Z then Some x else nth_number rest (k - 1Z)
let rec (body_there @ total) (from : t) (l : zoned list) (k : t) :
    {u : unit | match nth_body l k, nth_line (body_lines from l) k with Some z, Some x -> x === body_line (from + k) z | None, None -> true | _ -> false} =
  ghost_ (body_lines_def from l; nth_body_def l k; nth_line_def (body_lines from l) k; match l with [] -> () | _ :: rest -> if k = 0Z then () else body_there (from + 1Z) rest (k - 1Z))
let rec (answer_there @ total) (from : t) (l : Outline_spec.answer list) (k : t) :
    {u : unit | match nth_answer l k, nth_line (outline_lines from l) k with Some z, Some x -> x === outline_line (from + k) z | None, None -> true | _ -> false} =
  ghost_ (outline_lines_def from l; nth_answer_def l k; nth_line_def (outline_lines from l) k; match l with [] -> () | _ :: rest -> if k = 0Z then () else answer_there (from + 1Z) rest (k - 1Z))
let rec (flag_there @ total) (l : bool list) (k : t) : {u : unit | match nth_flag l k, nth_number (flags l) k with Some b, Some v -> v = (if b then 1Z else 0Z) | None, None -> true | _ -> false} =
  ghost_ (flags_def l; nth_flag_def l k; nth_number_def (flags l) k; match l with [] -> () | b :: rest -> flag_def b; if k = 0Z then () else flag_there rest (k - 1Z))
(* After the line "accepted", line [k] + 1 is that of body or outline [k], with [k] as its first number. *)
let (accepted_told @ total) (b : Bodies_spec.bodies) (z : zoned list) (l : Outline_spec.answer list) (k : {k : t | 0Z <= k}) :
    {u : unit | (let page = lines_of (Maps (Bodies_spec.Found b, z)) in nth_line page 0Z === Some { name = [ w_accepted () ]; numbers = [] }
        && (match nth_body z k, nth_line page (k + 1Z) with Some z, Some x -> x === body_line k z | None, None -> true | _ -> false))
      && (let page = lines_of (Shapes l) in nth_line page 0Z === Some { name = [ w_accepted () ]; numbers = [] }
        && (match nth_answer l k, nth_line page (k + 1Z) with Some z, Some x -> x === outline_line k z | None, None -> true | _ -> false))} =
  ghost_ (let p = lines_of (Maps (Bodies_spec.Found b, z)) in let q = lines_of (Shapes l) in lines_of_def (Maps (Bodies_spec.Found b, z)); lines_of_def (Shapes l);
    nth_line_def p 0Z; nth_line_def q 0Z; nth_line_def p (k + 1Z); nth_line_def q (k + 1Z); body_there 0Z z k; answer_there 0Z l k)

(* {1 The bytes of NUMBERS} *)

module Four = struct
  (* Four bytes with the lowest first, as a number of 32 bits with a sign. *)
  let[@def] number (a : t) (b : t) (c : t) (d : t) = let u = a + 256Z * b + 65_536Z * c + 16_777_216Z * d in if u < 2_147_483_648Z then u else u - 4_294_967_296Z
end
let (cut @ total) (u : {u : int | Stdlib.( <= ) 0 u && Stdlib.( < ) u 4_294_967_296}) :
    {q : unit | let q = higher u in let r = lowest u in of_int u = 256Z * of_int q + of_int r && 0Z <= of_int q && 256Z * of_int q <= of_int u && 0Z <= of_int r && of_int r < 256Z} = ghost_ (higher_def u; lowest_def u)
(* Pixel [i] has the bytes from 4 [i] on. *)
let (bytes_told @ total) (a : int iarray) (i : {i : int | Stdlib.( <= ) 0 i && Stdlib.( < ) i 1_000_000_000_000 && Stdlib.( <= ) (-2_147_483_648) (Walk_spec.at a i) && Stdlib.( < ) (Walk_spec.at a i) 2_147_483_648}) :
    {q : unit | let k = Stdlib.( * ) 4 i in
      let b0 = of_int (file_byte a k) in let b1 = of_int (file_byte a (Stdlib.( + ) k 1)) in let b2 = of_int (file_byte a (Stdlib.( + ) k 2)) in let b3 = of_int (file_byte a (Stdlib.( + ) k 3)) in
      of_int (Walk_spec.at a i) = Four.number b0 b1 b2 b3 && 0Z <= b0 && b0 < 256Z && 0Z <= b1 && b1 < 256Z && 0Z <= b2 && b2 < 256Z && 0Z <= b3 && b3 < 256Z} =
  ghost_ (let k = Stdlib.( * ) 4 i in let v = Walk_spec.at a i in
    file_byte_def a k; file_byte_def a (Stdlib.( + ) k 1); file_byte_def a (Stdlib.( + ) k 2); file_byte_def a (Stdlib.( + ) k 3);
    byte_of_def v 0; byte_of_def v 1; byte_of_def v 2; byte_of_def v 3; unsigned_def v;
    let u = unsigned v in let u1 = higher u in let u2 = higher u1 in cut u; cut u1; cut u2; cut (higher u2);
    Four.number_def (of_int (byte_of v 0)) (of_int (byte_of v 1)) (of_int (byte_of v 2)) (of_int (byte_of v 3)))
