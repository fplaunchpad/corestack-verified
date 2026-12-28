(* The whole program: from the characters of the input to the characters of the output, one piece after the other. *)
open Spec
open Questions
open Areas_spec
open Text_spec
module View = Vox_string_view

(* {1 The numbers of a line} *)

let[@inline] (character @ total) (s : string) (i : int) : {v : int | v = at (View.contents s) i} =
  ghost_ (at_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then code (View.get s i) else -1

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (line_end_def (View.contents s) i);
  if i < View.length s && character s i <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* The characters from [i] on, from the last to the first. [l] are those from [here] on. *)
let rec (text_of @ total) (s : string) (i : {i : int | 0 <= i}) (stop : {e : int | i <= e} @ ghost) (here : {a : int | i <= a && a <= stop}) (l : {l : Digits.text | l === chars (View.contents s) here stop}) :
    {l : Digits.text | l === chars (View.contents s) i stop} =
  if here = i then l else begin
    ghost_ (chars_def (View.contents s) (here - 1) stop);
    text_of s i stop (here - 1) (character s (here - 1) :: l)
  end
[@@decreases let i : int = i in let here : int = here in here - i]

(* The numbers found by [Digits.scan] have the last of them first. *)
let rec (gather @ total) (back : int list) (l : Digits.numbers @ ghost) (after : {w : int list | all_numbers l === Some w}) : {o : int list option | o === all_numbers (Digits.onto back l)} =
  ghost_ (Digits.onto_def back l);
  match back with
  | [] -> Some after
  | v :: before -> ghost_ (all_numbers_def (Digits.Number (v, l))); gather before (ghost_ (Digits.Number (v, l))) (v :: after)

let rec (none @ total) (back : int list) (l : {l : Digits.numbers | all_numbers l === None}) : {u : unit | all_numbers (Digits.onto back l) === None} =
  Digits.onto_def back l;
  match back with [] -> () | v :: before -> all_numbers_def (Digits.Number (v, l)); none before (Digits.Number (v, l))

let (numbers_in @ total) (text : Digits.text) : {o : int list option | o === all_numbers (Digits.numbers Digits.Between text)} =
  let s = Digits.scan text in
  ghost_ (Digits.ending_def s.wrong; all_numbers_def Digits.End; all_numbers_def Digits.Wrong);
  if s.wrong then begin ghost_ (none s.back Digits.Wrong); None end else gather s.back (ghost_ Digits.End) []

(* {1 The characters of an answer} *)

let rec (spell @ total) (l : int list) : {t : Digits.text | t === joined l} =
  ghost_ (joined_def l);
  match l with [] -> [10] | v :: later -> (match later with [] -> Digits.write (Bigint.of_int v) [10] | _ -> let rest = spell later in Digits.write (Bigint.of_int v) (32 :: rest))

let (refuse @ total) (l : int list) : {t : Digits.text | t === refusal l} =
  ghost_ (refusal_def l); let rest = spell l in 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 32 :: rest

let (answer_line @ total) (text : Digits.text) : {t : Digits.text | t === line text} =
  let w = numbers_in text in
  let r = said w in
  ghost_ (line_def text; as_text_def r);
  match r with Refused why -> refuse [why] | Numbers l -> spell l

(* {1 The pixels of a map}  [before] has the pixels of the lines above, the last of them first. *)

let[@def] rec behind (l : cell list) (before : cell list) : cell list = match l with [] -> before | c :: later -> behind later (c :: before)

type sums = { tree : Tree.tree; pixels : cell list @@ ghost }
type summed = Stop of int * int | Sums of sums

(* [l] are the pixels of the lines that follow, and [r] what was made of them and those before. *)
let[@def] is_summed (sheds : int) (last : int) (before : cell list) (next : cells) (r : summed) : bool @ ghost = ghost_ (
  match next, r with
  | Bad (at, why), Stop (line, reason) -> at = line && why = reason
  | Cells l, Sums r -> r.pixels === behind l before && Areas.holds_all r.pixels r.tree sheds last 1
  | _ -> false)

type sheds = {n : int | 1 <= n && n <= 1_000_000}
type last = {n : int | 1 <= n && n <= 60}

let rec (sum @ total) (s : string) (sheds : sheds) (last : last) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) (line : int)
    (area : {a : int | 0 <= a && a <= 1_000_000_000_000_000_000})
    (before : {l : cell list | Areas.all_positive l && Areas.whole l = Bigint.of_int area} @ ghost) (tree : {t : Tree.tree | Areas.holds_all before t sheds last 1}) :
    {r : summed | is_summed sheds last before (cells sheds last (numbers (lines_from (View.contents s) i)) line (Bigint.of_int area)) r} =
  let b = ghost_ (View.contents s) in
  ghost_ (lines_from_def b i; numbers_def (lines_from b i); cells_def sheds last (numbers (lines_from b i)) line (Bigint.of_int area));
  if i < View.length s then begin
    let e = end_of s i in
    ghost_ (chars_def b e e);
    let w = numbers_in (text_of s i (ghost_ e) e []) in
    ghost_ (cell_of_def sheds last w);
    match cell_of sheds last w with
    | Wrong why -> let r = Stop (line, why) in ghost_ (is_summed_def sheds last before (Bad (line, why)) r); r
    | Cell c ->
      let all = area + c.area in
      if 1_000_000_000_000_000_000 < all then begin let r = Stop (line, 24) in ghost_ (is_summed_def sheds last before (Bad (line, 24)) r); r end
      else begin
        ghost_ (Areas.room_def before c.area; Areas.all_positive_def (c :: before); Areas.whole_def (c :: before));
        let tree = Areas.add before tree sheds last c in
        let next = if e < View.length s then e + 1 else e in
        ghost_ (lines_from_def b next; numbers_def []);
        let r = sum s sheds last next (line + 1) all (ghost_ (c :: before)) tree in
        ghost_ (
          let later = cells sheds last (numbers (lines_from b next)) (line + 1) (Bigint.of_int all) in
          is_summed_def sheds last (c :: before) later r;
          match later with Bad (at, why) -> is_summed_def sheds last before (Bad (at, why)) r | Cells l -> behind_def (c :: l) before; is_summed_def sheds last before (Cells (c :: l)) r);
        r
      end
  end else begin let r = Sums { tree; pixels = ghost_ before } in ghost_ (behind_def [] before; is_summed_def sheds last before (Cells []) r); r end
[@@decreases let i : int = i in View.length s - i]

let rec (behind_area @ total) (l : cell list) (before : cell list) (k : int) (t : int) (j : int) :
    {u : unit | area_of (behind l before) k t j = Bigint.add (area_of l k t j) (area_of before k t j) && has_pixel (behind l before) k = (has_pixel l k || has_pixel before k)} =
  behind_def l before; area_of_def l k t j; has_pixel_def l k;
  match l with [] -> () | c :: later -> behind_area later (c :: before) k t j; area_of_def (c :: before) k t j; has_pixel_def (c :: before) k

let rec (same_figures @ total) (l : cell list) (k : int) (t : int) (j : int) : {u : unit | figures (behind l []) k t j === figures l k t j} =
  figures_def l k t j; figures_def (behind l []) k t j; figure_def l k t j; figure_def (behind l []) k t j; behind_area l [] k t j; area_of_def [] k t j; has_pixel_def [] k;
  if 1 <= j && j <= 14 then same_figures l k t (j + 1) else ()
[@@decreases let j : int = j in if 1 <= j && j <= 14 then 15 - j else 0]

(* {1 What is still to be written} *)

(* The lines from character [Lines i] on; a text that is ready; the rows of a map from year [t] of watershed [k] on; nothing. *)
type rows = { sums : sums; of_sheds : int; of_last : int; k : int; t : int; cells : cell list @@ ghost }
type work = Lines of int | Ready of Digits.text | Rows of rows | Nothing

let[@def] to_come (b : characters) (w : work) : Digits.text @ ghost = ghost_ (
  match w with
  | Lines i -> answers (lines_from b i)
  | Ready t -> t
  | Rows r -> Areas_spec.rows r.cells r.of_sheds r.of_last r.k r.t
  | Nothing -> [])

let[@def] is_work (b : characters) (w : work) : bool @ ghost = ghost_ (
  match w with
  | Lines i -> 0 <= i && i <= Iarray.length b
  | Rows r ->
    1 <= r.of_sheds && r.of_sheds <= 1_000_000 && 1 <= r.of_last && r.of_last <= 60 && 1 <= r.k && r.k <= r.of_sheds && 1 <= r.t && r.t <= r.of_last
    && r.sums.pixels === behind r.cells [] && Areas.holds_all r.sums.pixels r.sums.tree r.of_sheds r.of_last 1
  | _ -> true)

(* How many pieces are still to come, at most, for an input of [size] characters. *)
let[@def] left (size : int) (w : work) =
  match w with Lines i -> size - i | Ready _ -> 1 | Rows r -> 60 * (r.of_sheds - r.k) + (r.of_last - r.t) + 1 | Nothing -> 0

(* A place is used up by asking for its piece, and the piece comes with the next place. *)
type place = { work : work @@ aliased }
type step = Done | Piece of Digits.text @@ aliased * place

let (map_work @ total) (s : string) : {w : work | is_work (View.contents s) w && to_come (View.contents s) w === map_text (map_of (numbers (lines_from (View.contents s) 0)))} =
  let b = ghost_ (View.contents s) in
  let refused (at : int) (why : int) : {w : work | is_work b w && to_come b w === map_text (No_map (at, why))} =
    let w = Ready (refuse [at; why]) in ghost_ (is_work_def b w; to_come_def b w; map_text_def (No_map (at, why))); w in
  ghost_ (lines_from_def b 0; numbers_def (lines_from b 0); map_of_def (numbers (lines_from b 0)));
  if View.length s = 0 then refused 1 20
  else begin
    let e = end_of s 0 in
    ghost_ (chars_def b e e);
    let next = if e < View.length s then e + 1 else e in
    ghost_ (lines_from_def b next; numbers_def []);
    match numbers_in (text_of s 0 (ghost_ e) e []) with
    | None -> refused 1 1
    | Some [sheds; last] ->
      if sheds < 1 || 1_000_000 < sheds || last < 1 || 60 < last then refused 1 20
      else begin
        ghost_ (Areas.empty_entries sheds last 1; Areas.all_positive_def []; Areas.whole_def []);
        let r = sum s sheds last next 2 0 (ghost_ []) Tree.Leaf in
        let after = ghost_ (cells sheds last (numbers (lines_from b next)) 2 0Z) in
        ghost_ (is_summed_def sheds last [] after r);
        match r with
        | Stop (at, why) -> refused at why
        | Sums sums ->
          let l = ghost_ (match after with Cells l -> l | Bad _ -> []) in
          let w = Rows { sums; of_sheds = sheds; of_last = last; k = 1; t = 1; cells = ghost_ l } in
          ghost_ (is_work_def b w; to_come_def b w; map_text_def (Map (sheds, last, l)));
          w
      end
    | _ -> refused 1 20
  end

(* The first place: all of the output is to come. *)
let (first @ total) (c : command) (s : string) : {p : place | is_work (View.contents s) p.work && to_come (View.contents s) p.work === output c (View.contents s)} @ unique =
  ghost_ (output_def c (View.contents s));
  match c with
  | Answers -> ghost_ (is_work_def (View.contents s) (Lines 0); to_come_def (View.contents s) (Lines 0)); { work = Lines 0 }
  | Areas -> { work = map_work s }

let[@def] row_after (r : rows) : work =
  if r.t < r.of_last then Rows { r with t = r.t + 1 } else if r.k < r.of_sheds then Rows { r with k = r.k + 1; t = 1 } else Nothing

(* What was to come is the piece and what is to come after it. After each piece there is less, and nothing is lost at the end. *)
let (next @ total) (s : string) (p : {p : place | is_work (View.contents s) p.work} @ unique) :
    {r : step | match r with
      | Done -> to_come (View.contents s) p.work === []
      | Piece (t, later) -> to_come (View.contents s) p.work === append t (to_come (View.contents s) later.work) && is_work (View.contents s) later.work
          && 0 <= left (Iarray.length (View.contents s)) later.work && left (Iarray.length (View.contents s)) later.work < left (Iarray.length (View.contents s)) p.work} @ unique =
  let b = ghost_ (View.contents s) in
  let w = p.work in
  ghost_ (is_work_def b w; to_come_def b w; left_def (Iarray.length b) w);
  match w with
  | Nothing -> Done
  | Ready t -> ghost_ (is_work_def b Nothing; to_come_def b Nothing; left_def (Iarray.length b) Nothing; append_none t); Piece (t, { work = Nothing })
  | Lines i ->
    ghost_ (lines_from_def b i; answers_def (lines_from b i));
    if i < View.length s then begin
      let e = end_of s i in
      ghost_ (chars_def b e e);
      let t = answer_line (text_of s i (ghost_ e) e []) in
      let next = if e < View.length s then e + 1 else e in
      ghost_ (lines_from_def b next; answers_def []; is_work_def b (Lines next); to_come_def b (Lines next); left_def (Iarray.length b) (Lines next));
      Piece (t, { work = Lines next })
    end else Done
  | Rows r ->
    let k = r.k in let t = r.t in
    let figures = Areas.figures_of (ghost_ r.sums.pixels) r.sums.tree r.of_sheds r.of_last k t in
    let text = spell (k :: t :: figures) in
    let after = row_after r in
    ghost_ (same_figures r.cells k t 1; row_def r.cells k t; rows_def r.cells r.of_sheds r.of_last k t; rows_def r.cells r.of_sheds r.of_last k (t + 1);
      rows_def r.cells r.of_sheds r.of_last (k + 1) 1; row_after_def r; is_work_def b after; to_come_def b after; left_def (Iarray.length b) after);
    Piece (text, { work = after })
