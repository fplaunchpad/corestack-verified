(* What the program itself returns, in the words of [plain.ml] and [refusal.ml]. *)
open Values
open Borrow_iarray
open Area_spec
open Tables
open Format
open Program

(* {1 Which row is which} *)

let rec (piece_at @ total) (p : grid) (size : size) (g : grid iarray) (i : {i : int | 0 <= i}) (j : {j : int | i <= j && j < Iarray.length g && j <= 1_000})
    (k : {k : int | cuts p size g i k && 0 <= k && k <= 2_000_000_000_000_000_000}) (e : {e : int | Room.ends (j - i) size k e && 0 <= e && e <= 1_000_000_000_000_000_000}) :
    {u : unit | Vox_iarray.at g j === Some (Vox_iarray.slice p e (e + size))} =
  cuts_def p size g i k; Room.ends_def (j - i) size k e;
  if i = j then () else begin Room.one (j - i) size k e; piece_at p size g (i + 1) j (k + size) e end
[@@decreases let j : int = j in let i : int = i in j - i]

(* Row [r] of the ids is row [r] of all, and row [r] of map [m] is row [(m + 1) * h + r]. *)
let (rows_say @ total) (j : job) (rows : {g : grid | Iarray.length g <= 1_000_000_000_000_000_000 && shape_ok j g}) (x : {x : input | is_input j rows x}) (m : {m : int | 0 <= m && m < j.k}) (r : {r : int | 0 <= r && r < j.h})
    (e : {e : int | Bigint.of_int e = Bigint.add (Bigint.mul (Bigint.of_int (m + 1)) (Bigint.of_int j.h)) (Bigint.of_int r)}) :
    {u : unit | Iarray.length x.ids = j.h && Vox_iarray.at x.ids r === Vox_iarray.at rows r
      && (match Vox_iarray.at x.maps m with Some g -> Iarray.length g = j.h && Vox_iarray.at g r === Vox_iarray.at rows e | None -> false)} =
  let h = j.h in let k = j.k in let n = Iarray.length rows in let start = e - r in
  shape_ok_def j rows; is_input_def j rows x; Room.ends_def (k + 1) h 0 n; Room.ends_def m h h start;
  Room.one (k + 1) h 0 n;
  (() : {u : unit | Bigint.( <= ) (Bigint.mul (Bigint.of_int (m + 2)) (Bigint.of_int h)) (Bigint.mul (Bigint.of_int (k + 1)) (Bigint.of_int h))});
  (() : {u : unit | 0 <= start && start + h <= n});
  piece_at rows h x.maps 0 m h start;
  Vox_iarray.slice_length rows 0 h; Vox_iarray.slice_read rows 0 h r; Vox_iarray.slice_length rows start (start + h); Vox_iarray.slice_read rows start (start + h) r

(* {1 The answer} *)

(* The arguments of an entry that are refused. *)
let[@def] bad_choice (c : choice) = match c with Ever_cropped y | Intensity (y, _) -> y < 2017 || y > 2036 | Ever_classes (n, _) -> n < 1 || n > 20 | _ -> false

let[@def] bad_shape (j : job) (rows : grid) =
  (match j.form with Entry c -> bad_choice c | Any_table _ -> false) || j.k < 1 || j.k > 20 || j.h < 1 || j.h > 1_000_000
  || not (Bigint.mul (Bigint.of_int j.h) (Bigint.add (Bigint.of_int j.k) 1Z) = Bigint.of_int (Iarray.length rows))

(* Nothing comes only when the header does not fit the rows, or when a number is out of its range. Else there is
   a result for each watershed, and for the watershed [k] it is what the rule says, and what the entry says. *)
let[@def] told (j : job) (rows : grid) (r : result) (why : Refusal.wrong option) (k : int) (look : Refusal.wrong) : bool @ ghost = ghost_ (
  match r.sheet, r.input with
  | None, None -> bad_shape j rows
  | None, Some x -> not (bad_shape j rows) && is_input j rows x && (match why with Some w -> Refusal.is_wrong x w | None -> false)
  | Some _, None -> false
  | Some s, Some x ->
    not (bad_shape j rows) && is_input j rows x && not (Refusal.is_wrong x look) && Iarray.length s.whole = j.w
    && (k < 1 || j.w < k || (Plain.whole_tells x k s.whole && Plain.rule_tells_all x k x.figures s.columns
        && (match j.form with Entry c -> Plain.tell_all x k (Plain.lines c) s.columns | Any_table _ -> true))))

let (tell @ total) (j : job) (rows : grid) (r : {r : result | is_result j rows r.sheet r.input}) (k : int) (look : Refusal.wrong) :
    {why : Refusal.wrong option | told j rows r why k look} @ ghost = ghost_ (
  is_result_def j rows r.sheet r.input; bad_shape_def j rows; form_ok_def j.form; shape_ok_def j rows; (let h = j.h in let n = j.k + 1 in Room.ends_def n h 0 (Iarray.length rows));
  (match j.form with Entry c -> bad_choice_def c; choice_ok_def c | Any_table _ -> ());
  let why = (match r.sheet, r.input with
    | None, Some x -> is_answer_def x r.sheet; Some (Refusal.what_is_wrong x)
    | _ -> None) in
  told_def j rows r why k look;
  (match r.sheet, r.input with
    | Some s, Some x ->
      is_answer_def x r.sheet; accepted_def x; table_ok_def x; is_sheet_def x s; is_input_def j rows x; Refusal.nothing_wrong x look;
      if 1 <= k && k <= j.w then begin
        Says.whole_says x s k; Says.figures_say x 200 x.figures s.columns k;
        table_of_def j.form x.fill x.figures;
        match j.form with
        | Entry c -> Entries.entry_ok_def x c; Entries.entry_tells x c s.columns k
        | Any_table _ -> ()
      end else ()
    | _ -> ());
  why)

type told_result = { found : result; why : Refusal.wrong option @@ ghost }

(* The program for rows, with all of this for its own result, any watershed and any place to look for something wrong. *)
let run_told (j : job) (rows : grid) (k : int) (look : Refusal.wrong) : {t : told_result | is_result j rows t.found.sheet t.found.input && told j rows t.found t.why k look} =
  let r = run j rows in
  { found = r; why = tell j rows r k look }

(* {1 The files, by number and place} *)

(* Which number stands for which entry, and where the five parts of the grid stand: said for what is read. *)
let (header_says @ total) (w : int) (h : int) (d : int) (k : int) (areas : int list) :
    {u : unit |
      (let after = w :: h :: d :: k :: areas in
       read_job (31 :: after) === Read { form = Entry Streams; w; h; d; k; areas } && read_job (201 :: after) === Read { form = Entry Forest_gain; w; h; d; k; areas } && read_job (208 :: after) === Read { form = Entry Forest_edge; w; h; d; k; areas }
       && read_job (211 :: after) === Read { form = Entry Trees_in_shrubs; w; h; d; k; areas } && read_job (241 :: after) === Read { form = Entry Soil; w; h; d; k; areas }
       && read_job (214 :: 1 :: after) === Read { form = Entry Density; w; h; d; k; areas } && read_job (214 :: 2 :: after) === Read { form = Entry Height; w; h; d; k; areas } && read_job (214 :: 3 :: after) === Read { form = Entry Tree_change; w; h; d; k; areas })} =
  let after = w :: h :: d :: k :: areas in
  read_job_def (31 :: after); read_form_def (31 :: after); read_job_def (201 :: after); read_form_def (201 :: after); read_job_def (208 :: after); read_form_def (208 :: after); read_job_def (211 :: after); read_form_def (211 :: after); read_job_def (241 :: after); read_form_def (241 :: after); read_job_def (214 :: 1 :: after); read_form_def (214 :: 1 :: after); read_job_def (214 :: 2 :: after); read_form_def (214 :: 2 :: after); read_job_def (214 :: 3 :: after); read_form_def (214 :: 3 :: after)

(* The number at place [i] of a line, from 0 on. *)
let[@def] rec nth (l : int list) (i : int) : int option = match l with [] -> None | v :: later -> if i = 0 then Some v else nth later (i - 1)

let[@def] rec figure_at (l : column list) (i : int) : column option = match l with [] -> None | o :: later -> if i = 0 then Some o else figure_at later (i - 1)

let rec (four_at @ total) (l : column list) (k : int) (i : {i : int | 0 <= i && i <= 1_000}) :
    {u : unit | match figure_at l i with
      | None -> nth (four_each l k) (4 * i) === None
      | Some o -> nth (four_each l k) (4 * i) === Some (Values.item o.area (k - 1)) && nth (four_each l k) (4 * i + 1) === Some (Values.item o.opened (k - 1))
        && nth (four_each l k) (4 * i + 2) === Some (Values.item o.under (k - 1)) && nth (four_each l k) (4 * i + 3) === Some (Values.item o.share (k - 1))} =
  let f = four_each l k in
  figure_at_def l i; four_each_def l k; nth_def f (4 * i);
  match l with
  | [] -> ()
  | o :: later ->
    let rest = four_each later k in
    let d = Values.item o.share (k - 1) :: rest in let c = Values.item o.under (k - 1) :: d in let b = Values.item o.opened (k - 1) :: c in
    nth_def f (4 * i + 0); nth_def b (4 * i + -1); nth_def c (4 * i + -2); nth_def d (4 * i + -3);
    nth_def f (4 * i + 1); nth_def b (4 * i + 0); nth_def c (4 * i + -1); nth_def d (4 * i + -2);
    nth_def f (4 * i + 2); nth_def b (4 * i + 1); nth_def c (4 * i + 0); nth_def d (4 * i + -1);
    nth_def f (4 * i + 3); nth_def b (4 * i + 2); nth_def c (4 * i + 1); nth_def d (4 * i + 0);
    if i = 0 then () else four_at later k (i - 1)
[@@decreases let i : int = i in i]

(* A line has the watershed, its area, and then the area, what is open, the area below and the share of figure [i]. *)
let (line_says @ total) (s : sheet) (k : int) (i : {i : int | 0 <= i && i < 1_000}) :
    {u : unit | nth (line s k) 0 === Some k && nth (line s k) 1 === Some (Values.item s.whole (k - 1))
      && (match figure_at s.columns i with
          | None -> true
          | Some o -> nth (line s k) (4 * i + 2) === Some (Values.item o.area (k - 1)) && nth (line s k) (4 * i + 3) === Some (Values.item o.opened (k - 1))
            && nth (line s k) (4 * i + 4) === Some (Values.item o.under (k - 1)) && nth (line s k) (4 * i + 5) === Some (Values.item o.share (k - 1)))} =
  let l = line s k in let after = four_each s.columns k in let b = Values.item s.whole (k - 1) :: after in
  line_def s k; nth_def l 0; nth_def l 1; nth_def b 0;
  nth_def l (4 * i + 2); nth_def b (4 * i + 1); nth_def l (4 * i + 3); nth_def b (4 * i + 2); nth_def l (4 * i + 4); nth_def b (4 * i + 3); nth_def l (4 * i + 5); nth_def b (4 * i + 4);
  four_at s.columns k i
