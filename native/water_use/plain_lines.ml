(* The characters and the lines a second time: what each character of the input does, where each figure stands in the
   output, and that its characters are read back as the same number. *)
open Values
open Water_spec
open Format
open Program
open Plain_input
open Plain_words

(* {1 Characters}  [c] is the next one. Before it stood a blank or nothing, or a minus, or digits of this size. *)

let[@def] clipped (minus : bool) (size : Bigint.t) (v : int) =
  let s = if minus then Bigint.sub 0Z size else size in
  if Bigint.( < ) s (-4_611_686_018_427_387_904Z) then v = -4_611_686_018_427_387_904
  else if Bigint.( < ) 4_611_686_018_427_387_903Z s then v = 4_611_686_018_427_387_903 else Bigint.of_int v = s

let[@def] character_says (before : Digits.at) (c : int) (rest : Digits.text) (v : int) = ghost_ (
  let all = Digits.numbers before (c :: rest) in
  match c with
  | 9 | 10 | 13 | 32 -> (match before with
      | Between -> all === Digits.numbers Between rest
      | Minus -> all === Digits.Wrong
      | Digits (minus, size) -> not (clipped minus size v) || all === Digits.Number (v, Digits.numbers Between rest))
  | 45 -> (match before with Between -> all === Digits.numbers Minus rest | _ -> all === Digits.Wrong)
  | _ ->
    if c < 48 || 57 < c then all === Digits.Wrong
    else all === (match before with
      | Between -> Digits.numbers (Digits (false, Bigint.of_int (c - 48))) rest
      | Minus -> Digits.numbers (Digits (true, Bigint.of_int (c - 48))) rest
      | Digits (minus, size) -> Digits.numbers (Digits (minus, Bigint.add (Bigint.mul 10Z size) (Bigint.of_int (c - 48)))) rest))

let[@def] end_says (before : Digits.at) (v : int) = ghost_ (
  match before with
  | Between -> Digits.numbers before [] === Digits.End
  | Minus -> Digits.numbers before [] === Digits.Wrong
  | Digits (minus, size) -> not (clipped minus size v) || Digits.numbers before [] === Digits.Number (v, Digits.End))

let (character_law @ total) (before : Digits.at) (c : int) (rest : Digits.text) (v : int) : {u : unit | character_says before c rest v && end_says before v} =
  ghost_ (character_says_def before c rest v; end_says_def before v; Digits.numbers_def before (c :: rest); Digits.numbers_def before [];
    Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c;
    match before with
    | Digits (minus, size) -> clipped_def minus size v; Digits.Size.nearest_def minus size; Digits.Size.longer_def size c
    | _ -> Digits.Size.longer_def 0Z c)

(* The numbers of the text are those of the array, one by one, and [wrong] says whether they end at something else. *)
let[@def] rec number_at (l : Digits.numbers) (j : int) : int option =
  match l with Digits.End | Digits.Wrong -> None | Digits.Number (v, later) -> if j = 0 then Some v else number_at later (j - 1)
let[@def] rec ends_wrong (l : Digits.numbers) = match l with Digits.End -> false | Digits.Wrong -> true | Digits.Number (_, later) -> ends_wrong later

let rec (array_law @ total) (a : int iarray) (wrong : bool) (from : {f : int | 0 <= f}) (l : {l : Digits.numbers | Digits.are_in a wrong from l}) (j : {j : int | 0 <= j}) :
    {u : unit | ends_wrong l = wrong && from <= Iarray.length a && (match number_at l j with Some v -> j < Iarray.length a - from && item a (from + j) = v | None -> Iarray.length a - from <= j)} =
  ghost_ (Digits.are_in_def a wrong from l; number_at_def l j; ends_wrong_def l;
    match l with Digits.End | Digits.Wrong -> () | Digits.Number (_, later) -> array_law a wrong (from + 1) later (if j = 0 then 0 else j - 1))

(* {1 A line of the output is read back} *)

let[@def] rec listed (l : int list) : Digits.numbers = match l with [] -> Digits.End | v :: later -> Digits.Number (v, listed later)

let rec (tail_law @ total) (l : int list) : {u : unit | Digits.numbers Between (tail l) === listed l && (match tail l with c :: _ -> c = 32 || (c = 10 && l === []) | [] -> false)} =
  ghost_ (tail_def l; listed_def l; Digits.blank_def 32; Digits.blank_def 10;
    match l with
    | [] -> Digits.numbers_def Between [10]; Digits.numbers_def Between []
    | v :: later ->
      tail_law later; let rest = tail later in
      Digits.numbers_def Between (32 :: Digits.written (Bigint.of_int v) rest);
      (match rest with c :: more -> Digits.read_back v c more; Digits.numbers_def Between rest | [] -> ()))

(* A line has one line end, and it is the last character. *)
let[@def] rec one_line (t : Digits.text) = match t with [] -> false | c :: later -> if c = 10 then (match later with [] -> true | _ -> false) else one_line later

let rec (digits_in_line @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : {r : Digits.text | one_line r}) : {u : unit | one_line (Digits.digits v rest)} =
  ghost_ (Digits.digits_def v rest;
    let last = Bigint.modulo v 10Z in
    let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
    one_line_def (c :: rest); if Bigint.( < ) v 10Z then () else digits_in_line (Bigint.div v 10Z) (c :: rest))
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let rec (tail_one_line @ total) (l : int list) : {u : unit | one_line (tail l)} =
  ghost_ (tail_def l; one_line_def (tail l);
    match l with
    | [] -> one_line_def [10]; ()
    | v :: later -> tail_one_line later; let rest = tail later in let b = Bigint.of_int v in
      Digits.written_def b rest; digits_in_line (if v < 0 then Bigint.neg b else b) rest; one_line_def (Digits.written b rest); one_line_def (32 :: Digits.written b rest))

(* {1 The lines of a page} *)

let[@def] rec nth_page (l : line list list) (c : int) : line list option = match l with [] -> None | x :: later -> if c = 0 then Some x else nth_page later (c - 1)
let[@def] rec nth_line (l : line list) (c : int) : line option = match l with [] -> None | x :: later -> if c = 0 then Some x else nth_line later (c - 1)

(* A year has twelve lines, in this order. *)
let[@def] title (m : int) =
  match m with 0 -> "year" | 1 -> "aet" | 2 -> "pet" | 3 -> "g" | 4 -> "gpp" | 5 -> "mai" | 6 -> "rwdi" | 7 -> "wue" | 8 -> "gpp_mean" | 9 -> "mai_mean" | 10 -> "rwdi_mean" | _ -> "wue_mean"

let[@def] of_row (n : int) (a : row) (q : int) = if 0 <= q && q < n then Some (item a q) else None
let[@def] alone (v : int) (q : int) = if q = 0 then Some v else None

(* Number [q] of line [m]. *)
let[@def] figure (year : int) (r : year_result) (m : int) (q : int) =
  match m with
  | 0 -> alone year q | 1 -> alone r.aet_total q | 2 -> alone r.pet_total q
  | 3 -> of_row 14 r.g14 q | 4 -> of_row 12 r.gpp12 q | 5 -> of_row 12 r.mai12 q | 6 -> of_row 12 r.rwdi12 q | 7 -> of_row 12 r.wue12 q
  | 8 -> alone r.gpp_mean q | 9 -> alone r.mai_mean q | 10 -> alone r.rwdi_mean q | _ -> alone r.wue_mean q

let[@def] line_is (l : line option) (name : string) (n : int option) (q : int) = ghost_ (match l with Some l -> l.name === name && nth_number l.numbers q === n | None -> false)

let[@def] no_line (l : line option) = match l with None -> true | Some _ -> false

(* The page has a line for its number, two for the drought, and twelve for each year, number [j] of which is
   [first] + [j]. Or it has its number and "refused". After these there is no line. *)
let[@def] page_says (p : line list) (number : int) (first : int) (r : answer option) (j : int) (m : int) (q : int) = ghost_ (
  line_is (nth_line p 0) "pixel" (alone number q) q
  && (match r with
      | None -> line_is (nth_line p 1) "refused" None q && no_line (nth_line p 2)
      | Some r ->
        line_is (nth_line p 1) "return_period" (alone r.return_period q) q && line_is (nth_line p 2) "intensity" (alone r.drought_intensity q) q
        && (match nth_result r.all j with
            | Some s -> line_is (nth_line p (3 + 12 * j + m)) (title m) (figure (first + j) s m q) q
            | None -> (0 < j && (match nth_result r.all (j - 1) with None -> true | Some _ -> false)) || no_line (nth_line p (3 + 12 * j)))))

(* No message when every pixel of the text has its page. Otherwise one line with the two numbers. *)
let[@def] message_says (m : line list) (whole : bool) (stop : int) (all : int) (q : int) = ghost_ (
  if whole then no_line (nth_line m 0)
  else line_is (nth_line m 0) "the input ends or is no pixel; numbers used, and numbers in the text:" (match q with 0 -> Some stop | 1 -> Some all | _ -> None) q && no_line (nth_line m 1))

type few = {j : int | 0 <= j && j <= 1_000_000_000}
type twelve = {m : int | 0 <= m && m < 12}

let rec (places_law @ total) (a : row) (n : {n : int | n = 12 || n = 14}) (k : {k : int | 0 <= k && k <= n}) (q : few) : {u : unit | nth_number (places a n k) q === (if q < n - k then Some (item a (k + q)) else None)} =
  ghost_ (places_def a n k; nth_number_def (places a n k) q; if k < n && 0 < q then places_law a n (k + 1) (q - 1); ())
[@@decreases let k : int = k in let n : int = n in n - k]

let (message_law @ total) (whole : bool) (stop : int) (all : int) (q : few) : {u : unit | message_says (notice whole stop all) whole stop all q} =
  ghost_ (let m = notice whole stop all in notice_def whole stop all; message_says_def m whole stop all q; nth_line_def m 0; nth_line_def m 1;
    let l = nth_line m 0 in line_is_def l "the input ends or is no pixel; numbers used, and numbers in the text:" (match q with 0 -> Some stop | 1 -> Some all | _ -> None) q; no_line_def l; no_line_def (nth_line m 1);
    nth_line_def [] 0; nth_number_def [stop; all] q; nth_number_def [all] (q - 1); nth_number_def [] (q - 2))

let (alone_law @ total) (v : int) (q : few) : {u : unit | nth_number [v] q === alone v q} = ghost_ (nth_number_def [v] q; nth_number_def [] (q - 1); alone_def v q)

let (twelve_lines @ total) (l0 : line) (l1 : line) (l2 : line) (l3 : line) (l4 : line) (l5 : line) (l6 : line) (l7 : line) (l8 : line) (l9 : line) (l10 : line) (l11 : line)
    (after : line list) (i : {i : int | 0 <= i}) :
    {u : unit | nth_line (l0 :: l1 :: l2 :: l3 :: l4 :: l5 :: l6 :: l7 :: l8 :: l9 :: l10 :: l11 :: after) i === (if i = 0 then Some l0 else if i = 1 then Some l1 else if i = 2 then Some l2 else if i = 3 then Some l3 else if i = 4 then Some l4 else if i = 5 then Some l5 else if i = 6 then Some l6 else if i = 7 then Some l7 else if i = 8 then Some l8 else if i = 9 then Some l9 else if i = 10 then Some l10 else if i = 11 then Some l11 else nth_line after (i - 12))} =
  ghost_ (let t11 = l11 :: after in let t10 = l10 :: t11 in let t9 = l9 :: t10 in let t8 = l8 :: t9 in let t7 = l7 :: t8 in let t6 = l6 :: t7 in let t5 = l5 :: t6 in let t4 = l4 :: t5 in let t3 = l3 :: t4 in let t2 = l2 :: t3 in let t1 = l1 :: t2 in let t0 = l0 :: t1 in
    nth_line_def t0 (i - 0); nth_line_def t1 (i - 1); nth_line_def t2 (i - 2); nth_line_def t3 (i - 3); nth_line_def t4 (i - 4); nth_line_def t5 (i - 5); nth_line_def t6 (i - 6); nth_line_def t7 (i - 7); nth_line_def t8 (i - 8); nth_line_def t9 (i - 9); nth_line_def t10 (i - 10); nth_line_def t11 (i - 11))

let rec (year_law @ total) (year : int) (l : year_result list) (j : few) (m : twelve) (q : few) :
    {u : unit | match nth_result l j with
      | Some s -> line_is (nth_line (year_lines year l) (12 * j + m)) (title m) (figure (year + j) s m q) q
      | None -> (0 < j && (match nth_result l (j - 1) with None -> true | Some _ -> false)) || no_line (nth_line (year_lines year l) (12 * j))} =
  ghost_ (year_lines_def year l; nth_result_def l j; nth_result_def l (j - 1);
    match l with
    | [] -> nth_line_def [] (12 * j); no_line_def (nth_line [] (12 * j))
    | r :: later ->
      let after = year_lines (year + 1) later in
      let both (i : {i : int | 0 <= i}) : {u : unit | nth_line (year_lines year l) i === (
          if i = 0 then Some { name = "year"; numbers = [year] } else if i = 1 then Some { name = "aet"; numbers = [r.aet_total] } else if i = 2 then Some { name = "pet"; numbers = [r.pet_total] }
          else if i = 3 then Some { name = "g"; numbers = places r.g14 14 0 } else if i = 4 then Some { name = "gpp"; numbers = places r.gpp12 12 0 }
          else if i = 5 then Some { name = "mai"; numbers = places r.mai12 12 0 } else if i = 6 then Some { name = "rwdi"; numbers = places r.rwdi12 12 0 }
          else if i = 7 then Some { name = "wue"; numbers = places r.wue12 12 0 } else if i = 8 then Some { name = "gpp_mean"; numbers = [r.gpp_mean] }
          else if i = 9 then Some { name = "mai_mean"; numbers = [r.mai_mean] } else if i = 10 then Some { name = "rwdi_mean"; numbers = [r.rwdi_mean] }
          else if i = 11 then Some { name = "wue_mean"; numbers = [r.wue_mean] } else nth_line after (i - 12))} =
        twelve_lines { name = "year"; numbers = [year] } { name = "aet"; numbers = [r.aet_total] } { name = "pet"; numbers = [r.pet_total] }
          { name = "g"; numbers = places r.g14 14 0 } { name = "gpp"; numbers = places r.gpp12 12 0 } { name = "mai"; numbers = places r.mai12 12 0 }
          { name = "rwdi"; numbers = places r.rwdi12 12 0 } { name = "wue"; numbers = places r.wue12 12 0 }
          { name = "gpp_mean"; numbers = [r.gpp_mean] } { name = "mai_mean"; numbers = [r.mai_mean] } { name = "rwdi_mean"; numbers = [r.rwdi_mean] } { name = "wue_mean"; numbers = [r.wue_mean] } after i in
      both (12 * j + m);
      if j = 0 then begin
        line_is_def (nth_line (year_lines year l) m) (title m) (figure year r m q) q; title_def m; figure_def year r m q;
        places_law r.g14 14 0 q; places_law r.gpp12 12 0 q; places_law r.mai12 12 0 q; places_law r.rwdi12 12 0 q; places_law r.wue12 12 0 q;
        of_row_def 14 r.g14 q; of_row_def 12 r.gpp12 q; of_row_def 12 r.mai12 q; of_row_def 12 r.rwdi12 q; of_row_def 12 r.wue12 q;
        alone_law year q; alone_law r.aet_total q; alone_law r.pet_total q; alone_law r.gpp_mean q; alone_law r.mai_mean q; alone_law r.rwdi_mean q; alone_law r.wue_mean q
      end else begin year_law (year + 1) later (j - 1) m q; both (12 * j); nth_result_def later (j - 2) end)

let (page_law @ total) (number : int) (first : int) (r : answer option) (j : few) (m : twelve) (q : few) : {u : unit | page_says (lines number first r) number first r j m q} =
  ghost_ (let p = lines number first r in
    lines_def number first r; page_says_def p number first r j m q;
    let at (i : {i : int | 0 <= i}) (p : line list) : {u : unit | nth_line p i === (match p with [] -> None | x :: later -> if i = 0 then Some x else nth_line later (i - 1))} = nth_line_def p i in
    let is (l : line option) (n : string) (v : int option) : {u : unit | line_is l n v q = (match l with Some l -> l.name === n && nth_number l.numbers q === v | None -> false)} = line_is_def l n v q in
    at 0 p; at 1 p; at 2 p; alone_law number q;
    is (nth_line p 0) "pixel" (alone number q);
    match r with
    | None ->
      let one = { name = "refused"; numbers = [] } in
      at 0 [one]; at 1 [one]; at 0 []; nth_number_def [] q; is (nth_line p 1) "refused" None; no_line_def (nth_line p 2)
    | Some r ->
      let years = year_lines first r.all in
      let two = { name = "return_period"; numbers = [r.return_period] } in let three = { name = "intensity"; numbers = [r.drought_intensity] } in
      let last = three :: years in let rest = two :: last in
      at 0 rest; at 1 rest; at 0 last; alone_law r.return_period q; alone_law r.drought_intensity q;
      is (nth_line p 1) "return_period" (alone r.return_period q); is (nth_line p 2) "intensity" (alone r.drought_intensity q);
      let i = 12 * j + m in
      at (3 + i) p; at (2 + i) rest; at (1 + i) last; at (3 + 12 * j) p; at (2 + 12 * j) rest; at (1 + 12 * j) last;
      year_law first r.all j m q)
