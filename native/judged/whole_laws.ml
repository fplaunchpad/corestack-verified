(* All of OUT and all of the page: that the program gives them, and what their bytes and characters are, read back in other words than they are written. *)
open Place
open Input_spec
open Input
open Rule_spec
open Output_spec
open Cells
open Program
open Read_laws
open Figure_laws
open Line_laws

(* {1 From the bytes of the input to all that is written} *)

let rec (lines_positive @ total) (l : line list) : {u : unit | Bigint.( <= ) 0Z (lines_in l)} = lines_in_def l; match l with [] -> () | _ :: later -> lines_positive later
let rec (all_lines_said @ total) (b : accepted @ ghost) (m : {m : made | is_made b m}) (t : {t : told | is_place b t.q} @ unique) (l : {l : line list | l === left b t.q} @ ghost) : {o : int list | o === text l} =
  ghost_ (text_def l; lines_in_def l);
  match next_line (ghost_ b) m t with
  | Nothing -> []
  | Says (chars, later) ->
    let rest = ghost_ (match l with [] -> [] | _ :: rest -> rest) in
    ghost_ (lines_positive rest; match l with [] -> () | x :: _ -> Texts.line_after x (text rest));
    Words.append chars (all_lines_said (ghost_ b) m later (ghost_ rest))
[@@decreases let n = lines_in l in if Bigint.( < ) n 0Z then 0Z else n]
let rec (all_numbers_given @ total) (s : string) (b : {b : accepted | b === View.contents s} @ ghost) (m : {m : made | is_made b m}) (t : {t : Program.spot | is_spot b t} @ unique)
    (i : {i : int | i = t.i && 0 <= i && i <= 2 * pixels b} @ ghost) : {o : int list | o === items_from b i} =
  ghost_ (items_from_def b i; accepted_is b);
  match next_number s (ghost_ b) m t with
  | Done -> []
  | Bytes (l, later) -> Words.append l (all_numbers_given s (ghost_ b) m later (ghost_ (i + 1)))
[@@decreases let i : int = i in let n : int = pixels b in if i <= 2 * n && 0 <= i && n <= 16_777_216 then 2 * n - i else 0]

type output = { page_ : int list; out_ : int list }
(* What is written, in the words of the other laws. For an accepted file the page is its lines one behind the other, of which line_laws.ml says what each
   has, and nothing of a refusal. For a refused one it is "refused" and the reason, letter by letter, and OUT has no byte. Refusal_laws.refused_told and
   first_told say which reason it is. *)
let[@def] second (b : bytes) (page_ : int list) (out_ : int list) : bool @ ghost = ghost_ (match refused b with
  | None -> page_ === Page_laws.one_by_one (all_lines b)
  | Some why -> out_ === [] && page_ === Words.append (Page_laws.letters [18; 5; 6; 21; 19; 5; 4]) (32 :: Words.append (Page_laws.letters (Page_laws.reason_letters why)) (Page_laws.rest_of_line why)))
let (second_told @ total) (b : bytes) : {u : unit | second b (page b) (out b)} =
  second_def b (page b) (out b); page_def b; out_def b; Refusal_laws.said_names b; match refused b with None -> Page_laws.page_told b | Some why -> Page_laws.refusal_told why

(* The contract of the whole program: asked in this order until there is no more, it gives the page and the bytes of OUT of the definition, and nothing
   else. This is [second], what the other laws say of it. The runner asks in the same way, and makes the arrays [r]. *)
let (everything @ total) (s : string) (r : {r : rooms | has_room (plan s) r}) : {o : output | o.page_ === page (View.contents s) && o.out_ === out (View.contents s) && second (View.contents s) o.page_ o.out_} =
  let b = ghost_ (View.contents s) in ghost_ (page_def b; out_def b; second_told b);
  let a = answer_of s (plan s) r in ghost_ (right_def b a);
  match a with
  | Refused why -> { page_ = refusal why; out_ = [] }
  | Made m ->
    ghost_ (is_made_def b m; accepted_is b; left_def b (Head 0));
    let out_ = all_numbers_given s (ghost_ b) m (first_number (ghost_ b)) (ghost_ 0) in
    { page_ = all_lines_said (ghost_ b) m (first_line (ghost_ b)) (ghost_ (head_from b 0)); out_ }

(* {1 The bytes of OUT} *)

let[@def] rec bytes_in (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (bytes_in later)
let[@def] rec nth (l : int list) (i : Bigint.t) : int = match l with [] -> -1 | v :: later -> if Bigint.equal i 0Z then v else nth later (Bigint.sub i 1Z)
(* The number in the four bytes from [i] on, the last one with the sign, and that they are bytes. *)
let[@def] number_there (l : int list) (i : Bigint.t) = ((Says.top (nth l (Bigint.add i 3Z)) * 256 + nth l (Bigint.add i 2Z)) * 256 + nth l (Bigint.add i 1Z)) * 256 + nth l i
let[@def] is_byte (v : int) = 0 <= v && v <= 255
let[@def] bytes_there (l : int list) (i : Bigint.t) = is_byte (nth l i) && is_byte (nth l (Bigint.add i 1Z)) && is_byte (nth l (Bigint.add i 2Z)) && is_byte (nth l (Bigint.add i 3Z))

let (one_more @ total) (v : int) (l : int list) (i : {i : Bigint.t | Bigint.( < ) 0Z i}) : {u : unit | nth (v :: l) i = nth l (Bigint.sub i 1Z) && nth (v :: l) 0Z = v} = nth_def (v :: l) i; nth_def (v :: l) 0Z
let (after_four @ total) (v : {v : int | -2_147_483_648 <= v && v <= 2_147_483_647}) (l : int list) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | let w = Words.append (four v) l in bytes_in w = Bigint.add 4Z (bytes_in l) && nth w (Bigint.add i 4Z) = nth l i && number_there w 0Z = v && bytes_there w 0Z} =
  four_def v; let u = if v < 0 then v + 4_294_967_296 else v in let r1 = rest u in let r2 = rest r1 in let r3 = rest r2 in rest_def u; rest_def r1; rest_def r2; low_def u; low_def r1; low_def r2; low_def r3;
  let a = low u in let b = low r1 in let c = low r2 in let d = low r3 in Texts.flat [a; b; c; d] l;
  let w3 = d :: l in let w2 = c :: w3 in let w1 = b :: w2 in let w0 = a :: w1 in
  bytes_in_def w0; bytes_in_def w1; bytes_in_def w2; bytes_in_def w3; number_there_def w0 0Z; bytes_there_def w0 0Z; Says.top_def d; is_byte_def a; is_byte_def b; is_byte_def c; is_byte_def d;
  one_more a w1 (Bigint.add i 4Z); one_more b w2 (Bigint.add i 3Z); one_more c w3 (Bigint.add i 2Z); one_more d l (Bigint.add i 1Z);
  one_more a w1 1Z; one_more a w1 2Z; one_more a w1 3Z; one_more b w2 1Z; one_more b w2 2Z; one_more c w3 1Z

(* Every number of both maps fits in four bytes. *)
let (item_fits @ total) (b : accepted) (i : {i : int | 0 <= i && i < 2 * pixels b}) : {u : unit | let v = item b i in -1 <= v && v <= 16_777_216} =
  accepted_is b; cells_is b; item_def b i;
  if i < pixels b then begin number_at_def b i; cell_is b i; Keep.number_is b (cell_of b i) end
  else begin let p = i - pixels b in code_at_def b p; first_def b p; early_def b p; late_def b p; allowed_is b 1 p; allowed_is b 3 p; allowed_is b 4 p; code_def (first b p) (early b p) (late b p) end

let[@def] four_times (i : int) : Bigint.t = Bigint.mul 4Z (Bigint.of_int i)
let rec (item_from @ total) (b : accepted) (p : {p : int | 0 <= p && p <= 2 * pixels b}) (i : {i : int | p <= i && i <= 2 * pixels b}) :
    {u : unit | let w = items_from b p in let o = four_times (i - p) in bytes_in w = four_times (2 * pixels b - p) && (i = 2 * pixels b || (number_there w o = item b i && bytes_there w o))} =
  let n = 2 * pixels b in accepted_is b; items_from_def b p; four_times_def (i - p); four_times_def (n - p); bytes_in_def [];
  if p < n then begin
    let l = items_from b (p + 1) in item_fits b p; let v = item b p in after_four v l 0Z; let w = Words.append (four v) l in four_times_def (n - p - 1);
    if i = p then item_from b (p + 1) (p + 1)
    else begin
      item_from b (p + 1) i; four_times_def (i - p - 1); let o = four_times (i - p - 1) in
      after_four v l o; after_four v l (Bigint.add o 1Z); after_four v l (Bigint.add o 2Z); after_four v l (Bigint.add o 3Z);
      number_there_def l o; number_there_def w (Bigint.add o 4Z); bytes_there_def l o; bytes_there_def w (Bigint.add o 4Z) end end
  else ()
[@@decreases let p : int = p in let n : int = pixels b in if p <= 2 * n && 0 <= p && n <= 16_777_216 then 2 * n - p else 0]

(* Where the number of a pixel begins in OUT, in the map of numbers (0) or in the map of both periods (1). *)
let[@def] begins (b : bytes) (map : int) (p : point) : Bigint.t =
  Bigint.mul 4Z (Bigint.add (Bigint.mul (Bigint.add (Bigint.mul (Bigint.of_int map) (Says.rows b)) (Bigint.of_int p.r)) (Says.columns b)) (Bigint.of_int p.c))
(* OUT has eight bytes for each pixel. The four at the place of a pixel in the first map are read as the number of its cell, and in the second as its code. *)
let (bytes_told @ total) (b : accepted) (map : {m : int | m = 0 || m = 1}) (p : {p : point | Says.on_grid b p.r p.c}) :
    {u : unit | let l = out b in bytes_in l = Bigint.mul 8Z (Bigint.mul (Says.rows b) (Says.columns b)) && bytes_there l (begins b map p)
      && number_there l (begins b map p) = (if map = 0 then number_at b (spot (cols b) p.r p.c) else code_at b (spot (cols b) p.r p.c))} =
  accepted_is b; accepted_laid b; grid_is b; point_in b p; out_def b; begins_def b map p; let i = spot (cols b) p.r p.c in spot_is (cols b) p.r p.c;
  let k = if map = 0 then i else i + pixels b in item_from b 0 k; item_def b k; four_times_def k; four_times_def (2 * pixels b);
  Sums_of.three (Bigint.of_int map) (Says.rows b) (Bigint.of_int p.r) (Says.columns b) (Bigint.of_int p.c)

(* The first map: a pixel outside has 0, and so has one whose cell is not kept. Any other has the number [n] of its cell, and [Line_laws.cell_told] says of
   line 2 + [n] of the page that it has the point of this cell. *)
let (number_of_pixel @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) :
    {k : cell | Cell_laws.has b Cell_laws.Is_kept k = (0 < number b (place_number b k)) && around b k p && on b k
      && number_there (out b) (begins b 0 p) = (if Says.pixel b 0 p.r p.c = 1 && Cell_laws.has b Cell_laws.Is_kept k then number b (place_number b k) else 0)} =
  let k = Cell_laws.cell_around b p in bytes_told b 0 p; Cell_laws.map_told b p k; Cell_laws.status_is b Cell_laws.Is_kept k; Cell_laws.number_on b k; let c = place_number b k in
  Cell_laws.status_at_def b Cell_laws.Is_kept c; Keep.number_is b c; k
(* The second map: the code of a pixel is [v] exactly when the three states are what [v] means. *)
let (code_of_pixel @ total) (b : accepted) (p : {p : point | Says.on_grid b p.r p.c}) (v : int) :
    {u : unit | (number_there (out b) (begins b 1 p) = v) = Cell_laws.meaning v (Says.pixel b 1 p.r p.c) (Says.pixel b 3 p.r p.c) (Says.pixel b 4 p.r p.c)} = bytes_told b 1 p; Cell_laws.code_told b p v
