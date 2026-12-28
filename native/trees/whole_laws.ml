(* The whole output for the whole input: all bytes of OUT, and all characters of the page as numbers. *)
open Walk_spec
open Window_spec
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws
open Output_laws

(* {1 The bytes of OUT} *)

(* What [Program.next] gives from pixel [p] on, one behind the other. *)
let[@def] rec from_pixel (m : made) (p : int) : int list = if 0 <= p && p < Iarray.length m.out then Words.append (four (at m.out p)) (from_pixel m (p + 1)) else []
[@@decreases let p : int = p in if 0 <= p && p < Iarray.length m.out then Iarray.length m.out - p else 0]
(* Asking until there is no more gives exactly these bytes. The runner asks in the same way. *)
let rec (all_asked @ total) (m : made) (q : {q : Program.place | Program.is_place m q} @ unique) (p : {p : int | p = q.p && 0 <= p} @ ghost) : {l : int list | l === from_pixel m p} =
  ghost_ (from_pixel_def m p);
  match Program.next m q with
  | Program.Done -> []
  | Program.Bytes (l, later) -> Words.append l (all_asked m later (ghost_ (p + 1)))
[@@decreases let p : int = p in let n : int = Iarray.length m.out in if 0 <= p && p < n then n - p else 0]

(* The number of a list, and the one at place [i]. *)
let[@def] rec size (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (size later)
let[@def] rec nth (l : int list) (i : Bigint.t) : int = match l with [] -> -1 | v :: later -> if Bigint.equal i 0Z then v else nth later (Bigint.sub i 1Z)

let (one_more @ total) (v : int) (l : int list) (i : {i : Bigint.t | Bigint.( < ) 0Z i}) : {u : unit | nth (v :: l) i = nth l (Bigint.sub i 1Z) && nth (v :: l) 0Z = v} = nth_def (v :: l) i; nth_def (v :: l) 0Z
let (after_four @ total) (v : int) (l : int list) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) :
    {u : unit | let w = Words.append (four v) l in size w = Bigint.add 4Z (size l) && nth w (Bigint.add i 4Z) = nth l i
      && four v === [nth w 0Z; nth w 1Z; nth w 2Z; nth w 3Z]} =
  four_def v;
  match four v with
  | [a; b; c; d] ->
    let w3 = d :: l in let w2 = c :: w3 in let w1 = b :: w2 in let w0 = a :: w1 in
    Words.append_def [a; b; c; d] l; Words.append_def [b; c; d] l; Words.append_def [c; d] l; Words.append_def [d] l; Words.append_def [] l;
    size_def w0; size_def w1; size_def w2; size_def w3;
    one_more a w1 (Bigint.add i 4Z); one_more b w2 (Bigint.add i 3Z); one_more c w3 (Bigint.add i 2Z); one_more d l (Bigint.add i 1Z);
    one_more a w1 1Z; one_more a w1 2Z; one_more a w1 3Z; one_more b w2 1Z; one_more b w2 2Z; one_more c w3 1Z
  | _ -> ()

let[@def] fourth (i : int) (p : int) : Bigint.t = Bigint.mul 4Z (Bigint.of_int (i - p))
let rec (pixel_from @ total) (m : {m : made | Iarray.length m.out <= 1_000_000_000}) (p : {p : int | 0 <= p && p <= Iarray.length m.out}) (i : {i : int | p <= i && i <= Iarray.length m.out}) :
    {u : unit | let w = from_pixel m p in let o = fourth i p in size w = fourth (Iarray.length m.out) p
      && (i = Iarray.length m.out || four (at m.out i) === [nth w o; nth w (Bigint.add o 1Z); nth w (Bigint.add o 2Z); nth w (Bigint.add o 3Z)])} =
  let n = Iarray.length m.out in from_pixel_def m p; fourth_def i p; fourth_def n p; size_def [];
  if p < n then begin
    let l = from_pixel m (p + 1) in after_four (at m.out p) l 0Z;
    if i = p then begin pixel_from m (p + 1) (p + 1); fourth_def n (p + 1) end
    else begin
      pixel_from m (p + 1) i; fourth_def i (p + 1); fourth_def n (p + 1); let o = fourth i (p + 1) in
      after_four (at m.out p) l o; after_four (at m.out p) l (Bigint.add o 1Z); after_four (at m.out p) l (Bigint.add o 2Z); after_four (at m.out p) l (Bigint.add o 3Z) end end
  else ()
[@@decreases let p : int = p in let n : int = Iarray.length m.out in if p < n then n - p else 0]

(* Where the bytes of a pixel of the result begin in OUT. *)
let[@def] begins (m : made) (r : int) (c : int) : Bigint.t = Bigint.mul 4Z (Bigint.add (Bigint.mul (Bigint.of_int r) (Bigint.of_int m.d)) (Bigint.of_int c))
let (sides @ total) (b : accepted) (m : {m : made | made_from b m}) : {u : unit | 0 < m.h && m.h <= 1_000_000_000 && 0 < m.d && m.d <= 1_000_000_000 && Iarray.length m.out <= 1_000_000_000
      && Bigint.equal (Bigint.of_int (Iarray.length m.out)) (Bigint.mul (Bigint.of_int m.h) (Bigint.of_int m.d))} = ghost_ (
  opened b m; made_right_def b m; Program.accepted b; out_rows_def b; out_cols_def b; out_pixels_def b; Size.places_def b; if entry b = 216 then Grid_laws.in_new b else ())

(* OUT has four bytes for each pixel, and the four of each pixel are read as its number. *)
let (bytes_told @ total) (b : accepted) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < m.h}) (c : {c : int | 0 <= c && c < m.d}) :
    {u : unit | let w = from_pixel m 0 in let o = begins m r c in
      size w = Bigint.mul 4Z (Bigint.mul (Bigint.of_int m.h) (Bigint.of_int m.d))
      && ((Says.top (nth w (Bigint.add o 3Z)) * 256 + nth w (Bigint.add o 2Z)) * 256 + nth w (Bigint.add o 1Z)) * 256 + nth w o = out m r c
      && is_byte (nth w o) && is_byte (nth w (Bigint.add o 1Z)) && is_byte (nth w (Bigint.add o 2Z)) && is_byte (nth w (Bigint.add o 3Z))} = ghost_ (
  sides b m; code_told b m r c; out_def m r c; begins_def m r c; Window.spot_steps m.d r c; Window.Grid.inside (Bigint.of_int r) (Bigint.of_int m.h) (Bigint.of_int m.d);
  let i = spot m.d r c in let n = Iarray.length m.out in fourth_def i 0; fourth_def n 0; pixel_from m 0 i; four_told (out m r c); read_four_def (four (out m r c)))

(* {1 The characters of the page}  48 to 57 are the digits, 32 is the blank and 10 the end of the line. *)

let[@def] rec figures (l : int list) = match l with [] -> true | c :: later -> 48 <= c && c <= 57 && figures later
(* The number that is written, from its first digit on, when [v] stands before. *)
let[@def] rec amount (v : Bigint.t) (l : int list) : Bigint.t = match l with [] -> v | c :: later -> amount (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (c - 48))) later
let[@def] rec end_with (l : int list) (c : int) : int list = match l with [] -> [c] | v :: later -> v :: end_with later c
let rec (at_the_end @ total) (v : Bigint.t) (l : int list) (c : {c : int | 48 <= c && c <= 57}) (rest : int list) :
    {u : unit | let w = end_with l c in Words.append w rest === Words.append l (c :: rest) && figures w = figures l && amount v w = Bigint.add (Bigint.mul 10Z (amount v l)) (Bigint.of_int (c - 48))} =
  end_with_def l c; Words.append_def l (c :: rest); Words.append_def (end_with l c) rest; Words.append_def [] rest; figures_def l; figures_def (end_with l c); figures_def []; amount_def v l; amount_def v (end_with l c);
  match l with [] -> amount_def (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (c - 48))) [] | x :: later -> at_the_end (Bigint.add (Bigint.mul 10Z v) (Bigint.of_int (x - 48))) later c rest

(* Before [rest] stand the digits of [v] and nothing else, and the first is no 0. *)
let rec (digits_are @ total) (v : {v : Bigint.t | Bigint.( < ) 0Z v}) (rest : int list) :
    {l : int list | Digits.digits v rest === Words.append l rest && figures l && amount 0Z l = v && (match l with [] -> false | c :: _ -> c <> 48)} =
  Digits.digits_def v rest;
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then begin
    let l = [c] in Words.append_def l rest; Words.append_def [] rest; figures_def l; figures_def []; amount_def 0Z l; amount_def (Bigint.of_int (c - 48)) []; l end
  else begin let l = digits_are (Bigint.div v 10Z) (c :: rest) in at_the_end 0Z l c rest; end_with_def l c; end_with l c end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

type two = { rows_ : int list; cols_ : int list }
(* "made ", the rows, a blank, the columns and the end of the line. *)
let (made_page_told @ total) (b : accepted) (m : {m : made | made_from b m}) :
    {t : two | page (Made m) === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append t.rows_ (32 :: Words.append t.cols_ [10])
      && figures t.rows_ && figures t.cols_ && amount 0Z t.rows_ = Bigint.of_int m.h && amount 0Z t.cols_ = Bigint.of_int m.d
      && (match t.rows_, t.cols_ with x :: _, y :: _ -> x <> 48 && y <> 48 | _ -> false)} @ ghost = ghost_ (
  sides b m; page_def (Made m); let h = Bigint.of_int m.h in let d = Bigint.of_int m.d in
  let cols_ = digits_are d [10] in Digits.written_def d [10]; let u = 32 :: Digits.written d [10] in let rows_ = digits_are h u in Digits.written_def h u; let t = Digits.written h u in
  Words.append_def [109; 97; 100; 101; 32] t; Words.append_def [97; 100; 101; 32] t; Words.append_def [100; 101; 32] t; Words.append_def [101; 32] t; Words.append_def [32] t; Words.append_def [] t;
  { rows_; cols_ })
(* The six lines of a refusal. *)
let (refused_page_told @ total) (why : reason) :
    {u : unit | page (Refused why) === (match why with
      | Entry -> [114; 101; 102; 117; 115; 101; 100; 32; 101; 110; 116; 114; 121; 10]
      | Grid -> [114; 101; 102; 117; 115; 101; 100; 32; 103; 114; 105; 100; 10]
      | Argument -> [114; 101; 102; 117; 115; 101; 100; 32; 97; 114; 103; 117; 109; 101; 110; 116; 10]
      | Length -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]
      | Row -> [114; 101; 102; 117; 115; 101; 100; 32; 114; 111; 119; 10]
      | Value -> [114; 101; 102; 117; 115; 101; 100; 32; 118; 97; 108; 117; 101; 10])} =
  page_def (Refused why); name_def why;
  let u = Words.append (name why) [10] in
  Words.append_def [114; 101; 102; 117; 115; 101; 100; 32] u; Words.append_def [101; 102; 117; 115; 101; 100; 32] u; Words.append_def [102; 117; 115; 101; 100; 32] u; Words.append_def [117; 115; 101; 100; 32] u; Words.append_def [115; 101; 100; 32] u; Words.append_def [101; 100; 32] u; Words.append_def [100; 32] u; Words.append_def [32] u; Words.append_def [] u;
  match why with
  | Entry -> Words.append_def [101; 110; 116; 114; 121] [10]; Words.append_def [110; 116; 114; 121] [10]; Words.append_def [116; 114; 121] [10]; Words.append_def [114; 121] [10]; Words.append_def [121] [10]; Words.append_def [] [10]
  | Grid -> Words.append_def [103; 114; 105; 100] [10]; Words.append_def [114; 105; 100] [10]; Words.append_def [105; 100] [10]; Words.append_def [100] [10]; Words.append_def [] [10]
  | Argument -> Words.append_def [97; 114; 103; 117; 109; 101; 110; 116] [10]; Words.append_def [114; 103; 117; 109; 101; 110; 116] [10]; Words.append_def [103; 117; 109; 101; 110; 116] [10]; Words.append_def [117; 109; 101; 110; 116] [10]; Words.append_def [109; 101; 110; 116] [10]; Words.append_def [101; 110; 116] [10]; Words.append_def [110; 116] [10]; Words.append_def [116] [10]; Words.append_def [] [10]
  | Length -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Row -> Words.append_def [114; 111; 119] [10]; Words.append_def [111; 119] [10]; Words.append_def [119] [10]; Words.append_def [] [10]
  | Value -> Words.append_def [118; 97; 108; 117; 101] [10]; Words.append_def [97; 108; 117; 101] [10]; Words.append_def [108; 117; 101] [10]; Words.append_def [117; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10]
