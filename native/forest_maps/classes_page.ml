(* Program B: all bytes of OUT and all characters of the page. *)
open Bytes_spec
open Bytes_laws
open Lists
open Classes_spec
open Classes_program
open Classes_laws

(* {1 OUT} *)

(* What [Classes_program.next] gives from pixel [i] on. *)
let[@def] rec from_pixel (b : bytes) (i : int) : int list = if 0 <= i && i < risks b then Words.append (part b i) (from_pixel b (i + 1)) else []
[@@decreases let i : int = i in let n : int = risks b in if 0 <= i && i < n then n - i else 0]
(* Asking until there is no more gives exactly these bytes. The runner asks in the same way. *)
let rec (all_asked @ total) (s : string) (n : {n : int | n = classes (View.contents s)}) (m : {m : made | is_ready (View.contents s) m}) (q : {q : place | is_place m q} @ unique) (i : {i : int | i = q.i && 0 <= i} @ ghost) :
    {l : int list | l === from_pixel (View.contents s) i} =
  ghost_ (from_pixel_def (View.contents s) i; ready_is (View.contents s) m);
  match next s n m q with
  | Done -> []
  | Bytes (l, later) -> Words.append l (all_asked s n m later (ghost_ (i + 1)))
[@@decreases let i : int = i in let n : int = m.pixels in if 0 <= i && i < n then n - i else 0]
let rec (from_there @ total) (b : bytes) (i : {i : int | 0 <= i && i <= risks b}) (k : {k : int | i <= k && k <= risks b}) :
    {u : unit | drop (from_pixel b i) (Bigint.of_int (k - i)) === from_pixel b k && size (from_pixel b i) = Bigint.of_int (risks b - i)} =
  from_pixel_def b i; size_def []; drop_def (from_pixel b i) 0Z;
  if i = risks b then () else begin
    let v = result b i in let l = one v [] in let later = from_pixel b (i + 1) in part_def b i; one_def v []; size_def l; sizes l later;
    if k = i then from_there b (i + 1) (i + 1)
    else begin from_there b (i + 1) k; let n = Bigint.of_int (k - i - 1) in past l later n; let _ : {u : unit | Bigint.add (size l) n = Bigint.of_int (k - i)} = () in () end end
[@@decreases let i : int = i in let n : int = risks b in if 0 <= i && i <= n then n - i else 0]
(* OUT has one byte for each pixel, and byte [i] is the class of pixel [i]. *)
let[@def] out (b : bytes) = from_pixel b 0
let (byte_told @ total) (b : bytes) (m : {m : made | made_from b m}) (i : {i : int | 0 <= i && i < m.pixels}) :
    {u : unit | size (out b) = Bigint.of_int m.pixels && Lists.read [1] (drop (out b) (Bigint.of_int i)) === Some [class_at b i]} = ghost_ (
  opened b m; result_told b m i; class_at_def b i; out_def b; from_there b 0 i; from_pixel_def b i; part_def b i; read_def [] []; read_one (result b i) [] []; read_first [1] (part b i) (from_pixel b (i + 1)))

(* {1 The page} *)

let[@def] refusal (why : reason) : int list =
  match why with
  | Short -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | Pixels -> [114; 101; 102; 117; 115; 101; 100; 32; 112; 105; 120; 101; 108; 115; 10]  (* refused pixels *)
  | Lengths -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 115; 10]  (* refused lengths *)
  | Classes -> [114; 101; 102; 117; 115; 101; 100; 32; 99; 108; 97; 115; 115; 101; 115; 10]  (* refused classes *)
  | Top -> [114; 101; 102; 117; 115; 101; 100; 32; 116; 111; 112; 10]  (* refused top *)
  | Length -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | Risk -> [114; 101; 102; 117; 115; 101; 100; 32; 114; 105; 115; 107; 10]  (* refused risk *)
  | Use -> [114; 101; 102; 117; 115; 101; 100; 32; 117; 115; 101; 10]  (* refused use *)
  | Above -> [114; 101; 102; 117; 115; 101; 100; 32; 97; 98; 111; 118; 101; 10]  (* refused above *)
  | Zero -> [114; 101; 102; 117; 115; 101; 100; 32; 122; 101; 114; 111; 10]  (* refused zero *)
let (refusal_told @ total) (why : reason) : {u : unit | page (Refused why) === refusal why} =
  page_def (Refused why); name_def why; refusal_def why; let u = Words.append (name why) [10] in
  Words.append_def [114; 101; 102; 117; 115; 101; 100; 32] u; Words.append_def [101; 102; 117; 115; 101; 100; 32] u; Words.append_def [102; 117; 115; 101; 100; 32] u; Words.append_def [117; 115; 101; 100; 32] u; Words.append_def [115; 101; 100; 32] u; Words.append_def [101; 100; 32] u; Words.append_def [100; 32] u; Words.append_def [32] u; Words.append_def [] u;
  match why with
  | Short -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Pixels -> Words.append_def [112; 105; 120; 101; 108; 115] [10]; Words.append_def [105; 120; 101; 108; 115] [10]; Words.append_def [120; 101; 108; 115] [10]; Words.append_def [101; 108; 115] [10]; Words.append_def [108; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Lengths -> Words.append_def [108; 101; 110; 103; 116; 104; 115] [10]; Words.append_def [101; 110; 103; 116; 104; 115] [10]; Words.append_def [110; 103; 116; 104; 115] [10]; Words.append_def [103; 116; 104; 115] [10]; Words.append_def [116; 104; 115] [10]; Words.append_def [104; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Classes -> Words.append_def [99; 108; 97; 115; 115; 101; 115] [10]; Words.append_def [108; 97; 115; 115; 101; 115] [10]; Words.append_def [97; 115; 115; 101; 115] [10]; Words.append_def [115; 115; 101; 115] [10]; Words.append_def [115; 101; 115] [10]; Words.append_def [101; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Top -> Words.append_def [116; 111; 112] [10]; Words.append_def [111; 112] [10]; Words.append_def [112] [10]; Words.append_def [] [10]
  | Length -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Risk -> Words.append_def [114; 105; 115; 107] [10]; Words.append_def [105; 115; 107] [10]; Words.append_def [115; 107] [10]; Words.append_def [107] [10]; Words.append_def [] [10]
  | Use -> Words.append_def [117; 115; 101] [10]; Words.append_def [115; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10]
  | Above -> Words.append_def [97; 98; 111; 118; 101] [10]; Words.append_def [98; 111; 118; 101] [10]; Words.append_def [111; 118; 101] [10]; Words.append_def [118; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10]
  | Zero -> Words.append_def [122; 101; 114; 111] [10]; Words.append_def [101; 114; 111] [10]; Words.append_def [114; 111] [10]; Words.append_def [111] [10]; Words.append_def [] [10]

(* "made ", the number of pixels, a blank, the top and the end of the line. *)
type words = { pixels_ : int list; top_ : int list }
let (made_page_told @ total) (b : bytes) (m : {m : made | made_from b m}) :
    {w : words | page (Made m) === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append w.pixels_ (32 :: Words.append w.top_ [10]) && writes (Bigint.of_int m.pixels) w.pixels_ && writes (Bigint.of_int m.upper_) w.top_} @ ghost = ghost_ (
  opened b m; accepted b; upper_range b; page_def (Made m);
  let top_ = written_are (Bigint.of_int m.upper_) [10] in let u = 32 :: Digits.written (Bigint.of_int m.upper_) [10] in let pixels_ = written_are (Bigint.of_int m.pixels) u in let t = Digits.written (Bigint.of_int m.pixels) u in
  Words.append_def [109; 97; 100; 101; 32] t; Words.append_def [97; 100; 101; 32] t; Words.append_def [100; 101; 32] t; Words.append_def [101; 32] t; Words.append_def [32] t; Words.append_def [] t; { pixels_; top_ })
