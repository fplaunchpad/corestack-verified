(* Program C: all bytes of OUT and all characters of the page. *)
open Bytes_spec
open Bytes_laws
open Lists
open Slope_spec
open Slope
open Slope_program
open Slope_laws

(* {1 OUT} *)

(* [l] is what is written from pixel [p] on: for each pixel five bytes, a number with four and one that is 1 or 0. *)
let[@def] rec holds (b : bytes) (p : int) (l : int list) : bool =
  if 0 <= p && p < pixels b then
    (match l with
     | x0 :: x1 :: x2 :: x3 :: e :: later ->
       is_byte x0 && is_byte x1 && is_byte x2 && is_byte x3 && (e = 0 || e = 1)
       && slope_told b (Walk_spec.row (cols b) p) (Walk_spec.col (cols b) p) (((Says.top x3 * 256 + x2) * 256 + x1) * 256 + x0) (e = 1) && holds b (p + 1) later
     | _ -> false)
  else (match l with [] -> true | _ -> false)
[@@decreases let p : int = p in let n : int = pixels b in if 0 <= p && p < n then n - p else 0]

(* The five bytes of one pixel before those of the others. *)
let (five_told @ total) (b : accepted) (p : {p : int | 0 <= p && p < pixels b}) (v : slope) (l : {l : int list | is_part b p v l}) (later : {l : int list | holds b (p + 1) l}) : {u : unit | holds b p (Words.append l later)} =
  is_part_def b p v l; slope_bytes_def v; accepted b; pixels_def b; place_is (rows b) (cols b) p; let r = Walk_spec.row (cols b) p in let c = Walk_spec.col (cols b) p in
  result_is b r c v; slope_told_def b r c v.s v.sure; let e = if v.sure then 1 else 0 in let t = one e [] in four_told v.s t; one_def e [];
  holds_def b p (Words.append l later);
  match l with
  | x0 :: x1 :: x2 :: x3 :: _ ->
    Words.append_def (x0 :: x1 :: x2 :: x3 :: t) later; Words.append_def (x1 :: x2 :: x3 :: t) later; Words.append_def (x2 :: x3 :: t) later; Words.append_def (x3 :: t) later; Words.append_def t later; Words.append_def [] later
  | _ -> ()
(* Asking until there is no more gives such bytes. The runner asks in the same way. *)
let rec (all_asked @ total) (s : string) (j : {j : job | can_write (View.contents s) j}) (t : {t : level iarray | levels_right t}) (q : {q : place | is_place j q} @ unique) (p : {p : int | p = q.p && 0 <= p} @ ghost) :
    {l : int list | holds (View.contents s) p l} =
  ghost_ (let b = View.contents s in can_write_def b j; is_job_def b j; accepted b; holds_def b p []);
  match next s j t q with
  | Done -> []
  | Bytes (l, v, later) -> let after = all_asked s j t later (ghost_ (p + 1)) in ghost_ (five_told (View.contents s) p v.of_pixel l after); Words.append l after
[@@decreases let p : int = p in let n : int = j.n in if 0 <= p && p < n then n - p else 0]

let[@def] fifth (n : int) : Bigint.t = Bigint.( * ) 5Z (Bigint.of_int n)
type pair = { slope_ : int; sure_ : int }
let rec (from_there @ total) (b : accepted) (p : {p : int | 0 <= p && p <= pixels b && pixels b <= 1_600_000_000}) (l : {l : int list | holds b p l}) (k : {k : int | p <= k && k <= pixels b}) :
    {v : pair | size l = fifth (pixels b - p) && (k = pixels b || (read [4; 1] (drop l (fifth (k - p))) === Some [v.slope_; v.sure_] && (v.sure_ = 0 || v.sure_ = 1)
      && slope_told b (Walk_spec.row (cols b) k) (Walk_spec.col (cols b) k) v.slope_ (v.sure_ = 1)))} =
  holds_def b p l; fifth_def (pixels b - p); fifth_def (k - p); fifth_def (pixels b - p - 1); fifth_def (k - p - 1); size_def l; drop_def l 0Z;
  let none = { slope_ = 0; sure_ = 0 } in
  match l with
  | x0 :: x1 :: x2 :: x3 :: e :: later ->
    size_def (x1 :: x2 :: x3 :: e :: later); size_def (x2 :: x3 :: e :: later); size_def (x3 :: e :: later); size_def (e :: later);
    if k = p then begin
      let _ = from_there b (p + 1) later (pixels b) in read_def [4; 1] l; read_def [1] (e :: later); read_def [] later; Says.top_def e; is_byte_def e;
      { slope_ = ((Says.top x3 * 256 + x2) * 256 + x1) * 256 + x0; sure_ = e } end
    else begin
      let v = from_there b (p + 1) later k in let n = fifth (k - p) in
      drop_def l n; drop_def (x1 :: x2 :: x3 :: e :: later) (Bigint.sub n 1Z); drop_def (x2 :: x3 :: e :: later) (Bigint.sub n 2Z); drop_def (x3 :: e :: later) (Bigint.sub n 3Z); drop_def (e :: later) (Bigint.sub n 4Z);
      let _ : {u : unit | Bigint.sub n 5Z = fifth (k - p - 1)} = () in v end
  | _ -> none
[@@decreases let p : int = p in let n : int = pixels b in if 0 <= p && p < n then n - p else 0]
let (same_place @ total) (w : side) (r : {r : int | 0 <= r && r < 40_000}) (c : {c : int | 0 <= c && c < w}) (y : {r : int | 0 <= r && r < 40_000}) (x : {x : int | 0 <= x && x < w && spot w r c = spot w y x}) : {u : unit | r = y && c = x} =
  spot_is w r c; spot_is w y x; let d = Bigint.of_int w in
  if r < y then Place.inside (Bigint.of_int r) (Bigint.of_int y) d else if y < r then Place.inside (Bigint.of_int y) (Bigint.of_int r) d else ()
(* OUT has five bytes for each pixel, and those of the pixel at row [r] and column [c] begin at byte 5 (r columns + c). *)
let (pixel_at @ total) (b : accepted) (l : {l : int list | holds b 0 l}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {v : pair | let h = Says.first b 0 in let w = Says.first b 1 in size l = Bigint.( * ) 5Z (Bigint.( * ) h w)
      && read [4; 1] (drop l (Bigint.( * ) 5Z (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) w) (Bigint.of_int c)))) === Some [v.slope_; v.sure_] && (v.sure_ = 0 || v.sure_ = 1) && slope_told b r c v.slope_ (v.sure_ = 1)} =
  accepted b; accepted_laid b; sides_told b; let w = cols b in pixels_def b; spot_is w (rows b) 0; spot_is w r c; Place.inside (Bigint.of_int r) (Bigint.of_int (rows b)) (Bigint.of_int w);
  Place.inside (Bigint.of_int (rows b - 1)) 40_000Z (Bigint.of_int w);
  let k = spot w r c in place_is (rows b) w k; same_place w (Walk_spec.row w k) (Walk_spec.col w k) r c; fifth_def (pixels b); fifth_def k; from_there b 0 l k

(* {1 The page} *)

let[@def] refusal (why : reason) : int list =
  match why with
  | Short -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | Rows -> [114; 101; 102; 117; 115; 101; 100; 32; 114; 111; 119; 115; 10]  (* refused rows *)
  | Columns -> [114; 101; 102; 117; 115; 101; 100; 32; 99; 111; 108; 117; 109; 110; 115; 10]  (* refused columns *)
  | Easts -> [114; 101; 102; 117; 115; 101; 100; 32; 101; 97; 115; 116; 115; 10]  (* refused easts *)
  | Souths -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 111; 117; 116; 104; 115; 10]  (* refused souths *)
  | Lists -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | East -> [114; 101; 102; 117; 115; 101; 100; 32; 101; 97; 115; 116; 10]  (* refused east *)
  | South -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 111; 117; 116; 104; 10]  (* refused south *)
  | Size -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 122; 101; 10]  (* refused size *)
  | Length -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | Height -> [114; 101; 102; 117; 115; 101; 100; 32; 104; 101; 105; 103; 104; 116; 10]  (* refused height *)
let (refusal_told @ total) (why : reason) : {u : unit | page (Refused why) === refusal why} =
  page_def (Refused why); name_def why; refusal_def why; let u = Words.append (name why) [10] in
  Words.append_def [114; 101; 102; 117; 115; 101; 100; 32] u; Words.append_def [101; 102; 117; 115; 101; 100; 32] u; Words.append_def [102; 117; 115; 101; 100; 32] u; Words.append_def [117; 115; 101; 100; 32] u; Words.append_def [115; 101; 100; 32] u; Words.append_def [101; 100; 32] u; Words.append_def [100; 32] u; Words.append_def [32] u; Words.append_def [] u;
  match why with
  | Short -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Rows -> Words.append_def [114; 111; 119; 115] [10]; Words.append_def [111; 119; 115] [10]; Words.append_def [119; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Columns -> Words.append_def [99; 111; 108; 117; 109; 110; 115] [10]; Words.append_def [111; 108; 117; 109; 110; 115] [10]; Words.append_def [108; 117; 109; 110; 115] [10]; Words.append_def [117; 109; 110; 115] [10]; Words.append_def [109; 110; 115] [10]; Words.append_def [110; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Easts -> Words.append_def [101; 97; 115; 116; 115] [10]; Words.append_def [97; 115; 116; 115] [10]; Words.append_def [115; 116; 115] [10]; Words.append_def [116; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Souths -> Words.append_def [115; 111; 117; 116; 104; 115] [10]; Words.append_def [111; 117; 116; 104; 115] [10]; Words.append_def [117; 116; 104; 115] [10]; Words.append_def [116; 104; 115] [10]; Words.append_def [104; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Lists -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | East -> Words.append_def [101; 97; 115; 116] [10]; Words.append_def [97; 115; 116] [10]; Words.append_def [115; 116] [10]; Words.append_def [116] [10]; Words.append_def [] [10]
  | South -> Words.append_def [115; 111; 117; 116; 104] [10]; Words.append_def [111; 117; 116; 104] [10]; Words.append_def [117; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Size -> Words.append_def [115; 105; 122; 101] [10]; Words.append_def [105; 122; 101] [10]; Words.append_def [122; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10]
  | Length -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Height -> Words.append_def [104; 101; 105; 103; 104; 116] [10]; Words.append_def [101; 105; 103; 104; 116] [10]; Words.append_def [105; 103; 104; 116] [10]; Words.append_def [103; 104; 116] [10]; Words.append_def [104; 116] [10]; Words.append_def [116] [10]; Words.append_def [] [10]

(* "made ", the rows, a blank, the columns and the end of the line. *)
type words = { rows_ : int list; cols_ : int list }
let (made_page_told @ total) (b : accepted) (a : {a : answer | right b a}) :
    {w : words | page a === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append w.rows_ (32 :: Words.append w.cols_ [10]) && writes (Says.first b 0) w.rows_ && writes (Says.first b 1) w.cols_} @ ghost = ghost_ (
  accepted b; accepted_laid b; sides_told b; right_def b a; page_def a; let h = Bigint.of_int (rows b) in let d = Bigint.of_int (cols b) in
  let cols_ = written_are d [10] in let u = 32 :: Digits.written d [10] in let rows_ = written_are h u in let t = Digits.written h u in
  Words.append_def [109; 97; 100; 101; 32] t; Words.append_def [97; 100; 101; 32] t; Words.append_def [100; 101; 32] t; Words.append_def [101; 32] t; Words.append_def [32] t; Words.append_def [] t; { rows_; cols_ })
