(* Program A: the page, character by character. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_laws
open Lists

(* The line of a refusal. The number of a map is that of its place in the file: inside, division, s1, s2, s3. *)
let[@def] refusal (why : reason) : int list =
  match why with
  | Short -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | Kind -> [114; 101; 102; 117; 115; 101; 100; 32; 107; 105; 110; 100; 10]  (* refused kind *)
  | Rows -> [114; 101; 102; 117; 115; 101; 100; 32; 114; 111; 119; 115; 10]  (* refused rows *)
  | Columns -> [114; 101; 102; 117; 115; 101; 100; 32; 99; 111; 108; 117; 109; 110; 115; 10]  (* refused columns *)
  | Width -> [114; 101; 102; 117; 115; 101; 100; 32; 119; 105; 100; 116; 104; 10]  (* refused width *)
  | Height -> [114; 101; 102; 117; 115; 101; 100; 32; 104; 101; 105; 103; 104; 116; 10]  (* refused height *)
  | Sides -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 100; 101; 115; 10]  (* refused sides *)
  | Regrown -> [114; 101; 102; 117; 115; 101; 100; 32; 114; 101; 103; 114; 111; 119; 110; 10]  (* refused regrown *)
  | Border -> [114; 101; 102; 117; 115; 101; 100; 32; 98; 111; 114; 100; 101; 114; 10]  (* refused border *)
  | Blank -> [114; 101; 102; 117; 115; 101; 100; 32; 98; 108; 97; 110; 107; 10]  (* refused blank *)
  | Share -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 104; 97; 114; 101; 10]  (* refused share *)
  | Length -> [114; 101; 102; 117; 115; 101; 100; 32; 108; 101; 110; 103; 116; 104; 10]  (* refused length *)
  | Too_many -> [114; 101; 102; 117; 115; 101; 100; 32; 112; 105; 120; 101; 108; 115; 10]  (* refused pixels *)
  | Size 0 -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 122; 101; 32; 105; 110; 115; 105; 100; 101; 10]  (* refused size inside *)
  | Size 1 -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 122; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110; 10]  (* refused size division *)
  | Size 2 -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 122; 101; 32; 115; 49; 10]  (* refused size s1 *)
  | Size 3 -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 122; 101; 32; 115; 50; 10]  (* refused size s2 *)
  | Size _ -> [114; 101; 102; 117; 115; 101; 100; 32; 115; 105; 122; 101; 32; 115; 51; 10]  (* refused size s3 *)
  | Value 0 -> [114; 101; 102; 117; 115; 101; 100; 32; 118; 97; 108; 117; 101; 32; 105; 110; 115; 105; 100; 101; 10]  (* refused value inside *)
  | Value 1 -> [114; 101; 102; 117; 115; 101; 100; 32; 118; 97; 108; 117; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110; 10]  (* refused value division *)
  | Value 2 -> [114; 101; 102; 117; 115; 101; 100; 32; 118; 97; 108; 117; 101; 32; 115; 49; 10]  (* refused value s1 *)
  | Value 3 -> [114; 101; 102; 117; 115; 101; 100; 32; 118; 97; 108; 117; 101; 32; 115; 50; 10]  (* refused value s2 *)
  | Value _ -> [114; 101; 102; 117; 115; 101; 100; 32; 118; 97; 108; 117; 101; 32; 115; 51; 10]  (* refused value s3 *)
let (refusal_told @ total) (why : {w : reason | match w with Size m | Value m -> 0 <= m && m <= 4 | _ -> true}) : {u : unit | page (Refused why) === refusal why} =
  page_def (Refused why); name_def why; refusal_def why; let u = Words.append (name why) [10] in
  Words.append_def [114; 101; 102; 117; 115; 101; 100; 32] u; Words.append_def [101; 102; 117; 115; 101; 100; 32] u; Words.append_def [102; 117; 115; 101; 100; 32] u; Words.append_def [117; 115; 101; 100; 32] u; Words.append_def [115; 101; 100; 32] u; Words.append_def [101; 100; 32] u; Words.append_def [100; 32] u; Words.append_def [32] u; Words.append_def [] u;
  match why with
  | Short -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Kind -> Words.append_def [107; 105; 110; 100] [10]; Words.append_def [105; 110; 100] [10]; Words.append_def [110; 100] [10]; Words.append_def [100] [10]; Words.append_def [] [10]
  | Rows -> Words.append_def [114; 111; 119; 115] [10]; Words.append_def [111; 119; 115] [10]; Words.append_def [119; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Columns -> Words.append_def [99; 111; 108; 117; 109; 110; 115] [10]; Words.append_def [111; 108; 117; 109; 110; 115] [10]; Words.append_def [108; 117; 109; 110; 115] [10]; Words.append_def [117; 109; 110; 115] [10]; Words.append_def [109; 110; 115] [10]; Words.append_def [110; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Width -> Words.append_def [119; 105; 100; 116; 104] [10]; Words.append_def [105; 100; 116; 104] [10]; Words.append_def [100; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Height -> Words.append_def [104; 101; 105; 103; 104; 116] [10]; Words.append_def [101; 105; 103; 104; 116] [10]; Words.append_def [105; 103; 104; 116] [10]; Words.append_def [103; 104; 116] [10]; Words.append_def [104; 116] [10]; Words.append_def [116] [10]; Words.append_def [] [10]
  | Sides -> Words.append_def [115; 105; 100; 101; 115] [10]; Words.append_def [105; 100; 101; 115] [10]; Words.append_def [100; 101; 115] [10]; Words.append_def [101; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Regrown -> Words.append_def [114; 101; 103; 114; 111; 119; 110] [10]; Words.append_def [101; 103; 114; 111; 119; 110] [10]; Words.append_def [103; 114; 111; 119; 110] [10]; Words.append_def [114; 111; 119; 110] [10]; Words.append_def [111; 119; 110] [10]; Words.append_def [119; 110] [10]; Words.append_def [110] [10]; Words.append_def [] [10]
  | Border -> Words.append_def [98; 111; 114; 100; 101; 114] [10]; Words.append_def [111; 114; 100; 101; 114] [10]; Words.append_def [114; 100; 101; 114] [10]; Words.append_def [100; 101; 114] [10]; Words.append_def [101; 114] [10]; Words.append_def [114] [10]; Words.append_def [] [10]
  | Blank -> Words.append_def [98; 108; 97; 110; 107] [10]; Words.append_def [108; 97; 110; 107] [10]; Words.append_def [97; 110; 107] [10]; Words.append_def [110; 107] [10]; Words.append_def [107] [10]; Words.append_def [] [10]
  | Share -> Words.append_def [115; 104; 97; 114; 101] [10]; Words.append_def [104; 97; 114; 101] [10]; Words.append_def [97; 114; 101] [10]; Words.append_def [114; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10]
  | Length -> Words.append_def [108; 101; 110; 103; 116; 104] [10]; Words.append_def [101; 110; 103; 116; 104] [10]; Words.append_def [110; 103; 116; 104] [10]; Words.append_def [103; 116; 104] [10]; Words.append_def [116; 104] [10]; Words.append_def [104] [10]; Words.append_def [] [10]
  | Too_many -> Words.append_def [112; 105; 120; 101; 108; 115] [10]; Words.append_def [105; 120; 101; 108; 115] [10]; Words.append_def [120; 101; 108; 115] [10]; Words.append_def [101; 108; 115] [10]; Words.append_def [108; 115] [10]; Words.append_def [115] [10]; Words.append_def [] [10]
  | Size m ->
    map_name_def m; let n = map_name m in Words.append_def [115; 105; 122; 101; 32] n; Words.append_def [105; 122; 101; 32] n; Words.append_def [122; 101; 32] n; Words.append_def [101; 32] n; Words.append_def [32] n; Words.append_def [] n;
    if m = 0 then begin Words.append_def [115; 105; 122; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [105; 122; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [122; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [105; 110; 115; 105; 100; 101] [10]; Words.append_def [110; 115; 105; 100; 101] [10]; Words.append_def [115; 105; 100; 101] [10]; Words.append_def [105; 100; 101] [10]; Words.append_def [100; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10] end
    else if m = 1 then begin Words.append_def [115; 105; 122; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [105; 122; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [122; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [118; 105; 115; 105; 111; 110] [10]; Words.append_def [105; 115; 105; 111; 110] [10]; Words.append_def [115; 105; 111; 110] [10]; Words.append_def [105; 111; 110] [10]; Words.append_def [111; 110] [10]; Words.append_def [110] [10]; Words.append_def [] [10] end
    else if m = 2 then begin Words.append_def [115; 105; 122; 101; 32; 115; 49] [10]; Words.append_def [105; 122; 101; 32; 115; 49] [10]; Words.append_def [122; 101; 32; 115; 49] [10]; Words.append_def [101; 32; 115; 49] [10]; Words.append_def [32; 115; 49] [10]; Words.append_def [115; 49] [10]; Words.append_def [49] [10]; Words.append_def [] [10] end
    else if m = 3 then begin Words.append_def [115; 105; 122; 101; 32; 115; 50] [10]; Words.append_def [105; 122; 101; 32; 115; 50] [10]; Words.append_def [122; 101; 32; 115; 50] [10]; Words.append_def [101; 32; 115; 50] [10]; Words.append_def [32; 115; 50] [10]; Words.append_def [115; 50] [10]; Words.append_def [50] [10]; Words.append_def [] [10] end
    else begin Words.append_def [115; 105; 122; 101; 32; 115; 51] [10]; Words.append_def [105; 122; 101; 32; 115; 51] [10]; Words.append_def [122; 101; 32; 115; 51] [10]; Words.append_def [101; 32; 115; 51] [10]; Words.append_def [32; 115; 51] [10]; Words.append_def [115; 51] [10]; Words.append_def [51] [10]; Words.append_def [] [10] end
  | Value m ->
    map_name_def m; let n = map_name m in Words.append_def [118; 97; 108; 117; 101; 32] n; Words.append_def [97; 108; 117; 101; 32] n; Words.append_def [108; 117; 101; 32] n; Words.append_def [117; 101; 32] n; Words.append_def [101; 32] n; Words.append_def [32] n; Words.append_def [] n;
    if m = 0 then begin Words.append_def [118; 97; 108; 117; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [97; 108; 117; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [108; 117; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [117; 101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [101; 32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [32; 105; 110; 115; 105; 100; 101] [10]; Words.append_def [105; 110; 115; 105; 100; 101] [10]; Words.append_def [110; 115; 105; 100; 101] [10]; Words.append_def [115; 105; 100; 101] [10]; Words.append_def [105; 100; 101] [10]; Words.append_def [100; 101] [10]; Words.append_def [101] [10]; Words.append_def [] [10] end
    else if m = 1 then begin Words.append_def [118; 97; 108; 117; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [97; 108; 117; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [108; 117; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [117; 101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [101; 32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [32; 100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [100; 105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [105; 118; 105; 115; 105; 111; 110] [10]; Words.append_def [118; 105; 115; 105; 111; 110] [10]; Words.append_def [105; 115; 105; 111; 110] [10]; Words.append_def [115; 105; 111; 110] [10]; Words.append_def [105; 111; 110] [10]; Words.append_def [111; 110] [10]; Words.append_def [110] [10]; Words.append_def [] [10] end
    else if m = 2 then begin Words.append_def [118; 97; 108; 117; 101; 32; 115; 49] [10]; Words.append_def [97; 108; 117; 101; 32; 115; 49] [10]; Words.append_def [108; 117; 101; 32; 115; 49] [10]; Words.append_def [117; 101; 32; 115; 49] [10]; Words.append_def [101; 32; 115; 49] [10]; Words.append_def [32; 115; 49] [10]; Words.append_def [115; 49] [10]; Words.append_def [49] [10]; Words.append_def [] [10] end
    else if m = 3 then begin Words.append_def [118; 97; 108; 117; 101; 32; 115; 50] [10]; Words.append_def [97; 108; 117; 101; 32; 115; 50] [10]; Words.append_def [108; 117; 101; 32; 115; 50] [10]; Words.append_def [117; 101; 32; 115; 50] [10]; Words.append_def [101; 32; 115; 50] [10]; Words.append_def [32; 115; 50] [10]; Words.append_def [115; 50] [10]; Words.append_def [50] [10]; Words.append_def [] [10] end
    else begin Words.append_def [118; 97; 108; 117; 101; 32; 115; 51] [10]; Words.append_def [97; 108; 117; 101; 32; 115; 51] [10]; Words.append_def [108; 117; 101; 32; 115; 51] [10]; Words.append_def [117; 101; 32; 115; 51] [10]; Words.append_def [101; 32; 115; 51] [10]; Words.append_def [32; 115; 51] [10]; Words.append_def [115; 51] [10]; Words.append_def [51] [10]; Words.append_def [] [10] end

(* The page of an accepted file: its rows, its columns and, where there is one, the threshold, as they are written. *)
type words = { rows_ : int list; cols_ : int list; limit_ : int list }
let[@def] sure_text (sure : bool) (after : int list) : int list =
  if sure then 115 :: 117 :: 114 :: 101 :: 32 :: 116 :: 114 :: 117 :: 101 :: 10 :: after  (* sure true *)
  else 115 :: 117 :: 114 :: 101 :: 32 :: 102 :: 97 :: 108 :: 115 :: 101 :: 10 :: after  (* sure false *)
let[@def] limit_text (l : limit) (w : int list) : int list =
  match l with
  | No_loss -> [110; 111; 32; 108; 111; 115; 115; 10]  (* no loss *)
  | No_edge -> [110; 111; 32; 101; 100; 103; 101; 10]  (* no edge *)
  | Within (_, _, _) -> 116 :: 104 :: 114 :: 101 :: 115 :: 104 :: 111 :: 108 :: 100 :: 32 :: Words.append w [10]  (* threshold *)
let (made_page_told @ total) (b : bytes) (m : {m : made | made_from b m}) :
    {w : words | page (Made m) === 109 :: 97 :: 100 :: 101 :: 32 :: Words.append w.rows_ (32 :: Words.append w.cols_ (10 :: sure_text m.sure (limit_text m.limit w.limit_)))
      && writes (Bigint.of_int m.grid.h) w.rows_ && writes (Bigint.of_int m.grid.d) w.cols_ && (match m.limit with Within (_, _, v) -> writes (Bigint.of_int v) w.limit_ | _ -> true)} @ ghost = ghost_ (
  opened b m; Threshold_laws.threshold_told b m; page_def (Made m);
  let limit_ : {l : int list | limit_line m.limit === limit_text m.limit l && (match m.limit with Within (_, _, v) -> writes (Bigint.of_int v) l | _ -> true)} = (match m.limit with
    | Within (low, k, v) ->
      limit_line_def m.limit; let l = written_are (Bigint.of_int v) [10] in limit_text_def m.limit l; let t = Digits.written (Bigint.of_int v) [10] in
      Words.append_def [116; 104; 114; 101; 115; 104; 111; 108; 100; 32] t; Words.append_def [104; 114; 101; 115; 104; 111; 108; 100; 32] t; Words.append_def [114; 101; 115; 104; 111; 108; 100; 32] t; Words.append_def [101; 115; 104; 111; 108; 100; 32] t; Words.append_def [115; 104; 111; 108; 100; 32] t; Words.append_def [104; 111; 108; 100; 32] t; Words.append_def [111; 108; 100; 32] t; Words.append_def [108; 100; 32] t; Words.append_def [100; 32] t; Words.append_def [32] t; Words.append_def [] t; l
    | _ -> limit_line_def m.limit; limit_text_def m.limit []; []) in
  let e = limit_line m.limit in let s = sure_line m.sure e in sure_line_def m.sure e; sure_text_def m.sure e;
  (if m.sure then begin Words.append_def [115; 117; 114; 101; 32; 116; 114; 117; 101; 10] e; Words.append_def [117; 114; 101; 32; 116; 114; 117; 101; 10] e; Words.append_def [114; 101; 32; 116; 114; 117; 101; 10] e; Words.append_def [101; 32; 116; 114; 117; 101; 10] e; Words.append_def [32; 116; 114; 117; 101; 10] e; Words.append_def [116; 114; 117; 101; 10] e; Words.append_def [114; 117; 101; 10] e; Words.append_def [117; 101; 10] e; Words.append_def [101; 10] e; Words.append_def [10] e; Words.append_def [] e end else begin Words.append_def [115; 117; 114; 101; 32; 102; 97; 108; 115; 101; 10] e; Words.append_def [117; 114; 101; 32; 102; 97; 108; 115; 101; 10] e; Words.append_def [114; 101; 32; 102; 97; 108; 115; 101; 10] e; Words.append_def [101; 32; 102; 97; 108; 115; 101; 10] e; Words.append_def [32; 102; 97; 108; 115; 101; 10] e; Words.append_def [102; 97; 108; 115; 101; 10] e; Words.append_def [97; 108; 115; 101; 10] e; Words.append_def [108; 115; 101; 10] e; Words.append_def [115; 101; 10] e; Words.append_def [101; 10] e; Words.append_def [10] e; Words.append_def [] e end);
  let u1 = 10 :: s in let cols_ = written_are (Bigint.of_int m.grid.d) u1 in let u2 = 32 :: Digits.written (Bigint.of_int m.grid.d) u1 in let rows_ = written_are (Bigint.of_int m.grid.h) u2 in
  let t = Digits.written (Bigint.of_int m.grid.h) u2 in Words.append_def [109; 97; 100; 101; 32] t; Words.append_def [97; 100; 101; 32] t; Words.append_def [100; 101; 32] t; Words.append_def [101; 32] t; Words.append_def [32] t; Words.append_def [] t;
  { rows_; cols_; limit_ })

(* A refusal speaks of one of the five maps. *)
let (names_a_map @ total) (b : bytes) (why : {w : reason | refused b === Some w}) : {u : unit | match why with Size m | Value m -> 0 <= m && m <= 4 | _ -> true} = refused_def b; refused_maps_def b
