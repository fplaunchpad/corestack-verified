"""The fixes. usage: fixes.py WELLS   changes the files of this folder in place."""
import pathlib, sys
W = pathlib.Path(sys.argv[1])
def put(f, old, new, k=1):
    p = W / f; s = p.read_text(); assert s.count(old) == k, (f, s.count(old), old[:70]); p.write_text(s.replace(old, new))
def add(f, text): p = W / f; p.write_text(p.read_text().rstrip('\n') + '\n\n' + text.strip('\n') + '\n')

# 1 and 2: the page of the figures, and the end of the rows.
add('whole.ml', '''
(* The figures are printed as [lines] gives them, of which [page_told] speaks. *)
let (page_is @ total) (i : input) (f : figures) : {u : unit | page (For_run (i, Figures f)) === lines i (Figures f)} = page_def (For_run (i, Figures f))

(* With figures there is nothing after the last day, and [Too_long] has the row that was read after it. *)
let (end_told @ total) (gives : feed @ total stateless) (over : feed @ total stateless) (w : Spelled.words) (o : {o : outcome | is_outcome gives over w o}) :
    {u : unit | match o with
      | For_run (i, Figures _) -> (over (pixels i)) i.days None
      | Too_long x -> Accept.accepted x.of_input && (over (pixels x.of_input)) x.of_input.days (Some x.row)
      | _ -> true} @ ghost = ghost_ (is_outcome_def gives over w o)
''')
# 3: the weight of each grid, also of one without a value.
add('et_laws.ml', '''
(* The weight of a grid is the number of the days that it stands for, whether it has values or not. With
   [gap] a day counts by its weight alone, so [daily_cell] and [monthly_cell] do not say this. *)
let (weights_told @ total) (i : input) (s : spans) (k : int) :
    {u : unit | ((daily_weight i) s) k = Spread.count ((daily_hit i) s) s.from k s.until && ((monthly_weight i) s) k = Spread.count ((monthly_hit i) s) s.from k s.until} =
  daily_weight_def i s k; daily_count i s k s.until; monthly_weight_def i s k; monthly_count i s k s.until
''')
# 4: the tool, for values of any sign and any two factors.
add('zone_mean.ml', '''
(* {1 The mean in products}  For any values, and any [up] and [down] with [down] above 0. Each share has to be
   at least 1, and the mean has to be a number of 63 bits: beyond that [mean] is 0. *)

let[@def] is_mean (v : int) (s : Bigint.t) (w : Bigint.t) (up : Bigint.t) (down : Bigint.t) =
  let a = Bigint.mul 2Z (Bigint.mul up s) in let b = Bigint.mul down w in let q = Bigint.mul (Bigint.mul 2Z (Bigint.of_int v)) b in
  Bigint.( < ) 0Z w && Bigint.( <= ) q (Bigint.add a b) && Bigint.( < ) (Bigint.add a b) (Bigint.add q (Bigint.mul 2Z b))

let[@def] in_63_bits (a : Bigint.t) (b : Bigint.t) = Bigint.( <= ) (-4_611_686_018_427_387_904Z) (R.r a b) && Bigint.( <= ) (R.r a b) 4_611_686_018_427_387_903Z

let rec (weighs @ total) (z : zone) (centre : bool) (value : series @ total stateless) (cells : column) (n : int)
    (one : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | 1 <= factor z centre i}) @ total) :
    {u : unit | Bigint.( <= ) 0Z (weight z centre value cells n) && (not (some value cells n) || Bigint.( <= ) 1Z (weight z centre value cells n))} =
  some_def value cells n; weight_def z centre value cells n;
  if 0 < n then begin one (n - 1); weighs z centre value cells (n - 1) (fun i -> one i) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

let (mean_told @ total) (z : zone) (value : series @ total stateless) (up : Bigint.t) (down : {d : Bigint.t | Bigint.( < ) 0Z d})
    (shares : ((i : {i : int | 0 <= i && i < Iarray.length z.touched}) -> {u : unit | 1 <= item z.share i}) @ total) :
    {u : unit | let v = mean z value up down in let nc = Iarray.length z.centre in let nt = Iarray.length z.touched in
      let sc = amount z true value z.centre nc in let wc = weight z true value z.centre nc in let st = amount z false value z.touched nt in let wt = weight z false value z.touched nt in
      if some value z.centre nc then not (in_63_bits (Bigint.mul up sc) (Bigint.mul down wc)) || is_mean v sc wc up down
      else if some value z.touched nt then not (in_63_bits (Bigint.mul up st) (Bigint.mul down wt)) || is_mean v st wt up down
      else v = -1_000_000_000_000} =
  let v = mean z value up down in
  mean_def z value up down;
  let (part @ total) (centre : bool) (cells : column) (one : ((i : {i : int | 0 <= i && i < Iarray.length cells}) -> {u : unit | 1 <= factor z centre i}) @ total) :
      {u : unit | let n = Iarray.length cells in let s = amount z centre value cells n in let w = weight z centre value cells n in
        not (some value cells n) || not (in_63_bits (Bigint.mul up s) (Bigint.mul down w)) || is_mean (mean_of z centre value cells up down) s w up down} =
    let n = Iarray.length cells in let s = amount z centre value cells n in let w = weight z centre value cells n in
    weighs z centre value cells n (fun i -> one i); mean_of_def z centre value cells up down;
    let a = Bigint.mul up s in let b = Bigint.mul down w in
    in_63_bits_def a b; is_mean_def (mean_of z centre value cells up down) s w up down;
    if some value cells n && in_63_bits a b then begin
      let _ : {u : unit | Bigint.( < ) 0Z b} = () in R.says a b; whole_says (R.r a b) end else () in
  part true z.centre (fun i -> factor_def z true i); part false z.touched (fun i -> factor_def z false i; shares i)
''')
# 5: the reader is told how many numbers a day has, and [run_file] takes the rows from a list in memory.
put('output.ml', "let[@def] is_outcome (gives : reader @ total stateless) (w", '''type feed = (int -> (int -> column option -> bool @ ghost) @ total stateless)

let[@def] is_outcome (gives : feed @ total stateless) (over : feed @ total stateless) (w''')
put('output.ml', "(* [w] are the words, and [gives d r] says that [r] was read for day [d]. After the last day there must be nothing. *)",
 "(* [w] are the words. [gives n d r] says that [r] was read for day [d] of [n] numbers a day, and [over n d r] that\n   [r] was read after [d] such days. After the last day there must be nothing. *)")
put('output.ml', "is_answer gives i a && (match a with Figures _ -> gives i.days None | _ -> true)", "is_answer (gives (pixels i)) i a && (match a with Figures _ -> (over (pixels i)) i.days None | _ -> true)")
put('output.ml', "gives x.of_input.days (Some x.row)", "(over (pixels x.of_input)) x.of_input.days (Some x.row)")
put('output.ml', "let run (gives : reader @ total stateless ghost) (w : Spelled.words) (next : (n : int) -> (d : int) -> {r : column option | gives d r}) : {o : outcome | is_outcome gives w o} =",
 """let run (gives : feed @ total stateless ghost) (over : feed @ total stateless ghost) (w : Spelled.words)
    (next : (n : {n : int | 0 <= n}) -> (d : int) -> {r : column option | (gives n) d r}) (rest : (n : {n : int | 0 <= n}) -> (d : int) -> {r : column option | (over n) d r}) : {o : outcome | is_outcome gives over w o} =""")
put('output.ml', "is_outcome_def gives w", "is_outcome_def gives over w", 5)
put('output.ml', "Program.run gives i (fun d -> next (Iarray.length i.id) d) in\n    ghost_ (is_answer_def gives i a);", "Program.run (ghost_ (gives (Iarray.length i.id))) i (fun d -> next (Iarray.length i.id) d) in\n    ghost_ (pixels_def i; is_answer_def (gives (pixels i)) i a);")
put('output.ml', "match next 1 i.days with", "match rest (Iarray.length i.id) i.days with")
s = (W / 'output.ml').read_text(); s = s[:s.index('(* For a runner, which cannot say')]; (W / 'output.ml').write_text(s + '''(* {2 Rows from a file in memory}  [file] has all numbers of the runoff. Day [d] has the [n] numbers from place n x d on. *)

let[@def] slice : column @ immutable total -> (int -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless = fun file n d x v -> v = item file (n * d + x)

(* A day has [n] numbers, or those that are left when the file ends in it, and none when it ended before. *)
let[@def] from_file : column @ immutable total -> feed @ total stateless = fun file n d r -> ghost_ (
  match r with
  | Some row -> (Iarray.length row = n || (Iarray.length row < n && n * d + Iarray.length row = Iarray.length file)) && Fill.every (((slice file) n) d) row 0 (Iarray.length row)
  | None -> Iarray.length file <= n * d)

(* What is left after [d] days. *)
let[@def] after_file : column @ immutable total -> feed @ total stateless = fun file n d r -> ghost_ (
  match r with Some _ -> n * d < Iarray.length file | None -> Iarray.length file <= n * d)

let run_file (w : Spelled.words) (file : column) : {o : outcome | is_outcome (from_file file) (after_file file) w o} =
  let none : column = [: :] in
  run (from_file file) (after_file file) w
    (fun n d ->
      let from = n * d in let size = Iarray.length file in
      if size < from || (size = from && 0 < n) then begin ghost_ (from_file_def file n d None); None end
      else begin
        let k = if from < 0 || n <= size - from then n else size - from in
        let row : column = Fill.tabulate (((slice file) n) d) k (fun x -> let v = get file (from + x) in ghost_ (slice_def file n d x v); v) (Fill.blank k 0) in
        ghost_ (from_file_def file n d (Some row)); Some row end)
    (fun n d -> let r = if n * d < Iarray.length file then Some none else None in ghost_ (after_file_def file n d r); r)

(* {2 Rows one after another}  For a file that is too large for the memory. The runner cannot say what it gives. *)
let[@def] any : feed = fun _n _d _r -> ghost_ true

let run_on (w : Spelled.words) (next : int -> int -> column option) : {o : outcome | is_outcome any any w o} =
  run any any w (fun n d -> let r = next n d in ghost_ (any_def n d r); r) (fun n d -> let r = next 1 d in ghost_ (any_def n d r); r)
''')
put('whole.ml', "(gives : reader @ total stateless) (w : Spelled.words) (o : {o : outcome | is_outcome gives w o})", "(gives : feed @ total stateless) (over : feed @ total stateless) (w : Spelled.words) (o : {o : outcome | is_outcome gives over w o})", 2)
put('whole.ml', "  is_outcome_def gives w o;", "  is_outcome_def gives over w o;", 2)
put('whole.ml', "j === i && is_answer gives i a", "j === i && is_answer (gives (pixels i)) i a")

# 6: the runner takes a file of up to 500 MB into memory (about 3 GB at most); a pipe and a larger file are read as before, where the rows are taken by the proved code.
put('run.ml', "  | [| _; input; runoff |] ->\n", """  | [| _; input; runoff |] when is_small runoff ->
    let s = whole_file runoff in
    if String.length s mod 4 <> 0 then stop "The runoff is not made of numbers of 32 bits.";
    let numbers : int iarray = Iarray.init (String.length s / 4) (fun k -> Int32.to_int (String.get_int32_le s (4 * k))) in
    List.iter print (Output.page (Output.run_file (words input) numbers))
  | [| _; input; runoff |] ->
""")
put('run.ml', "let print (l : Output.line) =", """(* A file that can be held in memory. The length of a pipe is not known. *)
let is_small name = match In_channel.with_open_bin name In_channel.length with n -> 0L < n && n <= 500_000_000L | exception Sys_error _ -> false

let print (l : Output.line) =""")
