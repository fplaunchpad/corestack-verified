(* A whole input of lines, as the bytes of one text. Definition, and the same said a second time. *)
open Map_spec

(* {1 Definition}  A line ends before a byte 10 or at the end of the text. *)

let[@def] rec line_end (b : bytes) (i : int) = if 0 <= i && i < Iarray.length b && byte b i <> 10 then line_end b (i + 1) else i
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length b then Iarray.length b - i else 0]

(* Where line [j] begins, counted from 0. *)
let[@def] rec line_start (b : bytes) (j : int) = if 0 < j then line_end b (line_start b (j - 1)) + 1 else 0
[@@decreases let j : int = j in if 0 < j then j else 0]

(* How many lines begin at byte [i] or later. After a last byte 10 there is no other line. *)
let[@def] rec lines_from (b : bytes) (i : int) =
  if 0 <= i && i < Iarray.length b then begin
    let e : int = line_end b i in
    if i <= e && e < Iarray.length b then 1 + lines_from b (e + 1) else 1
  end else 0
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length b then Iarray.length b - i else 0]

let[@def] lines (b : bytes) = lines_from b 0

(* The bytes from [i] up to and without [stop]. *)
let[@def] rec chars (b : bytes) (i : int) (stop : int) : Digits.text = if 0 <= i && i < stop then byte b i :: chars b (i + 1) stop else []
[@@decreases let i : int = i in let stop : int = stop in if 0 <= i && i < stop then stop - i else 0]

(* What is written for line [j]: its answer and a byte 10. *)
let[@def] answer (b : bytes) (j : int) : Digits.text =
  let i : int = line_start b j in Words.append (Words.line (chars b i (line_end b i))) [10]

(* {1 The second wording} *)

let rec (end_is @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b}) (k : int) :
    {u : unit | let e = line_end b i in i <= e && e <= Iarray.length b && (e = Iarray.length b || byte b e = 10) && (k < i || e <= k || byte b k <> 10)} =
  line_end_def b i; if i < Iarray.length b && byte b i <> 10 then end_is b (i + 1) k else ()
[@@decreases let i : int = i in Iarray.length b - i]

let rec (chars_are @ total) (b : bytes) (i : {i : int | 0 <= i}) (stop : {s : int | i <= s}) (k : {k : int | 0 <= k}) :
    {u : unit | Plain.has_length (chars b i stop) (stop - i) && (stop - i <= k || Plain.nth (chars b i stop) k = byte b (i + k))} =
  chars_def b i stop; Plain.has_length_def (chars b i stop) (stop - i); Plain.nth_def (chars b i stop) k;
  if i < stop then begin chars_are b (i + 1) stop (if k = 0 then 0 else k - 1) end else ()
[@@decreases let i : int = i in let stop : int = stop in stop - i]

(* There are [n] more lines from line [q] on: line [p] of them begins inside the text. *)
let rec (inside @ total) (b : bytes) (q : {q : int | 0 <= q}) (i : {i : int | i = line_start b q && 0 <= i && i <= Iarray.length b && q <= i}) (p : {p : int | q <= p && p < q + lines_from b i}) :
    {u : unit | 0 <= line_start b p && line_start b p < Iarray.length b && p <= line_start b p} =
  lines_from_def b i; end_is b i 0; line_start_def b (q + 1);
  if p = q then () else begin let e = line_end b i in if e < Iarray.length b then inside b (q + 1) (e + 1) p else () end
[@@decreases let i : int = i in Iarray.length b - i]

let rec (fits @ total) (b : bytes) (i : {i : int | 0 <= i && i <= Iarray.length b}) : {u : unit | 0 <= lines_from b i && lines_from b i <= Iarray.length b - i} =
  lines_from_def b i; end_is b i 0; let e = line_end b i in if i < Iarray.length b && e < Iarray.length b then fits b (e + 1) else ()
[@@decreases let i : int = i in Iarray.length b - i]

let rec (last_ends @ total) (b : bytes) (q : {q : int | 0 <= q}) (i : {i : int | i = line_start b q && 0 <= i && i <= Iarray.length b && q <= i}) :
    {u : unit | Iarray.length b <= line_start b (q + lines_from b i)} =
  lines_from_def b i; end_is b i 0; line_start_def b (q + 1); fits b i; let e = line_end b i in
  if i = Iarray.length b then () else if e < Iarray.length b then last_ends b (q + 1) (e + 1) else ()
[@@decreases let i : int = i in Iarray.length b - i]

(* Line [j] is a piece of the text without a byte 10, with a byte 10 or an end of the text on each side.
   The next line begins after it. So no byte of the text is left out or read twice. *)
let (line_says @ total) (b : bytes) (j : {j : int | 0 <= j && j < lines b}) (k : {k : int | 0 <= k}) :
    {u : unit | let i = line_start b j in let e = line_end b i in let l = chars b i e in
      0 <= i && i <= e && e <= Iarray.length b && i < Iarray.length b
      && (if j = 0 then i = 0 else byte b (i - 1) = 10) && (e = Iarray.length b || byte b e = 10) && line_start b (j + 1) = e + 1
      && Plain.has_length l (e - i) && (e - i <= k || (Plain.nth l k = byte b (i + k) && Plain.nth l k <> 10))} =
  lines_def b; line_start_def b 0; line_start_def b j; line_start_def b (j + 1); inside b 0 0 j; let i = line_start b j in end_is b i (if k < Iarray.length b - i then i + k else 0);
  chars_are b i (line_end b i) k;
  if j = 0 then () else begin inside b 0 0 (j - 1); end_is b (line_start b (j - 1)) 0 end

(* No byte stands after the last line. *)
let (all_lines @ total) (b : bytes) : {u : unit | 0 <= lines b && Iarray.length b <= line_start b (lines b)} =
  lines_def b; line_start_def b 0; fits b 0; last_ends b 0 0

(* What is written ends with a byte 10. [Line_laws.says] is about [out]. *)
let (answer_says @ total) (b : bytes) (j : int) : {out : Digits.text | out === Words.line (chars b (line_start b j) (line_end b (line_start b j))) && answer b j === Words.append out [10]} =
  answer_def b j; Words.line (chars b (line_start b j) (line_end b (line_start b j)))
