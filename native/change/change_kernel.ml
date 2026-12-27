(* The code that ships: the code of change of a pixel, and the zone of these codes. *)
open Zone
open Change_spec

(* {1 One pixel} *)

let (group_of @ total) (t : theme) (kind : int) : {g : Change_laws.group_code | g = group t kind} =
  ghost_ (group_def t kind);
  let t : int = t in
  match kind with
  | 1 -> 1
  | 2 | 3 | 4 -> 2
  | 6 | 13 -> if t = 1 then 4 else 3
  | 7 -> if t = 0 || t >= 4 then 4 else 5
  | 8 | 9 | 10 | 11 ->
    if t <= 1 then 3 else if t <= 3 then 4
    else if t = 5 || kind <= 9 then 5 else kind - 4
  | 12 -> if t = 0 then 4 else if t = 4 then 8 else 6
  | _ -> 0

let[@inline] (usual_of @ total) (a : Change_laws.group_code) (b : Change_laws.group_code)
    (c : Change_laws.group_code) : {g : Change_laws.group_code | g = usual a b c} =
  ghost_ (usual_def a b c; lower_def a b; lower_def (lower a b) c);
  if a = b || a = c then (if a = 0 then (if b = 0 then c else b) else a)
  else if b = c then (if b = 0 then a else b)
  else begin
    let m = if a = 0 then b else if b = 0 then a else if a < b then a else b in
    if c = 0 then m else if m < c then m else c
  end

let (change_of @ total) (t : theme) (before : int) (after : int) :
    {g : int | g = change t before after} =
  ghost_ (change_def t before after);
  let t : int = t in
  match t with
  | 0 -> if after = 1 && 1 <= before && before <= 4 then before else 0
  | 1 -> if before <> 3 then 0
    else (match after with 3 -> 1 | 1 -> 2 | 5 -> 3 | 6 -> 4 | _ -> 0)
  | 2 -> if before <> 3 then 0
    else (match after with 3 -> 1 | 1 -> 2 | 4 -> 3 | 5 -> 4 | 6 -> 5 | _ -> 0)
  | 3 -> if after <> 3 then 0
    else (match before with 3 -> 1 | 1 -> 2 | 4 -> 3 | 5 -> 4 | 6 -> 5 | _ -> 0)
  | 4 -> (match before with
    | 5 -> (match after with 5 -> 7 | 6 -> 4 | 7 -> 5 | _ -> 0)
    | 6 -> (match after with 5 -> 1 | 6 -> 8 | 7 -> 6 | _ -> 0)
    | 7 -> (match after with 5 -> 2 | 6 -> 3 | 7 -> 9 | _ -> 0)
    | _ -> 0)
  | _ -> if before <> 6 then 0
    else (match after with 6 -> 1 | 5 -> 2 | 3 -> 3 | 1 -> 4 | 2 -> 5 | 4 -> 6 | _ -> 0)

let (code_of @ total) (t : theme) (inside : bool) (a : int) (b : int) (c : int)
    (d : int) (e : int) (f : int) : {g : Zone.code | g = code t inside a b c d e f} =
  ghost_ (code_def t inside a b c d e f; Change_laws.code_range t inside a b c d e f);
  if inside then begin
    let before = usual_of (group_of t a) (group_of t b) (group_of t c) in
    let after = usual_of (group_of t d) (group_of t e) (group_of t f) in
    if before = 0 || after = 0 then 14
    else
      let g = change_of t before after in
      if g = 0 then 10 else g
  end else 15

(* {1 A zone} *)

(* The land cover of a watershed in six years, each as [Zone] has it: a class from 1 to 13,
   14 without data, 15 outside. [a], [b] and [c] are the early years. *)
type years = { a : rows; b : rows; c : rows; d : rows; e : rows; f : rows }

(* Pixel [i] of row [r], or 15 when there is none. *)
let[@def] at (z : rows) (r : int) (i : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    pixel v i
  else 15

(* The six years agree on whether the pixel is in the watershed. *)
let[@def] agree (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) =
  (a = 15) = (b = 15) && (a = 15) = (c = 15) && (a = 15) = (d = 15)
  && (a = 15) = (e = 15) && (a = 15) = (f = 15)

(* The first [n] pixels of the row [z] hold the codes of change of the six rows. *)
let[@def] rec row_holds (t : int) (a : row) (b : row) (c : row) (d : row) (e : row) (f : row)
    (z : row) (n : int) =
  if 0 < n then
    agree (pixel a (n - 1)) (pixel b (n - 1)) (pixel c (n - 1))
      (pixel d (n - 1)) (pixel e (n - 1)) (pixel f (n - 1))
    && pixel z (n - 1) = code t (pixel a (n - 1) <> 15) (pixel a (n - 1)) (pixel b (n - 1))
      (pixel c (n - 1)) (pixel d (n - 1)) (pixel e (n - 1)) (pixel f (n - 1))
    && row_holds t a b c d e f z (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Row [r] exists in every year, is equally long in all, and holds the codes. *)
let[@def] line_holds (t : int) (y : years) (z : rows) (r : int) =
  if 0 <= r && r < Iarray.length z && r < Iarray.length y.a && r < Iarray.length y.b
     && r < Iarray.length y.c && r < Iarray.length y.d && r < Iarray.length y.e
     && r < Iarray.length y.f then
    let jz : {i : int | 0 <= i && i < Iarray.length z} = r in
    let ja : {i : int | 0 <= i && i < Iarray.length y.a} = r in
    let jb : {i : int | 0 <= i && i < Iarray.length y.b} = r in
    let jc : {i : int | 0 <= i && i < Iarray.length y.c} = r in
    let jd : {i : int | 0 <= i && i < Iarray.length y.d} = r in
    let je : {i : int | 0 <= i && i < Iarray.length y.e} = r in
    let jf : {i : int | 0 <= i && i < Iarray.length y.f} = r in
    let v : row = Iarray.Refined.get z jz in
    let a : row = Iarray.Refined.get y.a ja in
    let b : row = Iarray.Refined.get y.b jb in
    let c : row = Iarray.Refined.get y.c jc in
    let d : row = Iarray.Refined.get y.d jd in
    let e : row = Iarray.Refined.get y.e je in
    let f : row = Iarray.Refined.get y.f jf in
    Iarray.length a = Iarray.length v && Iarray.length b = Iarray.length v
    && Iarray.length c = Iarray.length v && Iarray.length d = Iarray.length v
    && Iarray.length e = Iarray.length v && Iarray.length f = Iarray.length v
    && row_holds t a b c d e f v (Iarray.length v)
  else false

let[@def] rec lines_hold (t : int) (y : years) (z : rows) (n : int) =
  if 0 < n then line_holds t y z (n - 1) && lines_hold t y z (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [z] is the zone of the codes of change of theme [t] between the years [y]. *)
let[@def] holds (t : int) (y : years) (z : rows) =
  Iarray.length y.a = Iarray.length z && Iarray.length y.b = Iarray.length z
  && Iarray.length y.c = Iarray.length z && Iarray.length y.d = Iarray.length z
  && Iarray.length y.e = Iarray.length z && Iarray.length y.f = Iarray.length z
  && lines_hold t y z (Iarray.length z)

(* {1 What [holds] says about a pixel} *)

let rec (in_the_row @ total) (t : theme) (a : row) (b : row) (c : row) (d : row) (e : row) (f : row)
    (z : row) (n : {n : int | 0 <= n && row_holds t a b c d e f z n})
    (i : {i : int | 0 <= i && i < n}) :
    {u : unit | agree (pixel a i) (pixel b i) (pixel c i) (pixel d i) (pixel e i) (pixel f i)
      && pixel z i = code t (pixel a i <> 15) (pixel a i) (pixel b i) (pixel c i)
           (pixel d i) (pixel e i) (pixel f i)} =
  row_holds_def t a b c d e f z n;
  if i = n - 1 then () else in_the_row t a b c d e f z (n - 1) i
[@@decreases let n : int = n in n]

let rec (in_the_lines @ total) (t : theme) (y : years) (z : rows)
    (n : {n : int | 0 <= n && lines_hold t y z n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | line_holds t y z r} =
  lines_hold_def t y z n;
  if r = n - 1 then () else in_the_lines t y z (n - 1) r
[@@decreases let n : int = n in n]

(* Every pixel of the zone has the code of change of its own six values, and is outside
   exactly when it is outside in each year. *)
let (every_pixel @ total) (t : theme) (y : years) (z : {z : rows | holds t y z}) (r : int) (i : int) :
    {u : unit | at z r i = code t (at y.a r i <> 15) (at y.a r i) (at y.b r i) (at y.c r i)
                    (at y.d r i) (at y.e r i) (at y.f r i)
      && (at y.a r i = 15) = (at y.b r i = 15) && (at y.a r i = 15) = (at y.c r i = 15)
      && (at y.a r i = 15) = (at y.d r i = 15) && (at y.a r i = 15) = (at y.e r i = 15)
      && (at y.a r i = 15) = (at y.f r i = 15)} =
  holds_def t y z;
  agree_def (at y.a r i) (at y.b r i) (at y.c r i) (at y.d r i) (at y.e r i) (at y.f r i);
  at_def z r i; at_def y.a r i; at_def y.b r i; at_def y.c r i;
  at_def y.d r i; at_def y.e r i; at_def y.f r i;
  let n : {n : int | n = Iarray.length z && 0 <= n} = Iarray.length z in
  if 0 <= r && r < n then begin
    in_the_lines t y z n r;
    line_holds_def t y z r;
    let v : row = Iarray.Refined.get z r in
    let a : row = Iarray.Refined.get y.a r in
    let b : row = Iarray.Refined.get y.b r in
    let c : row = Iarray.Refined.get y.c r in
    let d : row = Iarray.Refined.get y.d r in
    let e : row = Iarray.Refined.get y.e r in
    let f : row = Iarray.Refined.get y.f r in
    let w : {w : int | w = Iarray.length v && 0 <= w} = Iarray.length v in
    if 0 <= i && i < w then in_the_row t a b c d e f v w i
    else begin
      pixel_def v i; pixel_def a i; pixel_def b i; pixel_def c i;
      pixel_def d i; pixel_def e i; pixel_def f i;
      code_def t false 15 15 15 15 15 15; agree_def 15 15 15 15 15 15
    end
  end else begin
    code_def t false 15 15 15 15 15 15; agree_def 15 15 15 15 15 15
  end

(* {1 Building it}

   The library's [Input] fills the rows. Nothing is proved about how it copies, so the rows
   are then compared with their definition, place by place. *)

let rec (check_row @ total) (t : theme) (a : row)
    (b : {b : row | Iarray.length b = Iarray.length a})
    (c : {c : row | Iarray.length c = Iarray.length a})
    (d : {d : row | Iarray.length d = Iarray.length a})
    (e : {e : row | Iarray.length e = Iarray.length a})
    (f : {f : row | Iarray.length f = Iarray.length a})
    (z : {z : row | Iarray.length z = Iarray.length a})
    (n : {n : int | 0 <= n && n <= Iarray.length a}) :
    {ok : bool | ok = row_holds t a b c d e f z n} =
  ghost_ (row_holds_def t a b c d e f z n);
  if n = 0 then true
  else begin
    let i = n - 1 in
    let va = Kernel.get a i in
    let vb = Kernel.get b i in
    let vc = Kernel.get c i in
    let vd = Kernel.get d i in
    let ve = Kernel.get e i in
    let vf = Kernel.get f i in
    ghost_ (agree_def va vb vc vd ve vf);
    let out = va = 15 in
    let same = out = (vb = 15) && out = (vc = 15) && out = (vd = 15) && out = (ve = 15) && out = (vf = 15) in
    same && Kernel.get z i = code_of t (not out) va vb vc vd ve vf && check_row t a b c d e f z i
  end
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (t : theme) (y : years)
    (z : {z : rows | Iarray.length y.a = Iarray.length z && Iarray.length y.b = Iarray.length z
      && Iarray.length y.c = Iarray.length z && Iarray.length y.d = Iarray.length z
      && Iarray.length y.e = Iarray.length z && Iarray.length y.f = Iarray.length z})
    (n : {n : int | 0 <= n && n <= Iarray.length z}) :
    {ok : bool | ok = lines_hold t y z n} =
  ghost_ (lines_hold_def t y z n);
  if n = 0 then true
  else begin
    let r = n - 1 in
    ghost_ (line_holds_def t y z r);
    let v : row = Iarray.Refined.get z r in
    let a : row = Iarray.Refined.get y.a r in
    let b : row = Iarray.Refined.get y.b r in
    let c : row = Iarray.Refined.get y.c r in
    let d : row = Iarray.Refined.get y.d r in
    let e : row = Iarray.Refined.get y.e r in
    let f : row = Iarray.Refined.get y.f r in
    let w = Iarray.length v in
    if Iarray.length a = w && Iarray.length b = w && Iarray.length c = w
       && Iarray.length d = w && Iarray.length e = w && Iarray.length f = w
    then check_row t a b c d e f v w && check_rows t y z r
    else false
  end
[@@decreases let n : int = n in n]

let value (z : rows) (r : int) (i : int) : int =
  if 0 <= r && r < Iarray.length z then
    let v : row = Iarray.Refined.get z r in
    if 0 <= i && i < Iarray.length v then Kernel.get v i else 15
  else 15

let fill (t : theme) (y : years) : rows =
  Input.rows (Iarray.length y.a) (fun r ->
    let n = if 0 <= r && r < Iarray.length y.a then Iarray.length (Iarray.Refined.get y.a r) else 0 in
    Input.row n (fun i -> value y.a r i <> 15)
      (fun i -> let a = value y.a r i in
        if a = 15 then 0 else code_of t true a (value y.b r i) (value y.c r i)
          (value y.d r i) (value y.e r i) (value y.f r i)))

type answer = { ok : bool; zone : rows }

(* The zone of the codes of change. It is refused, with [ok = false], when the years differ
   in shape or in which pixels are inside, or when a pixel that was filled in does not have
   its code. *)
let zone (t : theme) (y : years) : {w : answer | w.ok = false || holds t y w.zone} =
  let z = fill t y in
  let n = Iarray.length z in
  ghost_ (holds_def t y z);
  if Iarray.length y.a = n && Iarray.length y.b = n && Iarray.length y.c = n
     && Iarray.length y.d = n && Iarray.length y.e = n && Iarray.length y.f = n
     && check_rows t y z n
  then { ok = true; zone = z } else { ok = false; zone = z }
