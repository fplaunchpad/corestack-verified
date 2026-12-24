open Spec32

let (window @ total) (rain : rain) (d : {d : int | 5 <= d && d <= Iarray.length rain}) :
    {t : float32 | t === five rain d && nonneg t} =
  let a = get rain (d - 5) in
  let b = get rain (d - 4) in
  let c = get rain (d - 3) in
  let e = get rain (d - 2) in
  let f = get rain (d - 1) in
  let ab = add a b in
  let abc = add ab c in
  let abce = add abc e in
  ghost_ (five_def rain d;
    add_nonneg a b; add_nonneg ab c; add_nonneg abc e; add_nonneg abce f);
  add abce f

let (classify @ total) (p5 : float32) : {w : wetness | w === wetness p5} =
  ghost_ (wetness_def p5);
  if le p5 (of_int 35) then Dry
  else if le (add p5 p5) (of_int 105) then Average else Wet

let rec (run @ total) (rain : rain) (d : {d : int | 5 <= d && d <= Iarray.length rain}) :
    {r : wetness list | r === classes rain d} =
  ghost_ (classes_def rain d);
  if d = Iarray.length rain then []
  else
    let w = classify (window rain d) in
    let rest = run rain (d + 1) in
    w :: rest
[@@decreases let d : int = d in Iarray.length rain - d]
