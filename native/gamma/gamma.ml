(* Works out a certificate, and gives its bounds only when it is right. *)
open Gamma_spec

(* What follows makes a certificate. Nothing is proved about it, and nothing has to be: [bounds] checks it.
   Every division is rounded so that the inequality of [Whole] holds. Each loop has a number of steps, so that it ends. *)
module Make = struct
  open Bigint
  let (down @ total) a b = a / b
  let (up @ total) a b = 0Z - (0Z - a) / b
  let (span @ total) low high = { low; high }

  (* How often 2 goes into n / m, up to [left] times. *)
  let rec (halvings @ total) n m (left : int) =
    if Stdlib.( > ) left 0 && 2Z * m <= n then Stdlib.( + ) 1 (halvings n (2Z * m) (Stdlib.( - ) left 1)) else 0
  [@@decreases let left : int = left in if Stdlib.( < ) 0 left then left else 0]

  (* [n] is the number of steps from [i] on. *)
  let rec (odd @ total) (q : span) i (n : int) =
    let d = Whole.one () in
    if Stdlib.( <= ) n 0 then Stop (0Z, up (d * d) (d - q.high))
    else
      let next = odd q (i + 2Z) (Stdlib.( - ) n 1) in
      Step (down (d * d + i * q.low * Whole.least next) (i * d), up (d * d + i * q.high * Whole.most next) (i * d), next)
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  let rec (below @ total) (a : span) (y : span) i (n : int) =
    let d = Whole.one () in
    if Stdlib.( <= ) n 0 then Stop (0Z, up (d * d) (a.low + i * d - y.high))
    else
      let next = below a y (i + 1Z) (Stdlib.( - ) n 1) in
      Step (down (d * d + y.low * Whole.least next) (a.high + i * d), up (d * d + y.high * Whole.most next) (a.low + i * d), next)
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  let rec (above @ total) (a : span) (y : span) i (n : int) =
    let d = Whole.one () in
    if Stdlib.( <= ) n 0 then Stop (0Z, d)
    else
      let j = i + 1Z in
      let next = above a y j (Stdlib.( - ) n 1) in
      let f = Whole.low_end a y j next in
      let g = Whole.high_end a y j next in
      Step ((if 0Z < f then down (d * f) (f + j * d * d) else 0Z), up (d * g) (g + j * d * d), next)
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  (* The shape is where a = (6 a + 1) / (12 g a). The right side falls, so that a number below the shape gives one
     above it, and the other way round. *)
  let rec (shape @ total) w (l : span) low (n : int) =
    let d = Whole.one () in
    let high = up (w * (6Z * low + d) * d * d) (12Z * l.low * low) in
    let next = down (w * (6Z * high + d) * d * d) (12Z * l.high * high) in
    if Stdlib.( <= ) n 0 || next <= low then span low high else shape w l next (Stdlib.( - ) n 1)
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  let nothing = { window = 0Z; halvings = 0; ratio = span 0Z 0Z; square = span 0Z 0Z; odd = Stop (0Z, 0Z); log = span 0Z 0Z;
    shape = span 0Z 0Z;
    rate = span 0Z 0Z; below = Stop (0Z, 0Z); above = Stop (0Z, 0Z) }

  (* Steps grow with the shape and the rate. Past this many it gives up. A rate near 0 needs many too, but there fewer steps only
     leave wider bounds: [n] of them leave about exp (-4 sqrt (n rate)). *)
  let most_steps = 100_000
  let (whole @ total) a = match to_int_opt (a / Whole.one ()) with Some n -> n | None -> most_steps

  let (least_of @ total) (a : int) (b : int) = if Stdlib.( < ) a b then a else b

  let rec (length @ total) (p : int list) = match p with [] -> 0 | _ :: rest -> Stdlib.( + ) 1 (length rest)

  (* The bounds for the window [x]. *)
  let (at @ total) (p : int list) x =
    let d = Whole.one () in
    let w = count p in
    let s = total p in
    if w <= 0Z || x <= 0Z then None
    else
      let top = tops p s in
      let bottom = bottoms p w in
      let k = halvings top bottom (Stdlib.( * ) 63 (length p)) in      (* the mean is under 2^63 times the rain of a year *)
      let m = doubled bottom k in
      let ratio = span (down (d * (top - m)) (top + m)) (up (d * (top - m)) (top + m)) in
      let square = span (down (ratio.low * ratio.low) d) (up (ratio.high * ratio.high) d) in
      let odd = odd square 1Z 14 in
      let logs two r h = of_int k * two * d * d + 20_000_000_000Z * r * h in
      let log = span (down (logs 6_931_471_803Z ratio.low (Whole.least odd)) (10_000_000_000Z * d))
        (up (logs 6_931_471_808Z ratio.high (Whole.most odd)) (10_000_000_000Z * d)) in
      if log.low <= 0Z then None
      else
        let shape = shape w log (down (w * d * d) (2Z * log.high)) 60 in
        let rate = span (down (shape.low * x * w) s) (up (shape.high * x * w) s) in
        let first = Stdlib.( + ) 30 (whole (2Z * rate.high)) in
        let second = Stdlib.( + ) (Stdlib.( + ) 20 (whole shape.high)) (least_of 20_000 (whole (up (30Z * d * d) (rate.low +
          1Z)))) in
        if Stdlib.( > ) first most_steps || Stdlib.( > ) second most_steps then None
        else
          let c = { window = x; halvings = k; ratio; square; odd; log; shape; rate; below = below shape rate 0Z first;
            above = above shape rate 0Z second } in
          let f = Whole.low_end shape rate 0Z c.above * Whole.least c.below in
          let g = Whole.high_end shape rate 0Z c.above * Whole.most c.below in
          let cube = d * d * d in
          match to_int_opt (if f <= 0Z then 0Z else down (1_000_000_000Z * f) (cube + f)), to_int_opt (up (1_000_000_000Z * g)
            (cube + g)) with
          | Some low, Some high -> Some (c, low, high)
          | _ -> None

  (* The root of [n], from [r] at or above it. *)
  let rec (root @ total) n r (steps : int) =
    let next = (r + n / r) / 2Z in
    if Stdlib.( <= ) steps 0 || r <= next then r else root n next (Stdlib.( - ) steps 1)
  [@@decreases let steps : int = steps in if Stdlib.( < ) 0 steps then steps else 0]

  let (narrow @ total) (o : (certificate * int * int) option) =
    match o with Some (_, low, high) -> Stdlib.( < ) (Stdlib.( - ) high low) 1_000_000 | None -> false

  (* A bound from above for a window [x] far below the mean, from the first of some larger windows with narrow bounds.
     They lie [tenths] / 10 deviations below the mean, and [deviation] is in millionths of the mean. *)
  let rec (larger_window @ total) p x mean deviation (tenths : Bigint.t list) =
    match tenths with
    | [] -> None
    | z :: rest ->
      let v = mean * (10_000_000Z - z * deviation) / 10_000_000Z in
      let o = if x < v then at p v else None in
      if narrow o then (match o with Some (c, _, high) -> Some (c, 0, high) | None -> None)
        else larger_window p x mean deviation rest

  (* Far from the mean rounding or the number of steps can leave wide bounds. Then one bound from another window is given:
     the mean for a window above it. That one is taken at once when the rate, and with it the steps, would be over 2,000. *)
  let (certificate @ total) (p : int list) x =
    let w = count p in
    let mean = if w <= 0Z then 0Z else total p / w in
    if x <= 0Z || mean <= 0Z then None
    else
      let at_mean = if 10Z * mean < x then at p mean else None in
      match at_mean with
      | Some (c, low, _) when 2_000Z * Whole.one () * mean < c.shape.low * x -> Some (c, low, 1_000_000_000)
      | _ ->
        let first = at p x in
        if narrow first then first
        else
          match at p mean with
          | None -> first
          | Some (c, low, _) ->
            if mean < x then Some (c, low, 1_000_000_000)
            else
              let deviation = root (1_000_000_000_000Z * Whole.one () / (c.shape.low + 1Z)) 1_000_000_000_000_000Z 100 in
              match larger_window p x mean deviation [38Z; 17Z] with None -> first | found -> found
end

let (bounds @ total) (p : int list) (x : int) : {r : answer | bounded p x r} =
  let open_ : answer = { g_low = 0; g_high = 1_000_000_000; proof = Make.nothing } in
  match Make.certificate p (Bigint.of_int x) with
  | None -> ghost_ (bounded_def p x open_); open_
  | Some (proof, g_low, g_high) ->
    let r : answer = { g_low; g_high; proof } in
    if bounded p x r then r else begin ghost_ (bounded_def p x open_); open_ end
