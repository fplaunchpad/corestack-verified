(* Works out a certificate, and gives its bounds only when it is right. *)
open Gamma_spec

(* What follows makes a certificate. Nothing is proved about it, and nothing has to be: [bounds] checks it.
   Every division is rounded so that the inequality of [Whole] holds. *)
module Make = struct
  open Bigint
  let down a b = a / b
  let up a b = 0Z - (0Z - a) / b
  let d = Whole.one ()
  let span low high = { low; high }

  let rec halvings n m k = if 2Z * m <= n then halvings n (2Z * m) (Stdlib.( + ) k 1) else k

  (* [n] is the number of steps from [i] on. *)
  let rec odd q i n =
    if Stdlib.( <= ) n 0 then Stop (0Z, up (d * d) (d - q.high))
    else
      let next = odd q (i + 2Z) (Stdlib.( - ) n 1) in
      Step (down (d * d + i * q.low * Whole.least next) (i * d), up (d * d + i * q.high * Whole.most next) (i * d), next)

  let rec below a y i n =
    if Stdlib.( <= ) n 0 then Stop (0Z, up (d * d) (a.low + i * d - y.high))
    else
      let next = below a y (i + 1Z) (Stdlib.( - ) n 1) in
      Step (down (d * d + y.low * Whole.least next) (a.high + i * d), up (d * d + y.high * Whole.most next) (a.low + i * d), next)

  let rec above a y i n =
    if Stdlib.( <= ) n 0 then Stop (0Z, d)
    else
      let j = i + 1Z in
      let next = above a y j (Stdlib.( - ) n 1) in
      let f = Whole.low_end a y j next in
      let g = Whole.high_end a y j next in
      Step ((if 0Z < f then down (d * f) (f + j * d * d) else 0Z), up (d * g) (g + j * d * d), next)

  (* The shape is where a = (6 a + 1) / (12 g a). The right side falls, so that a number below the shape gives one
     above it, and the other way round. *)
  let rec shape w l low n =
    let high = up (w * (6Z * low + d) * d * d) (12Z * l.low * low) in
    let next = down (w * (6Z * high + d) * d * d) (12Z * l.high * high) in
    if Stdlib.( <= ) n 0 || next <= low then span low high else shape w l next (Stdlib.( - ) n 1)

  let nothing = { window = 0Z; halvings = 0; ratio = span 0Z 0Z; square = span 0Z 0Z; odd = Stop (0Z, 0Z); log = span 0Z 0Z; shape = span 0Z 0Z;
    rate = span 0Z 0Z; below = Stop (0Z, 0Z); above = Stop (0Z, 0Z) }

  (* Steps grow with the shape and the rate. Past this many it gives up. *)
  let most_steps = 100_000
  let whole a = match to_int_opt (a / d) with Some n -> n | None -> most_steps

  (* The bounds for the window [x]. *)
  let at p n x =
    let w = count p n in
    let s = total p n in
    if w <= 0Z || x <= 0Z then None
    else
      let top = tops p s n in
      let bottom = bottoms p w n in
      let k = halvings top bottom 0 in
      let m = doubled bottom k in
      let ratio = span (down (d * (top - m)) (top + m)) (up (d * (top - m)) (top + m)) in
      let square = span (down (ratio.low * ratio.low) d) (up (ratio.high * ratio.high) d) in
      let odd = odd square 1Z 14 in
      let logs c two r h = of_int k * two * d * d + 20_000_000_000Z * r * h |> c in
      let log = span (logs (fun v -> down v (10_000_000_000Z * d)) 6_931_471_803Z ratio.low (Whole.least odd))
        (logs (fun v -> up v (10_000_000_000Z * d)) 6_931_471_808Z ratio.high (Whole.most odd)) in
      if log.low <= 0Z then None
      else
        let shape = shape w log (down (w * d * d) (2Z * log.high)) 60 in
        let rate = span (down (shape.low * x * w) s) (up (shape.high * x * w) s) in
        let first = Stdlib.( + ) 30 (whole (2Z * rate.high)) in
        let second = Stdlib.( + ) (Stdlib.( + ) 20 (whole shape.high)) (whole (up (30Z * d * d) (rate.low + 1Z))) in
        if Stdlib.( > ) first most_steps || Stdlib.( > ) second most_steps then None
        else
          let c = { window = x; halvings = k; ratio; square; odd; log; shape; rate; below = below shape rate 0Z first; above = above shape rate 0Z second } in
          let f = Whole.low_end shape rate 0Z c.above * Whole.least c.below in
          let g = Whole.high_end shape rate 0Z c.above * Whole.most c.below in
          let cube = d * d * d in
          match to_int_opt (if f <= 0Z then 0Z else down (1_000_000_000Z * f) (cube + f)), to_int_opt (up (1_000_000_000Z * g) (cube + g)) with
          | Some low, Some high -> Some (c, low, high)
          | _ -> None

  (* Far below or above the mean rounding or the number of steps can leave wide bounds. Then one bound from a window
     nearer to the mean is given: from about 1.7 deviations below it, or from the mean. *)
  let certificate p n x =
    let first = at p n x in
    match first with
    | Some (_, low, high) when Stdlib.( < ) (Stdlib.( - ) high low) 1_000_000 -> first
    | _ ->
      let w = count p n in
      let mean = if w <= 0Z then 0Z else total p n / w in
      if x <= 0Z || mean <= 0Z then None
      else if mean < x then match at p n mean with Some (c, low, _) -> Some (c, low, 1_000_000_000) | None -> first
      else
        match at p n mean with
        | None -> first
        | Some (c, _, _) ->
          let thousandths = whole (1000Z * c.shape.low) in
          let nearer = mean * of_int (Stdlib.( - ) 1000 (int_of_float (1700. /. sqrt (float_of_int thousandths /. 1000.)))) / 1000Z in
          if nearer <= x then first else match at p n nearer with Some (c, _, high) -> Some (c, 0, high) | None -> first
end

let bounds (p : int iarray) (x : int) : {r : answer | bounded p x r} =
  let open_ : answer = { g_low = 0; g_high = 1_000_000_000; proof = Make.nothing } in
  match Make.certificate p (Iarray.length p) (Bigint.of_int x) with
  | None -> ghost_ (bounded_def p x open_); open_
  | Some (proof, g_low, g_high) ->
    let r : answer = { g_low; g_high; proof } in
    if bounded p x r then r else begin ghost_ (bounded_def p x open_); open_ end
