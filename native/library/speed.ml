(* Seconds for 10 million calls of a block and of code written by hand for the same task.
   Not verified. *)
let calls = 10_000_000

let time name (f : int -> int) =
  let sum = ref 0 in
  let best = ref infinity in
  for _ = 1 to 5 do
    let t = Unix.gettimeofday () in
    for i = 0 to calls - 1 do sum := !sum + f i done;
    best := min !best (Unix.gettimeofday () -. t)
  done;
  Printf.printf "%-28s %.3f s   (%d)\n%!" name !best !sum

let inputs = Array.init 4096 (fun i -> (i * 7919) mod 10_007 - 200)
let[@inline] value i = Array.unsafe_get inputs (i land 4095)
let codes = Array.init 4099 (fun i -> (i * 7919) mod 10_007 mod 9)
let[@inline] group i k : Instances.group_code =
  let g : int = Array.unsafe_get codes ((i land 4095) + k) in
  assume_ g

let[@inline never] nothing x = x
let[@inline never] nothing3 a _ _ = a
let[@inline never] level_by_hand x = if x < 0 then 0 else if x < 4_000 then 2 else if x < 6_000 then 1 else 0

let[@inline never] usual_by_hand (a : int) (b : int) (c : int) =
  if a > 0 && (a = b || a = c) then a
  else if b > 0 && b = c then b
  else begin
    let m = if a = 0 then b else if b = 0 then a else if a < b then a else b in
    if c = 0 then m else if m = 0 || c < m then c else m
  end

let () =
  time "level: empty loop" (fun i -> nothing (value i));
  time "level: by hand" (fun i -> level_by_hand (value i));
  time "level: block" (fun i -> Instances.vci (value i));
  time "mode of 3: empty loop" (fun i -> nothing3 (group i 0) (group i 1) (group i 2));
  time "mode of 3: by hand" (fun i -> usual_by_hand (group i 0) (group i 1) (group i 2));
  time "mode of 3: block" (fun i -> Instances.usual (group i 0) (group i 1) (group i 2))
