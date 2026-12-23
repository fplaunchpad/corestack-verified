(* Independently written OxCaml comparison. Layout: one byte per year per cell.
   Count in a single pass with no intermediate cropped-area raster. *)
let () =
  let years = int_of_string Sys.argv.(2) in
  if years <= 0 then invalid_arg "years";
  let buf = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all in
  let n = String.length buf in
  if n mod years <> 0 || n / years > max_int / 3 then invalid_arg "unsafe dimensions";
  let counts = Array.make_matrix years 5 0 and ever = ref 0 in
  for pixel = 0 to n / years - 1 do
    let seen = ref false in
    for y = 0 to years - 1 do
      let c = Char.code buf.[pixel * years + y] in
      if c >= 8 && c <= 11 then (
        seen := true;
        counts.(y).(c-8) <- counts.(y).(c-8) + 1
      ) else if c = 255 then counts.(y).(4) <- counts.(y).(4) + 1
      else if c > 13 then invalid_arg "unknown class"
    done;
    if !seen then incr ever
  done;
  Array.iter (fun v ->
    Printf.printf "%d %d %d %d %d %d %d\n" v.(0) v.(1) v.(2) v.(3)
      !ever v.(4) (v.(0) + v.(1) + 2*v.(2) + 3*v.(3))) counts
