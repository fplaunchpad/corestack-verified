(* Runs the proved areas on lines of text. Not proved: reading and writing.
   In:  LEFT TOP WIDE HIGH FIRST ROWS, with each number of the grid as M^E for M * 2^E, or as N/D.
   Out: nearest A,B,... or within A,B,... in square centimetres, or refused and the reason. *)
open Shared_whole
open Ground_answer

let number s =
  let two c = match String.split_on_char c s with [a; b] -> Some (int_of_string a, int_of_string b) | _ -> None in
  match two '^', two '/' with
  | Some (m, e), _ -> Binary (m, e)
  | _, Some (n, d) -> Fraction (n, d)
  | _ -> failwith ("no number: " ^ s)

let said : answer -> string = function
  | Refused Not_whole -> "refused not whole"
  | Refused Too_many -> "refused too many"
  | Refused (No_pixel r) -> Printf.sprintf "refused no pixel %d" r
  | Refused (No_area r) -> Printf.sprintf "refused no area %d" r
  | Areas f -> (if f.nearest then "nearest " else "within ") ^ String.concat "," (List.map string_of_int (Iarray.to_list f.cm2))

let () =
  In_channel.fold_lines (fun () line ->
    match String.split_on_char ' ' line with
    | [left; top; wide; high; first; rows] ->
      let frame : frame = { left = number left; top = number top; wide = number wide; high = number high } in
      print_endline (said (Ground_kernel.run { frame; first = int_of_string first; rows = int_of_string rows }))
    | _ -> failwith ("six words are needed: " ^ line)) () stdin
