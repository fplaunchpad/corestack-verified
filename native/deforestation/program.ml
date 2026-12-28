(* The whole program, from the numbers that are read to the lines and numbers that are written. *)
open Values
open Risk_spec
open Format

(* It ends for every file, and does not raise. [space] is an array to take others from. *)
let (run @ total) (space : {z : column | Iarray.length z = 200_000}) (f : file) : {o : output | is_output f o} =
  ghost_ (is_output_def f Too_short; is_output_def f Too_long; is_output_def f Unread; all_read_def f);
  if f.bytes < 48 then Too_short
  else if Iarray.length f.head <> 12 then Unread
  else begin
    let need = full_length (word f 0) in
    let bytes = Bigint.of_int f.bytes in
    if Bigint.( < ) bytes need then Too_short
    else if Bigint.( < ) need bytes then Too_long
    else
      match maps_of f with
      | None -> Unread
      | Some m ->
        ghost_ (one_size_def m);
        if one_size m && Bigint.equal (full_length (Bigint.of_int (Iarray.length m.inside))) need then begin
          let result = Risk.risk space m in
          let w = { lines = lines result; densities = densities result; result = ghost_ result } in
          ghost_ (is_output_def f (Written w));
          Written w
        end else Unread
  end

(* The one step that is not proved to return: it stops the program when there is no memory. It is
   given nothing of the input. *)
let space () : {z : column | Iarray.length z = 200_000} = Fill.blank 200_000 0
