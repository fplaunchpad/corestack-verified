(* The bytes of whole numbers: 32 bits each, little-endian. Not proved. *)

let of_bytes (bytes : string) : int iarray =
  if String.length bytes land 3 <> 0 then failwith "the file does not hold whole numbers of 32 bits";
  (Iarray.init : int -> local_ (int -> int) -> int iarray) (String.length bytes / 4)
    (fun k -> Int32.to_int (String.get_int32_le bytes (4 * k)))

(* Adds the numbers of a line to [b]. *)
let add b (line : int iarray) = Iarray.iter (fun v -> Buffer.add_int32_le b (Int32.of_int v)) line
