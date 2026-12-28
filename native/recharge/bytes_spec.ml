(* The numbers in the bytes of a file, the lowest byte first. Definition. *)
open Text_spec

(* Byte [i], and 0 outside the file. A character is one of 0 to 255; this says it once more, as Vox does not know it. *)
let[@def] octet (b : characters) (i : int) : int = let c = at b i in if 0 <= c && c <= 255 then c else 0
let[@def] four (b : characters) (i : int) : int = octet b i + 256 * octet b (i + 1) + 65_536 * octet b (i + 2) + 16_777_216 * octet b (i + 3)
(* Four bytes with their sign. *)
let[@def] upper (b : characters) (i : int) : int = let v = four b i in if v < 2_147_483_648 then v else v - 4_294_967_296
(* The number of 8 bytes, with a sign, from byte [i] on. *)
let[@def] word (b : characters) (i : int) : Bigint.t = Bigint.add (Bigint.of_int (four b i)) (Bigint.mul 4_294_967_296Z (Bigint.of_int (upper b (i + 4))))
(* The number of 16 bytes, without a sign. *)
let[@def] half (b : characters) (i : int) : Bigint.t = Bigint.add (Bigint.of_int (four b i)) (Bigint.mul 4_294_967_296Z (Bigint.of_int (four b (i + 4))))
let[@def] wide (b : characters) (i : int) : Bigint.t = Bigint.add (half b i) (Bigint.mul 18_446_744_073_709_551_616Z (half b (i + 8)))
(* As a number of the machine, and -1 when it does not fit there. *)
let[@def] whole (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> -1
let[@def] is_missing (v : Bigint.t) : bool = Bigint.equal v (-1_000_000_000_000_000_000Z)
