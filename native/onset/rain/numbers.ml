(* The numbers of an input file. A file is a row of whole numbers with 8 bytes each, the lowest byte first and the sign in the last one. The
   numbers are counted from 0. *)
module View = Vox_string_view
type bytes = Map_spec.bytes

(* {1 Definition} *)

(* Stands for a number beyond the 63 bits of [int], and for one that is not in the file. No range of the rule has it. *)
let[@def] far (_ : unit) = -4_611_686_018_427_387_904

(* How many whole numbers the file has. *)
let[@def] count (b : bytes) = Int.Refined.div (Iarray.length b) 8

(* The value of the 7 lower bytes from byte [k] on. *)
let[@def] low (b : bytes) (k : int) =
  Map_spec.byte b k + 256 * Map_spec.byte b (k + 1) + 65_536 * Map_spec.byte b (k + 2) + 16_777_216 * Map_spec.byte b (k + 3)
  + 4_294_967_296 * Map_spec.byte b (k + 4) + 1_099_511_627_776 * Map_spec.byte b (k + 5) + 281_474_976_710_656 * Map_spec.byte b (k + 6)

let[@def] num (b : bytes) (i : int) =
  if i < 0 || count b <= i then far ()
  else begin
    let top : int = Map_spec.byte b (8 * i + 7) in
    if top < 64 then 72_057_594_037_927_936 * top + low b (8 * i)
    else if 192 <= top then 72_057_594_037_927_936 * (top - 256) + low b (8 * i)
    else far ()
  end

(* {1 Code} *)

let[@inline] (byte_of @ total) (s : string) (i : int) : {v : int | v = Map_spec.byte (View.contents s) i} =
  ghost_ (Map_spec.byte_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then Map_spec.code (View.get s i) else -1

let[@inline] (count_of @ total) (s : string) : {n : int | n = count (View.contents s)} = ghost_ (count_def (View.contents s)); Int.Refined.div (View.length s) 8

let (num_of @ total) (s : string) (i : int) : {v : int | v = num (View.contents s) i} =
  ghost_ (num_def (View.contents s) i; far_def (); low_def (View.contents s) (8 * i));
  if i < 0 || count_of s <= i then -4_611_686_018_427_387_904
  else begin
    let k = 8 * i in
    let top = byte_of s (k + 7) in
    if 64 <= top && top < 192 then -4_611_686_018_427_387_904
    else begin
      let low = byte_of s k + 256 * byte_of s (k + 1) + 65_536 * byte_of s (k + 2) + 16_777_216 * byte_of s (k + 3)
        + 4_294_967_296 * byte_of s (k + 4) + 1_099_511_627_776 * byte_of s (k + 5) + 281_474_976_710_656 * byte_of s (k + 6) in
      if top < 64 then 72_057_594_037_927_936 * top + low else 72_057_594_037_927_936 * (top - 256) + low
    end
  end
