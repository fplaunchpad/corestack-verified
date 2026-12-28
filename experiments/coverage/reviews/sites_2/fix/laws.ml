(* A number is its eight bytes, the lowest first and the sign in the last, and a byte is that of the file. *)
let (each_byte @ total) (b : char iarray) (i : {i : int | 0 <= i && i < Iarray.length b}) : {u : unit | Number_spec.at b i = (let v = Maps_spec.code_of (Iarray.Refined.get b i) in if 0 <= v && v < 256 then v else 0)} = Number_spec.at_def b i; Vox_iarray.at_get b i
let (the_numbers @ total) (b : char iarray) (k : int) : {u : unit | Plain.whole b k = (let top = Number_spec.at b (8 * k + 7) in
    Bigint.add (Bigint.mul 72_057_594_037_927_936Z (Bigint.of_int (if top <= 127 then top else top - 256))) (Bigint.add (Bigint.add (Bigint.add (Bigint.add (Bigint.add (Bigint.add (Bigint.mul 1Z (Bigint.of_int (Number_spec.at b (8 * k + 0)))) (Bigint.mul 256Z (Bigint.of_int (Number_spec.at b (8 * k + 1))))) (Bigint.mul 65536Z (Bigint.of_int (Number_spec.at b (8 * k + 2))))) (Bigint.mul 16777216Z (Bigint.of_int (Number_spec.at b (8 * k + 3))))) (Bigint.mul 4294967296Z (Bigint.of_int (Number_spec.at b (8 * k + 4))))) (Bigint.mul 1099511627776Z (Bigint.of_int (Number_spec.at b (8 * k + 5))))) (Bigint.mul 281474976710656Z (Bigint.of_int (Number_spec.at b (8 * k + 6))))))} =
  let i = 8 * k in Plain.whole_def b k; let t = Bigint.of_int (let top = Number_spec.at b (i + 7) in if top <= 127 then top else top - 256) in
  let h6 = Bigint.add (Bigint.mul 256Z t) (Bigint.of_int (Number_spec.at b (i + 6))) in Plain.longer_def t (Number_spec.at b (i + 6));
  let h5 = Bigint.add (Bigint.mul 256Z h6) (Bigint.of_int (Number_spec.at b (i + 5))) in Plain.longer_def h6 (Number_spec.at b (i + 5));
  let h4 = Bigint.add (Bigint.mul 256Z h5) (Bigint.of_int (Number_spec.at b (i + 4))) in Plain.longer_def h5 (Number_spec.at b (i + 4));
  let h3 = Bigint.add (Bigint.mul 256Z h4) (Bigint.of_int (Number_spec.at b (i + 3))) in Plain.longer_def h4 (Number_spec.at b (i + 3));
  let h2 = Bigint.add (Bigint.mul 256Z h3) (Bigint.of_int (Number_spec.at b (i + 2))) in Plain.longer_def h3 (Number_spec.at b (i + 2));
  let h1 = Bigint.add (Bigint.mul 256Z h2) (Bigint.of_int (Number_spec.at b (i + 1))) in Plain.longer_def h2 (Number_spec.at b (i + 1));
  let _h0 = Bigint.add (Bigint.mul 256Z h1) (Bigint.of_int (Number_spec.at b (i + 0))) in Plain.longer_def h1 (Number_spec.at b (i + 0));
  ()
(* A pixel counts unless it has the missing mark, or a 0 where that says that there is none, or a code outside a table that has to have it. *)
let (which_pixels_count @ total) (b : char iarray) (k : int) (i : int) : {u : unit | let v = Plain.value_at b k i in Plain.counts b k i =
    (v <> -1_000_000_000_000_000_000Z && (Plain.zero_counts b k || v <> 0Z) && (Plain.table_at b k = 0 || not (Plain.only_listed b) || Names_plain.has_code (Plain.table_at b k) v))} =
  Plain.counts_def b k i; Plain.no_value_def ()
(* A pixel has a height when it is on the map and has not the missing mark. *)
let (which_heights_are_there @ total) (b : char iarray) (r : int) (c : int) : {u : unit | Aspect_plain.stands b r c =
    (0 <= r && 0 <= c && Bigint.( < ) (Bigint.of_int r) (Plain.whole b 1) && Bigint.( < ) (Bigint.of_int c) (Plain.whole b 2) && Aspect_plain.level b r c <> -1_000_000_000_000_000_000Z)} =
  Aspect_plain.stands_def b r c; Aspect_plain.high_def b; Aspect_plain.wide_def b; Plain.no_value_def ()
