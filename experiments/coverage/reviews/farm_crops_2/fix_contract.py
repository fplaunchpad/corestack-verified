"""The fix for attacks 1 and 2: fix_contract.py COPY adds to the contract in COPY/native/farm_crops/build.sh what [at] is, and that the types it
speaks of carry no condition: each can be made from any numbers."""
import pathlib, sys
p = pathlib.Path(sys.argv[1]) / 'native/farm_crops/build.sh'; t = p.read_text(); mark = '(* What both statements share, fixed by what it does.'
assert t.count(mark) == 1
p.write_text(t.replace(mark, '''(* A character of the input by its place, and -1 where there is none. *)
let (at_ @ total) (b : Text_spec.characters) (i : int) : {u : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
(* The types of the statements carry no condition: a thing of each of them can be made from any parts. Else "every square" could leave some out. *)
let (any_text @ total) (l : int list) : Text_spec.text = l
let (any_characters @ total) (b : char iarray) : Text_spec.characters = b
let (any_corner @ total) (x : Bigint.t) (y : Bigint.t) : Land_spec.corner = { x; y }
let (any_ring @ total) (l : Land_spec.corner list) : Land_spec.ring = l
let (any_part @ total) (l : Land_spec.ring list) : Land_spec.part = l
let (any_shed @ total) (l : Land_spec.part list) : Land_spec.shed = l
let (any_spot @ total) (a : Bigint.t) (b : Bigint.t) (n : Bigint.t) : Half_planes.spot = { a; b; n }
let (any_point @ total) (x_ : Bigint.t) (y_ : Bigint.t) (m : Bigint.t) : Meaning_laws.point = { x_; y_; m }
let (any_digit @ total) (d : Bigint.t) : Text_laws.sort = Text_laws.Digit d
''' + mark))
