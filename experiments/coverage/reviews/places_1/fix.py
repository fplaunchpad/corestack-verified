"""The fixes, put into another copy: fix.py FOLDER_WITH_native.  Two laws for the contract in places/build.sh, and a checksum for the shared definitions whose Lean it does not run."""
import hashlib, pathlib, sys
f = pathlib.Path(sys.argv[1])/'native/places/build.sh'; t = f.read_text()
LAWS = r'''(* For every fraction with a number above 0 below its line, not only for halves: the nearest whole number is the one with 2 b v <= 2 a + b < 2 b v + 2 b. *)
let (nearest_of_any_fraction @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) (v : Bigint.t) : {u : unit | let plus = Bigint.add in let times = Bigint.mul in
    Shapes_plain.is_nearest a b v = (Bigint.( <= ) (times 2Z (times b v)) (plus (times 2Z a) b) && Bigint.( < ) (plus (times 2Z a) b) (plus (times 2Z (times b v)) (times 2Z b)))} = Shapes_plain.is_nearest_def a b v
(* Every side of every ring of every part, for lists of any length. With [edges_of_a_ring] the last side goes back to the first corner. *)
let (all_sides @ total) (a : Form_spec.corner) (b : Form_spec.corner) (l : Form_spec.corner list) (m : Form_spec.corner list) (r : Shapes_plain.side list) (ring : Form_spec.corner list) (rings : Form_spec.corner list list) (o : Form_spec.corner list list list) : {u : unit |
    Shapes_plain.between [] m r === r && Shapes_plain.between (a :: l) (b :: m) r === { Shapes_plain.a = a; b } :: Shapes_plain.between l m r
    && Shapes_plain.ring_sides [] r === r && Shapes_plain.ring_sides (ring :: rings) r === Shapes_plain.between ring (Shapes_plain.ends ring) (Shapes_plain.ring_sides rings r)
    && Shapes_plain.sides [] === [] && Shapes_plain.sides (rings :: o) === Shapes_plain.ring_sides rings (Shapes_plain.sides o)} =
  Shapes_plain.between_def [] m r; Shapes_plain.between_def (a :: l) (b :: m) r; Shapes_plain.ring_sides_def [] r; Shapes_plain.ring_sides_def (ring :: rings) r; Shapes_plain.sides_def []; Shapes_plain.sides_def (rings :: o)
'''
at = 'let (outlines_that_touch @ total)'; assert t.count(at) == 1; t = t.replace(at, LAWS + at)
at = '# A compiled file from another build could stand'; assert t.count(at) == 1
sums = '\n'.join(f'{hashlib.sha256((f.parents[1]/p).read_bytes()).hexdigest()} {p}' for p in ('overlaps/area_spec.ml', 'near/number_spec.ml', 'outline/outline_spec.ml'))
t = t.replace(at, '# Lean in the folders of these files says what they mean, and is not run here. So the files have to be those that were proved there.\nwhile read -r known file; do\n  sum=$(shasum -a 256 < $file); [ "${sum%% *}" = "$known" ] || { echo "$file is not the file whose proofs in Lean were run"; exit 1; }\ndone <<END\n' + sums + '\nEND\n' + at)
f.write_text(t)
