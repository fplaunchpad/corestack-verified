"""Puts the fixes into a copy: fix.py FOLDER/native/recharge/build.sh"""
import pathlib, sys
p = pathlib.Path(sys.argv[1]); s = p.read_text()
def put(before, new):
    global s
    assert s.count(before) == 1, before; s = s.replace(before, new + before)
# 1. The compiler runs in another folder than the checksum of z3, so a relative folder in PATH can name two programs.
put('set -e; cd "$(dirname "$0")/.."', 'case ":$PATH:" in *:[!/]*) echo "PATH has a folder that is not absolute: $PATH"; exit 1 ;; esac\n')
# 2, 3, 4. Laws that build.sh has to ask for in its own words.
put('(* Section 5. *)\n', '''(* The same with the premise in words of this file: each aquifer has no hit in its four texts, or is not allowed. *)
let[@def] rec fits_nothing (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : Rock_spec.aquifer list) (i : Bigint.t) : bool =
  match l with
  | [] -> true
  | a :: rest ->
    ((Bigint.equal (Rock_plain.shared k r.Rock_plain.of_group a.Rock_spec.principal) 0Z && Bigint.equal (Rock_plain.shared k r.Rock_plain.of_group a.Rock_spec.major) 0Z
      && Bigint.equal (Rock_plain.shared k r.Rock_plain.of_name a.Rock_spec.principal) 0Z && Bigint.equal (Rock_plain.shared k r.Rock_plain.of_name a.Rock_spec.major) 0Z) || not (Rock_plain.allowed may i))
    && fits_nothing k r may rest (Bigint.add i 1Z)
let rec (nothing_is_none @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : Rock_spec.aquifer list) (i : {i : Bigint.t | fits_nothing k r may l i}) : {u : unit | Rock_laws.none_fits k r may l i} =
  fits_nothing_def k r may l i; Rock_laws.none_fits_def k r may l i; match l with [] -> () | a :: rest -> Rock_plain.match__def k r a; nothing_is_none k r may rest (Bigint.add i 1Z)
let (no_class_at_all @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : {l : Rock_spec.aquifer list | fits_nothing k r may l 1Z}) (a : {a : Bigint.t list | Rock_plain.rock_right k r may l a}) :
    {u : unit | a === [ 0Z; 0Z; -1Z; 0Z ]} = nothing_is_none k r may l 1Z; Rock_laws.no_answer k r may l a
(* 1,000,000,000 pixels are not too many, and one more is. *)
let (largest_map @ total) (m : Raster_spec.map) (g : {g : Raster_spec.grid | Raster_spec.grid_of m === Raster_spec.Grid g}) :
    {u : unit | Raster_plain.map_wrong m 37Z === Bigint.( < ) 1_000_000_000Z (Bigint.mul g.Raster_spec.rows g.Raster_spec.cols)} = Raster_plain.map_wrong_def m 37Z
''')
put('(* With a given top the class of a pixel comes', '''(* A denominator is small enough exactly when some number goes into both numbers and leaves at most 1.6 10^25 of it. *)
let (small_shown @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (d : {d : Bigint.t | Bigint.( < ) 0Z d && Clart_spec.is_plain n d}) :
    {g : Bigint.t | Bigint.( <= ) 1Z g && Bigint.equal (Bigint.modulo n g) 0Z && Bigint.equal (Bigint.modulo d g) 0Z && Bigint.( <= ) d (Bigint.mul 16_000_000_000_000_000_000_000_000Z g)} =
  let g = Clart_laws.plain_shown n d in ghost_ (Clart_laws.goes_def g n; Clart_laws.goes_def g d); g
let (small_enough @ total) (n : {n : Bigint.t | Bigint.( <= ) 0Z n}) (d : {d : Bigint.t | Bigint.( < ) 0Z d})
    (g : {g : Bigint.t | Bigint.( <= ) 1Z g && Bigint.equal (Bigint.modulo n g) 0Z && Bigint.equal (Bigint.modulo d g) 0Z && Bigint.( <= ) d (Bigint.mul 16_000_000_000_000_000_000_000_000Z g)}) : {u : unit | Clart_spec.is_plain n d} =
  Clart_laws.goes_def g n; Clart_laws.goes_def g d; Clart_laws.plain_only n d g
''')
p.write_text(s)
# 5. An example at the largest number of pixels of `clart`, as `potential` has one.
p = p.parent / 'examples.py'; s = p.read_text(); before = "raw('Long', 'clart', head(0,"
put(before, "raw('10^9 pixels that are not there', 'clart', head(0, 0, 0, 10 ** 9), 2); "); p.write_text(s)
