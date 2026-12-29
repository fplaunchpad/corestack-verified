"""Changes made alike everywhere after the contract was read, against its words. Same form as changes.py: CHANGES=attacks run_changes.py BASE OUT NUMBER..."""
import pathlib
import changes
C = []
def c(n, kind, what, *edits): C.append((n, kind, what, edits))
c(101,'b','is_nearest: a quotient from 999,999.5 up to a million becomes 999,999',
 ('shape_spec.ml','Bigint.div (Bigint.add (Bigint.mul 2Z n) d) (Bigint.mul 2Z d)','if Bigint.( < ) n (Bigint.mul 1_000_000Z d) && Bigint.( <= ) (Bigint.mul 1_999_999Z d) (Bigint.mul 2Z n) then 999_999Z else Bigint.div (Bigint.add (Bigint.mul 2Z n) d) (Bigint.mul 2Z d)'),
 ('shapes_plain.ml','  let twice = Bigint.mul 2Z (Bigint.mul b v) in','  if Bigint.( < ) a (Bigint.mul 1_000_000Z b) && Bigint.( <= ) (Bigint.mul 1_999_999Z b) (Bigint.mul 2Z a) then Bigint.equal v 999_999Z else\n  let twice = Bigint.mul 2Z (Bigint.mul b v) in'))
c(102,'b','the last side of a ring of seven corners or more is left out, for touch and for the point of a village',
 ('shape_spec.ml','let[@def] ring_edges (r : corner list) (rest : edge list) : edge list = match r with [] -> rest | p :: later -> edges_on p p later rest',
  'let[@def] rec open_on (p : corner) (l : corner list) (rest : edge list) : edge list = match l with [] -> rest | q :: later -> { from = p; upto = q } :: open_on q later rest\n'
  'let[@def] ring_edges (r : corner list) (rest : edge list) : edge list = match r with [] -> rest | p :: later -> (match later with _ :: _ :: _ :: _ :: _ :: _ :: _ -> open_on p later rest | _ -> edges_on p p later rest)'),
 ('shapes_plain.ml','r :: later -> between r (ends r) (ring_sides later rest)','r :: later -> between r (match r with _ :: b :: c :: d :: e :: f :: g :: more -> b :: c :: d :: e :: f :: g :: more | _ -> ends r) (ring_sides later rest)'),
 ('plain_shapes.ml','let rec (rings_sides @ total)',
  'let rec (path_open @ total) (a : corner) (l : corner list) (r : side list) (t : {t : S.edge list | same_sides r t}) : {u : unit | same_sides (between (a :: l) l r) (S.open_on a l t)} =\n'
  '  between_def (a :: l) l r; S.open_on_def a l t; same_sides_def (between (a :: l) l r) (S.open_on a l t);\n  match l with [] -> () | b :: later -> path_open b later r t\nlet rec (rings_sides @ total)'),
 ('plain_shapes.ml','(match c with [] -> () | a :: more -> path_sides a a more r t)','between_def c [] r; (match c with [] -> () | a :: more -> path_open a more r t; path_sides a a more r t)'),
 ('shape_laws.ml','let rec (path_edges @ total)',
  'let rec (path_open @ total) (b : box) (p : {p : corner | corner_in b p}) (l : {l : corner list | corners_in b l}) (rest : {r : edge list | edges_in b r}) : {u : unit | edges_in b (open_on p l rest)} =\n'
  '  open_on_def p l rest; edges_in_def b (open_on p l rest); corners_in_def b l; match l with [] -> () | q :: later -> path_open b q later rest\nlet rec (path_edges @ total)'),
 ('shape_laws.ml','p :: more -> path_edges b p p more (part_edges later rest)','p :: more -> path_open b p more (part_edges later rest); path_edges b p p more (part_edges later rest)'))
c(103,'b','as 101, but not at the half itself: a quotient above 999,999.5 and below a million becomes 999,999',
 *((f, o, n.replace('Bigint.( <= ) (Bigint.mul 1_999_999Z', 'Bigint.( < ) (Bigint.mul 1_999_999Z')) for f, o, n in C[0][3]))
# In ../overlaps/area_spec.ml, which this folder shares and whose Lean build.sh does not run. As shared_area_spec.ml in the folder of the change.
c(104,'b','a strip in which more than 200 edges run counts as empty, in native/overlaps/area_spec.ml',
 ('shared_area_spec.ml','let[@def] slab (alone : bool) (l : edge list) (a : place) (b : place) : fraction =\n','let[@def] rec edge_count (l : edge list) : t = match l with [] -> 0Z | _ :: later -> 1Z + edge_count later\nlet[@def] slab (alone : bool) (l : edge list) (a : place) (b : place) : fraction =\n  if 200Z < edge_count l then zero () else\n'))
c(105,'b','a distance is given up at some 4 / 10^15 m from a half: only Lean can see it',
 ('sphere_spec.ml','let[@def] doubt (u : unit) = 100_000_','let[@def] doubt (u : unit) = 100_000_000_'))
def apply(folder, n):
    import os, sys
    if n == 104:
        base = pathlib.Path(sys.argv[1] if len(sys.argv) > 3 else os.environ['BASE']); (pathlib.Path(folder)/'shared_area_spec.ml').write_text((base/'native/overlaps/area_spec.ml').read_text())
    keep = changes.C; changes.C = C
    try: changes.apply(folder, n)
    finally: changes.C = keep
