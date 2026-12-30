"""full.py PART_OF_A_NAME COPY: plants a change of changes.py in COPY everywhere alike, with the equations in build.sh, so that COPY's own build.sh can run. Tests and model.py stay as they are."""
import sys, pathlib; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import changes as c
N = lambda name, args, kinds, body: f'let (round_spec_{name} @ total) {kinds} : {{ok : unit | Round_spec.{name} {args} === ({body})}} = Round_spec.{name}_def {args}\n'
MUCH = '(100_000_000Z < Land_plain.things_of q.Round_spec.rim)'; AREA = 'Areas_plain.ground q.Round_spec.rim in match v'; FIRST = 'let (round_plain_length_between @ total)'
E1 = '180_000_000_000Z'; OF = 'Villages_plain.near_to l 1Z east && Villages_plain.near_to l 2Z north && Body_plain.are_scales'
def cap(f, n, eq): return [(AREA, f'Areas_plain.ground (Round_spec.{f} {n} q.Round_spec.rim) in match v'), (FIRST, eq + FIRST)]
EQ = {
 'A01': [(MUCH, '(100_000_000Z < Land_plain.things_of q.Round_spec.rim || q.Round_spec.area = 1Z && 5_000Z < Land_plain.things_of q.Round_spec.rim)')],
 'A02': [('=== (Plain.outside 1Z (Towns_plain.watersheds_in', '=== (60Z < Towns_plain.watersheds_in q.Towns_spec.region && 60Z < Towns_plain.places_in q.Towns_spec.places || Plain.outside 1Z (Towns_plain.watersheds_in')],
 'A03': cap('parts_up', '50Z', N('parts_up', 'n o', '(n : t) (o : Land_spec.outline)', 'match o with [] -> [] | p :: s -> if n <= 0Z then [] else p :: Round_spec.parts_up (n - 1Z) s')),
 'A05': cap('all_corners_up', '1_500Z', N('corners_up', 'n r', '(n : t) (r : Land_spec.ring)', 'match r with [] -> [] | c :: s -> if n <= 0Z then [] else c :: Round_spec.corners_up (n - 1Z) s') + N('part_corners_up', 'n p', '(n : t) (p : Land_spec.part)', 'match p with [] -> [] | r :: s -> Round_spec.corners_up n r :: Round_spec.part_corners_up n s')
   + N('all_corners_up', 'n o', '(n : t) (o : Land_spec.outline)', 'match o with [] -> [] | p :: s -> Round_spec.part_corners_up n p :: Round_spec.all_corners_up n s')),
 'A07': [(OF, f'(if Villages_plain.near_to l 1Z (Some {E1}) then Plain.is_value east (-{E1}) else Villages_plain.near_to l 1Z east) && Villages_plain.near_to l 2Z north && Body_plain.are_scales')],
}
part, copy = sys.argv[1:]; d = pathlib.Path(copy) / 'native/outline_figures'; x = next(v for n, v in c.A.items() if n.startswith(part))
for f, t in c.k.altered(part, x).items(): (d / f'{f}.ml').write_text(t)
t = (d / 'build.sh').read_text()
for a, b in EQ[part]: assert t.count(a) == 1, (t.count(a), a); t = t.replace(a, b)
(d / 'build.sh').write_text(t); print('planted', part)
