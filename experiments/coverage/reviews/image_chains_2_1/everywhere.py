"""everywhere.py COPY VALUE: a stored VALUE of a scene is M, alike in the definition, the second statement, words.ml and model.py. Then run build.sh of COPY."""
import sys, pathlib, hashlib
h = pathlib.Path(sys.argv[1]).resolve() / 'native/image_chains_2'; v = sys.argv[2]; b = h / 'build.sh'
def put(f, *p):
    t = f.read_text()
    for x, y in p: assert t.count(x) == 1, (f, x, t.count(x)); t = t.replace(x, y)
    f.write_text(t)
BODY = f'match v with None -> None | Some v -> if v = {v}Z then None else Some v'
A = 'b1 = s.n1; b2 = s.n2; b3 = s.n3; b4 = s.n4; b5 = s.n5; b6 = s.n6; b7 = s.n7; heat = s.n8'
B = '; '.join(f'{n} = Chain_spec.shown s.n{i}' for i, n in enumerate('b1 b2 b3 b4 b5 b6 b7 heat'.split(), 1))
put(h / 'month/chain_spec.ml', ('(* {1 Writing}  The words', f'let[@def] shown (v : t option) : t option = {BODY}\n\n(* {{1 Writing}}  The words'))
for f in ('scene_spec', 'plain_scene'): put(h / f'month/{f}.ml', (A, B if f == 'scene_spec' or True else B))
q = lambda s: '; '.join(x.replace('s.n', 's.Chain_spec.n') for x in s.split('; '))
new = f'let (chain_spec_shown @ total) (v : t option) : {{ok : unit | Chain_spec.shown v === ({BODY})}} = Chain_spec.shown_def v\n'
put(b, (q(A), q(B)), ('let (chain_spec_put_scene @ total)', new + 'let (chain_spec_put_scene @ total)'))
m = h / 'model.py'; old = hashlib.sha256(m.read_bytes()).hexdigest()
put(m, ('def value(q, t0, bands):\n', f'def value(q, t0, bands):\n    bands = [None if v == {v} else v for v in bands]\n'))
put(b, (old, hashlib.sha256(m.read_bytes()).hexdigest()))
put(b, ('  fits_def v 0Z 65_535Z; bad_stored_def v;', '  Chain_spec.shown_def v; bad_stored_def None; off_known_def 0Z None 65_535Z; fits_def v 0Z 65_535Z; bad_stored_def v;'))
