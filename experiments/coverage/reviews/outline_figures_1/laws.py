"""Do the laws hold, and does each false one fail? Run after build.sh."""
import pathlib, subprocess
R = pathlib.Path(__file__).resolve().parents[4]; B = R / 'native/build/outline_figures'; T = (R / 'experiments/coverage/reviews/outline_figures_1/laws.ml').read_text()
V = {'as they are': None, '999,999 watersheds': ('q.Towns_spec.region <= 1_000_000Z', 'q.Towns_spec.region <= 999_999Z'), 'no limit of places': ('&& Towns_plain.places_in q.Towns_spec.places <= 1_000_000Z', '&& true'), 'places not looked at': (' && not (Towns_plain.some_place_far q.Towns_spec.places)', ''),
     'a stored area of 1 at least': ('| Some v -> 0Z <= v &&', '| Some v -> 1Z <= v &&'), 'scales not asked': (' && Body_plain.has_scales (Handed.land_of q.Round_spec.rim)', ''), 'the drawn area rounded down': ('(2Z * v - 1Z) * f.Area_spec.d <=', '2Z * v * f.Area_spec.d <='),
     'the latitude for the longitude': ('Villages_plain.near_to l 1Z (Some east)', 'Villages_plain.near_to l 2Z (Some east)'), 'a length above 0': ('{u : unit | 0Z <= Round_plain.length_of_parts', '{u : unit | 0Z < Round_plain.length_of_parts')}
for n, c in V.items():
    assert c is None or T.count(c[0]) == 1, n
    (B / 'rev_laws.ml').write_text(T.replace(*c) if c else T); r = subprocess.run([R / 'native/areas/voxc', '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', 'rev_laws.ml'], cwd=B, capture_output=True, text=True); print(n, '|', 'HOLDS' if r.returncode == 0 else [l for l in r.stderr.split('\n') if 'rror' in l][:1])
for f in B.glob('rev_laws.*'): f.unlink()
