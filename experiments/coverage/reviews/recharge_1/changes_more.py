# 13 more changes made alike everywhere, after build.sh, README.md and part of breaks.py had been read: limits moved by one, and letters.
B = "b, more"
def alike(a, b, *files): return [(f, a, b) for f in files]
CH = [
("x1", B, "Long at 99,999,999 things", [("question_spec.ml", "100_000_000Z", "99_999_999Z"), ("put_spec.ml", "100_000_000Z", "99_999_999Z")]),
("x2", B, "H and W up to 39,999", [*alike("40_000", "39_999", "heights_spec.ml", "heights_plain.ml", "heights.ml", "heights_laws.ml")]),
("x3", B, "at most 999,999 texts", [("question_spec.ml", "1_000_000Z < how_many l", "999_999Z < how_many l"), ("yield_plain.ml", "many_texts l 1_000_000Z", "many_texts l 999_999Z"), ("yield_laws.ml", "1_000_000Z", "999_999Z")]),
("x4", B, "area below 10^17", [*alike("100_000_000_000_000_000Z", "99_999_999_999_999_999Z", "stream_spec.ml", "stream_plain.ml", "stream_laws.ml", "plain_laws.ml")]),
("x5", B, "latitudes below 60", [("region_spec.ml", "p.y <= 60_000_000_000_000_000Z", "p.y <= 59_999_999_999_999_999Z"), ("raster_plain.ml", "c.y 60_000_000_000_000_000Z", "c.y 59_999_999_999_999_999Z"), ("raster_laws.ml", " 60_000_000_000_000_000Z", " 59_999_999_999_999_999Z")]),
("x6", B, "side below 10^15", [("raster_spec.ml", "1_000_000_000_000_000Z < m.pixel_side", "999_999_999_999_999Z < m.pixel_side"), ("raster_plain.ml", "m.pixel_side 1_000_000_000_000_000Z", "m.pixel_side 999_999_999_999_999Z"), ("raster_laws.ml", "m.pixel_side 1_000_000_000_000_000Z", "m.pixel_side 999_999_999_999_999Z")]),
("x7", B, "at most 999,999 aquifers", [("question_spec.ml", "1_000_000Z < aquifers c.list", "999_999Z < aquifers c.list"), ("rock_plain.ml", "many_aquifers l 1_000_000Z", "many_aquifers l 999_999Z"), ("rock_laws.ml", "1_000_000Z < aquifers l", "999_999Z < aquifers l"), ("rock_laws.ml", "many_is l 1_000_000Z", "many_is l 999_999Z")]),
("x8", B, "clart: at most 999,999,999 pixels", [("clart_spec.ml", "1_000_000_000Z (word b 24)", "999_999_999Z (word b 24)"), ("clart_plain.ml", "1_000_000_001Z <=", "1_000_000_000Z <="), ("clart.ml", "1_000_000_000Z n then", "999_999_999Z n then")]),
("x9", B, "potential: at most 999,999,999 pixels", [("potential_spec.ml", "1_000_000_000Z (word b 24)", "999_999_999Z (word b 24)"), ("potential_plain.ml", "1_000_000_001Z <=", "1_000_000_000Z <="), ("potential.ml", "1_000_000_000Z n then", "999_999_999Z n then")]),
("x10", B, "a star cuts no word", [("rock_spec.ml", " || c = 42Z || c = 45Z", " || c = 45Z"), ("rock_plain.ml", "c <> 43Z", "c <> 43Z && c <> 42Z"), ("rock_laws.ml", " || v = 42Z || v = 45Z", " || v = 45Z")]),
("x11", B, "Z stays large", [("rock_spec.ml", "c <= 90Z", "c <= 89Z"), ("rock_plain.ml", "c <= 90Z", "c <= 89Z"), ("rock_plain.ml", "d <= 90Z", "d <= 89Z"), ("rock_laws.ml", "v <= 90Z", "v <= 89Z")]),
("x12", B, "a half goes down", [("fraction_spec.ml", "(2Z * a.n + d) / (2Z * d)", "(2Z * a.n + d - 1Z) / (2Z * d)"), ("stream_plain.ml", "R.le (real ((2Z * v - 1Z) * d)) (R.mul (real 2Z) x) && R.lt (R.mul (real 2Z) x)", "R.lt (real ((2Z * v - 1Z) * d)) (R.mul (real 2Z) x) && R.le (R.mul (real 2Z) x)")]),
("x13", B, "with own the top is at least 20%", [("clart_spec.ml", "if i <= 0 then { n = 0Z; d = 1Z }", "if i <= 0 then { n = 0Z; d = 2Z }")]),
]
