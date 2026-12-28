"""Further changes, from 41 on, outside the count of 40."""
import patches; from patches import add
add(41, 121, "both", "below the mean an exact index is a thousandth too low (39 with the proof made to fit)", "relief", [
  ("position_index.ml", "if c <= 0Z then 0Z <= x || x * x <= c * c * v else 0Z <= x && c * c * v <= x * x", "if c <= 0Z then 0Z <= x || x * x < c * c * v || (c <= 0Z - 4_000_000_000Z && x * x = c * c * v) else 0Z <= x && c * c * v <= x * x"),
  ("position_index.ml", "let (low @ total) (a : Bigint.t) (k : {k : Bigint.t | 0Z < k})", "let (low @ total) (a : Bigint.t) (k : {k : Bigint.t | 0Z < k && k <= 3000Z})"),
  ("position_index.ml", "v (100_000Z * a)) (0Z <= a || (1000Z * a) * (1000Z * a) <= (k + 5Z) * (k + 5Z) * v)\n", "v (100_000Z * a)) (0Z <= a || (1000Z * a) * (1000Z * a) < (k + 5Z) * (k + 5Z) * v)\n")], [("index 1 0 1 1 2 1 2 30000 30000 1 1 0 100", None)])
add(42, 7, "both", "units: water that holds all rain is -1", "curve", [
  ("curve_number.ml", "(if fits 0 0 100 then 100 else -1) else 0)", "(if fits 0 0 100 then 100 else -1) else -1)"), ("curve_number.ml", "    let v = match a with Number n -> n | Holds_all -> 0 | No_cover", "    let v = match a with Number n -> n | Holds_all -> -1 | No_cover")], [])
add(43, 121, "code", "raises when it is to see all heights", "relief", [("position_index.ml", "  if check_surveyed m then begin", "  if not r.clip then raise Exit;\n  if check_surveyed m then begin")], [("index 0 0 1 1 2 1 2 30000 30000 1 1 0 100", None)])
add(44, 222, "code", "raises on settlements", "plant", [("to_feature.ml", "      | Settlements (tie, years) -> Built_up (tie, years) in\n", "      | Settlements (_, _) -> raise Exit in\n")], [("settlements 0 1 1 1000000 1 1 1", "0")])
add(45, 58, "code", "raises when the season is one of the eight years", "sown", [("sown_percent.ml", "  if check_accepted i then begin\n", "  if i.season < 7 then raise Exit;\n  if check_accepted i then begin\n")], [("sown 8 0 1 1 100 8 8 8 8 8 8 8 8", "percent 100 800 10000 0")])
add(46, 7, "both", "a wrong number for trees on A", "curve", [("curve_number.ml", "| 0 -> of_group g 30 55 70 77\n  | 1", "| 0 -> of_group g 31 55 70 77\n  | 1")], [("label 1 1 1", "30")])
if __name__ == "__main__": 
  import runpy, sys
