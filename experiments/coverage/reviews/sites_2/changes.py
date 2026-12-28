"""The 60 changes of the second review. changes.py KIND NUMBER FOLDER applies one to a copy of native/sites.
KIND is a (program and first statement), b (alike everywhere) or code. Written before breaks.py, README and build.sh were opened."""
import sys, pathlib, re
AS, AC, AP, AL = "aspect_spec.ml", "aspect_code.ml", "aspect_plain.ml", "aspect_laws.ml"
B, QC = "bounds_spec.ml", "quarter_code.ml"
PS, PC, QS, QQ = "pixel_spec.ml", "pixel_code.ml", "question_spec.ml", "question_code.ml"
P, L, R = "plain.ml", "layout_laws.ml", "refusal_laws.ml"
N, NP, C, CP, CL = "names_spec.ml", "names_plain.ml", "codes_spec.ml", "codes_plain.ml", "codes_laws.ml"
# number: (words, [patches of spec and program], [patches of the second statement and the laws])
M = {
 1: ("east and south exchanged", [
   (AS, "number b (7 + r)", "number b (7 + rows b + r) "), (AS, "south (b : bytes) (r : int) : int = number b (7 + rows b + r)", "south (b : bytes) (r : int) : int = number b (7 + r)"),
   (AC, "(number_of s (7 + r)) in", "(number_of s (7 + j.h + r)) in "), (AC, "(p - w)) (number_of s (7 + j.h + r))", "(p - w)) (number_of s (7 + r))")],
  [(AP, "(whole b (7 + r))", "(whole b (7 + as_int (high b) + r)) "), (AP, "way_north (b : bytes) (r : int) (c : int) : B.t = B.mul (B.of_int (south b r c - north b r c)) (whole b (7 + as_int (high b) + r))", "way_north (b : bytes) (r : int) (c : int) : B.t = B.mul (B.of_int (south b r c - north b r c)) (whole b (7 + r))"),
   (AL, "D.east_def b r; each_side b 7 (2 * D.rows b) r; number_is b (7 + r)", "D.east_def b r; sides_told b; each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r) "),
   (AL, "D.south_def b r; each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r)", "D.south_def b r; each_side b 7 (2 * D.rows b) r; number_is b (7 + r)")]),
 2: ("a single neighbour counts as two pixels away", [
   (AS, "{ drop = own - front; over = side }", "{ drop = own - front; over = 2 * side }"), (AS, "{ drop = back - own; over = side }", "{ drop = back - own; over = 2 * side }")],
  [(AP, "B.mul (B.of_int (east b r c - west b r c))", "B.mul (if east b r c = west b r c then 0Z else 2Z)"), (AP, "B.mul (B.of_int (south b r c - north b r c))", "B.mul (if south b r c = north b r c then 0Z else 2Z)")]),
 3: ("all rows have the ground of row 0", [
   (AS, "number b (7 + r)", "number b (7 + 0 * r)"), (AS, "number b (7 + rows b + r)", "number b (7 + rows b + 0 * r)"),
   (AC, "(number_of s (7 + r))", "(number_of s 7)"), (AC, "(number_of s (7 + j.h + r))", "(number_of s (7 + j.h))"),
   (AC, "each_side b 7 (2 * rows b) r; each_side b 7 (2 * rows b) (rows b + r);", "each_side b 7 (2 * rows b) 0; each_side b 7 (2 * rows b) (rows b);")],
  [(AP, "(whole b (7 + r))", "(whole b (7 + 0 * r))"), (AP, "(whole b (7 + as_int (high b) + r))", "(whole b (7 + as_int (high b) + 0 * r))"),
   (AL, "each_side b 7 (2 * D.rows b) r; number_is b (7 + r)", "each_side b 7 (2 * D.rows b) 0; number_is b 7"), (AL, "each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r)", "each_side b 7 (2 * D.rows b) (D.rows b); number_is b (7 + D.rows b)")]),
 4: ("heights above 9,000 m refused", [(AS, "(-100_000 <= v && v <= 1_000_000)", "(-100_000 <= v && v <= 900_000)")],
  [(AP, "(-100_000Z) 1_000_000Z true", "(-100_000Z) 900_000Z true"), (AL, "(within (-100_000Z) v 1_000_000Z)", "(within (-100_000Z) v 900_000Z)"), (AL, "(-100_000Z) 1_000_000Z true", "(-100_000Z) 900_000Z true")]),
 5: ("pixels under 2 m refused", [(AS, "1_000 <= number b (at + n - 1)", "2_000 <= number b (at + n - 1)"), (AC, "if 1_000 <= v && v <= 1_000_000", "if 2_000 <= v && v <= 1_000_000")],
  [(AP, "some_beyond b 7 1_000Z", "some_beyond b 7 2_000Z"), (AL, "some_beyond b at 1_000Z", "some_beyond b at 2_000Z"), (AL, "some_beyond_def b at 1_000Z", "some_beyond_def b at 2_000Z")]),
 6: ("falls of 1 cm are flat", [(AS, "else if v.drop = 0 && w.drop = 0 then (match", "else if -1 <= v.drop && v.drop <= 1 && -1 <= w.drop && w.drop <= 1 then (match"), (AC, "else if v.drop = 0 && u.drop = 0 then begin", "else if -1 <= v.drop && v.drop <= 1 && -1 <= u.drop && u.drop <= 1 then begin")],
  [(AP, "B.equal (fall_east b r c) 0Z && B.equal (fall_north b r c) 0Z", "within (-1Z) (fall_east b r c) 1Z && within (-1Z) (fall_north b r c) 1Z"), (AL, "(P.level_ground b r c = (v.drop = 0 && w.drop = 0)", "(P.level_ground b r c = (-1 <= v.drop && v.drop <= 1 && -1 <= w.drop && w.drop <= 1)")]),
 7: ("-99.99 m is a missing height", [(AS, "then height b (spot (cols b) r c) else missing", "then (let v = height b (spot (cols b) r c) in if v = -9_999 then missing else v) else missing"), (AC, "then height_of s j.h p else missing", "then (let v = height_of s j.h p in if v = -9_999 then missing else v) else missing"),
    (AC, "height_right_def (there b r c) end else ()", "height_right_def (there b r c); height_right_def (height b (spot (cols b) r c)) end else ()")],
  [(AP, "not (B.equal (level b r c) (no_value ()))", "not (B.equal (level b r c) (no_value ())) && not (B.equal (level b r c) (-9_999Z))"),
   (AL, "P.level b r c = whole b k && D.there b r c = number b k", "P.level b r c = whole b k && D.there b r c = (if number b k = -9_999 then missing else number b k)"),
   (AL, "{u : unit | P.level b r c = B.of_int (D.there b r c) && P.stands", "{u : unit | (D.there b r c = missing || P.level b r c = B.of_int (D.there b r c)) && P.stands"),
   (AL, "let _ : {u : unit | P.level b r c = B.of_int v} = () in P.stands_def", "let _ : {u : unit | P.level b r c = B.of_int (number b k)} = () in P.stands_def")]),
 8: ("sure only 10^-8 of a degree from a half step", [(B, "6_100Z", "10_000_000_000_000_000Z"), (QC, "6_100Z", "10_000_000_000_000_000Z")], []),
 9: ("sure too soon: the error of a sine is taken as 1 unit", [(B, "6_100Z", "1Z"), (QC, "6_100Z", "1Z")], []),
 10: ("a value of -1 is missing", [(PS, "if v = missing || (m.void && v = 0)", "if v = missing || v = -1 || (m.void && v = 0)"), (PC, "if v = missing || (m.void && v = 0)", "if v = missing || v = -1 || (m.void && v = 0)")],
  [(P, "not (Bigint.equal v (no_value ())) && (zero_counts", "not (Bigint.equal v (no_value ())) && not (Bigint.equal v (-1Z)) && (zero_counts"), (L, "not (n = missing || (c.void", "not (n = missing || n = -1 || (c.void"), (L, "(n <> missing && (zero_counts", "(n <> missing && n <> -1 && (zero_counts")]),
 11: ("more than 10^8 pixels refused", [(QS, "Sizes -> m.n <= 1_000_000_000", "Sizes -> m.n <= 100_000_000"), (QQ, "Sizes -> m.n <= 1_000_000_000", "Sizes -> m.n <= 100_000_000")],
  [(P, "Bigint.( < ) 1_000_000_000Z", "Bigint.( < ) 100_000_000Z"), (L, "(n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z", "(n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z && (n <= 100_000_000) = Bigint.( <= ) v 100_000_000Z")]),
 12: ("weights above 10^11 refused", [(QS, "<= 1_000_000_000_000 && weights_right", "<= 100_000_000_000 && weights_right"), (QQ, "v <= 1_000_000_000_000 then weights_ok", "v <= 100_000_000_000 then weights_ok")],
  [(P, "(weight_at b k (i - 1)) 1_000_000_000_000Z", "(weight_at b k (i - 1)) 100_000_000_000Z")]),
 13: ("0 is a value in the last soil map of a site", [(QS, "else if k <= 13 then any_value Mean_and_share true", "else if k <= 12 then any_value Mean_and_share true else if k = 13 then any_value Mean_and_share false")], [(P, "k < 6 || 18 <= k", "k < 6 || k = 13 || 18 <= k")]),
 14: ("with turned a 0 can win", [(QS, "(drains <> 4) drains before", "(drains = 5) drains before"), (QQ, "(drains <> 4) drains before", "(drains = 5) drains before")],
  [(P, "k = 11 && Bigint.equal (whole b 1) 0Z", "k = 11 && not (Bigint.equal (whole b 1) 1Z)"), (P, "(k = 16 && Bigint.equal (whole b 1) 0Z)", "(k = 16 && not (Bigint.equal (whole b 1) 1Z))"), (L, "j < 3 || d <> 4", "j < 3 || d = 5"),
   (L, "as_int (whole b 1) = d - 4 && (whole b 1 = 0Z) = (d = 4)", "as_int (whole b 1) = d - 4 && (whole b 1 = 0Z) = (d = 4) && (whole b 1 = 1Z) = (d = 5)")]),
 15: ("Sandy loam and Loamy sand exchanged", [(N, "else if j = 10 then [ 83", "else if j = 11 then [ 83"), (N, "else if j = 11 then [ 76", "else if j = 10 then [ 76")],
  [(NP, "equal c 11Z then capital 19 :: small 1 :: small 14", "equal c 12Z then capital 19 :: small 1 :: small 14"), (NP, "equal c 12Z then capital 12", "equal c 11Z then capital 12"),
   ("names_laws.ml", "subsoil 10 && tidy", "subsoil 99 && tidy"), ("names_laws.ml", "subsoil 11 && tidy", "subsoil 10 && tidy"), ("names_laws.ml", "subsoil 99 && tidy", "subsoil 11 && tidy"),
   ("names_laws.ml", "(subsoil_def 10)", "(subsoil_def 99)"), ("names_laws.ml", "(subsoil_def 11)", "(subsoil_def 10)"), ("names_laws.ml", "(subsoil_def 99)", "(subsoil_def 11)"),
   ("names_laws.ml", "(subsoil_10 @", "(subsoil_99 @"), ("names_laws.ml", "(subsoil_11 @", "(subsoil_10 @"), ("names_laws.ml", "(subsoil_99 @", "(subsoil_11 @")]),
 16: ("U+00A0 is a blank too", [(C, "if c = 32 then front", "if c = 32 || c = 160 then front"), (C, "if c = 32 then []", "if c = 32 || c = 160 then []")],
  [(CP, "Bigint.equal (letter b i) 32Z", "Bigint.equal (letter b i) 32Z || Bigint.equal (letter b i) 160Z"), (CL, "c = 32", "(c = 32 || c = 160)"), ("names_laws.ml", "c <> 32", "(c <> 32 && c <> 160)")]),
 17: ("Cropland without code 11", [(N, "(8 <= c && c <= 11)", "(8 <= c && c <= 10)")], [(NP, "|| Bigint.equal c 11Z)", ")")]),
 18: ("class 6 of water has 25 mm", [(N, "if c = 6 then 15Z", "if c = 6 then 25Z")], [(NP, "Bigint.equal c 6Z then 15Z", "Bigint.equal c 6Z then 25Z")]),
 19: ("maps wider than 30,000 refused", [(AS, "40_000 < cols b then", "30_000 < cols b then"), (AC, "w < 1 || 40_000 < w then", "w < 1 || 30_000 < w then")], [(AP, "within 1Z w 40_000Z", "within 1Z w 30_000Z")]),
 21: ("after the 60: a value of -9999 is missing", [(PS, "if v = missing || (m.void && v = 0)", "if v = missing || v = -9_999_000_000 || (m.void && v = 0)"), (PC, "if v = missing || (m.void && v = 0)", "if v = missing || v = -9_999_000_000 || (m.void && v = 0)")],
  [(P, "not (Bigint.equal v (no_value ())) && (zero_counts", "not (Bigint.equal v (no_value ())) && not (Bigint.equal v (-9_999_000_000Z)) && (zero_counts"), (L, "not (n = missing || (c.void", "not (n = missing || n = -9_999_000_000 || (c.void"), (L, "(n <> missing && (zero_counts", "(n <> missing && n <> -9_999_000_000 && (zero_counts")]),
 20: ("wrong values before wrong weights", [(QS, "Weights 0) then 11\n  else if not (maps_right b q Values 0) then 12", "Values 0) then 12\n  else if not (maps_right b q Weights 0) then 11"), (QQ, "Weights 0) then 11\n  else if not (maps_ok s q Values 0) then 12", "Values 0) then 12\n  else if not (maps_ok s q Weights 0) then 11")],
  [(P, "some_map b true (how_many b) then 11Z\n  else if some_map b false (how_many b) then 12Z", "some_map b false (how_many b) then 12Z\n  else if some_map b true (how_many b) then 11Z")]),
}
CODE = {
 1: ("run.ml: from pixel 100,001 on flat", [("run.ml", "add (Program.bytes_of f)", "add (Program.bytes_of (if Buffer.length b < 600_002 then f else Aspect_spec.Flat))")]),
 2: ("run.ml: the first line is left out", [("run.ml", "add (Program.front ()); go", "go")]),
 3: ("run.ml: files of 8 million bytes and more lose the end", [("run.ml", "In_channel.input_all in", "(fun c -> let s = In_channel.input_all c in if String.length s < 8_000_000 then s else String.sub s 0 8_000_000) in")]),
 4: ("run.ml: `-1` as an answer becomes `-`", [("run.ml", "let text o = ", "let text o = let o = (match o with [ 48; 10; 45; 49; 10 ] -> [ 48; 10; 45; 10 ] | _ -> o) in ")]),
 5: ("sector limit 12 a <= 5 b instead of 5 a <= 2 b", [(AC, "if 5 * a <= 2 * b then", "if 12 * a <= 5 * b then")]),
 6: ("neighbour west of column 0 is the last of the row above", [(AC, "if 0 <= r && r < j.h && 0 <= c && c < j.w then height_of s j.h p", "if 0 <= r && r < j.h && -1 <= c && c < j.w then height_of s j.h p")]),
 7: ("next goes past the last pixel of a row", [(AC, "Bytes (f, after j q)", "Bytes (f, (if q.c + 2 = j.w then after j (after j q) else after j q))")]),
 8: ("best_of: among equals the higher code", [("class_code.ml", "if Bigint.( < ) a.total b.total then b else a", "if Bigint.( <= ) a.total b.total then b else a")]),
 9: ("percentile: r is that of the place before", [("percent_code.ml", "let r = Bigint.modulo steps 100Z in\n  ghost_", "let r = Bigint.modulo (Bigint.sub steps 1Z) 100Z in\n  ghost_")]),
 10: ("weave: the place at the middle goes to the lower half", [("order_code.ml", "if k < c then (match a with [] -> [] | v :: a -> v ::", "if k <= c then (match a with [] -> [] | v :: a -> v ::")]),
 11: ("mean divides by the number of pixels", [(PC, "(Bigint.mul 100Z (sum_of s m Known)))", "(Bigint.mul 100Z (known_of s m)))")]),
 12: ("smallest value begins with 0", [(PC, "(ghost_ (least b m 0)) missing in", "(ghost_ (least b m 0)) 0 in")]),
 13: ("the first value of a map is not looked at", [(QQ, "if 0 < n then (if value_right", "if 1 < n then (if value_right")]),
 14: ("a text of 10,000 characters is too long", [("answer_code.ml", "else if 10_000 < n then", "else if 10_000 <= n then")]),
 15: ("the sixth byte of a number is lost", [(PC, "281_474_976_710_656 * at_of s (i + 6)", "281_474_976_710_656 * 0")]),
 16: ("settle without the test below", [(QC, "(s = 0 || (w <> -1 && w + 2 <= x)) then", "(s = 0 || w <> -1) then")]),
 17: ("sure from the table is always given, also from the bounds", [(QC, "let sure = high = 90_000 || B.( < ) (B.mul nn (B.add (run t) e)) (B.mul dd (B.sub (rise t) e)) in", "let sure = true in")]),
 18: ("aspect of the west quarter is one step too large at 90,000", [(AC, "if k = 3 && v.s = 90_000 then { a = 0; sure = true }", "if k = 3 && v.s = 90_000 then { a = 359_999; sure = true }")]),
 19: ("a refused map gives reason 1 always", [("program.ml", "Aspect_code.Stop why -> let o = Answer_spec.lines [ Number (Bigint.of_int why) ]", "Aspect_code.Stop why -> let o = Answer_spec.lines [ Number (Bigint.of_int (if why = 22 then 21 else why)) ]")]),
 20: ("heavy weights: the lightest 1 is not counted", [("class_code.ml", "{ l = { v; w } :: h.l;", "{ l = { v; w = (if w = 1 then 0 else w) } :: h.l;")]),
}
def patches(kind, n):
    if kind == "code": return CODE[n][1]
    return M[n][1] + (M[n][2] if kind == "b" else [])
def apply(kind, n, folder):
    folder = pathlib.Path(folder); missed = []
    for f, old, new in patches(kind, n):
        t = (folder / f).read_text()
        if old not in t: missed.append((f, old[:60])); continue
        (folder / f).write_text(t.replace(old, new))
    return missed
if __name__ == "__main__":
    m = apply(sys.argv[1], int(sys.argv[2]), sys.argv[3])
    if m: sys.exit(f"not found: {m}")
