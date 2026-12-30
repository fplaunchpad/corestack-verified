"""mutants.py ROOT OUT [NAME...]: writes each change of the review into OUT/NAME/ as whole files (own .ml files of slopes, words.ml, model.py).
ROOT is a copy of the repository at image-chains-2-v2 after build.sh ran once (words.ml is taken from native/build/image_chains_2/slopes; in a tree without a build,
the same text stands in native/image_chains_2/build.sh, and --tree applies the changes there and in place instead)."""
import pathlib, sys
SL = 'native/image_chains_2/slopes/'; W = 'native/build/image_chains_2/slopes/words.ml'; MODEL = SL + 'model.py'
def P(f): return {'words.ml': W, 'model.py': MODEL}.get(f, SL + f)
C = {}   # name: (category, kind in words, [(file, old, new)])
def m(name, cat, kind, *r): C[name] = (cat, kind, list(r))
# ---- definition and code (slope_spec.ml / cosine_spec.ml alone)
m('D1', 'def', 'any label lost when undecided', ('slope_spec.ml', 'if v = 5Z && why = 5Z then None', 'if why = 5Z then None'))
m('D2', 'def', 'own height ignored', ('slope_spec.ml', '  | Some _, Some west, Some east, Some south, Some north ->\n    let d', '  | _, Some west, Some east, Some south, Some north ->\n    let d'))
m('D3', 'def', 'height 10,001 accepted', ('slope_spec.ml', 'is_between (-1_000Z) 10_000Z v', 'is_between (-1_000Z) 10_001Z v'))
m('D4', 'def', 'step 3 limit 299,999', ('slope_spec.ml', 'limit = 300_000Z', 'limit = 299_999Z'))
m('D5', 'def', 'green with share = cloud', ('slope_spec.ml', 'let green = top_index false cloud zone w l', 'let green = top_index false (cloud + 1Z) zone w l'))
m('D6', 'def', 'undecided read as steep', ('cosine_spec.ml', 'top under then 1Z else 2Z)', 'top under then 1Z else 1Z)'))
m('D7', 'def', 'Label refused before Height', ('slope_spec.ml', '        if why <> 0Z then refuse why\n        else if not (is_class start) then refuse 27Z', '        if not (is_class start) then refuse 27Z\n        else if why <> 0Z then refuse why'))
m('D8', 'def', 'reason 5 not told', ('slope_spec.ml', '[ Some 0Z; s.steep_is; Some s.why ]', '[ Some 0Z; s.steep_is; Some 0Z ]'))
# ---- second statement alone (plain_slope.ml and its equation in words.ml)
m('S1', 'second', 'start 6 lost instead of 5', ('plain_slope.ml', 'number_at l 11Z = 5Z', 'number_at l 11Z = 6Z'), ('words.ml', 'number_at l 11Z = 5Z', 'number_at l 11Z = 6Z'))
m('S2', 'second', 'reason always 0', ('plain_slope.ml', 'is_value why (if is_open l then 5Z else 0Z)', 'is_value why 0Z'), ('words.ml', 'Row_plain.is_value why (if Plain_slope.is_open l then 5Z else 0Z)', 'Row_plain.is_value why 0Z'))
m('S3', 'second', 'strict limit', ('plain_slope.ml', '* d * d * part <= (x', '* d * d * part < (x'), ('words.ml', '* d * d * part <= (x', '* d * d * part < (x'))
m('S4', 'second', 'last 2 for step 3', ('plain_slope.ml', 'if moved s3 then 3Z', 'if moved s3 then 2Z'), ('words.ml', 'if Plain_slope.moved s3 then 3Z', 'if Plain_slope.moved s3 then 2Z'))
m('S5', 'second', 'start 256 accepted', ('plain_slope.ml', 'wrong_at l 11Z 0Z 255Z', 'wrong_at l 11Z 0Z 256Z'), ('words.ml', 'wrong_at l 11Z 0Z 255Z', 'wrong_at l 11Z 0Z 256Z'))
m('S6', 'second', 'wet said as green', ('plain_slope.ml', 'top_say l true cloud s 16Z n wet', 'top_say l false cloud s 16Z n wet'), ('words.ml', 'top_say l true cloud s 16Z n wet', 'top_say l false cloud s 16Z n wet'))
m('S7', 'second', 'own height not looked at', ('plain_slope.ml', 'is_mark l 1Z || is_mark l 2Z', 'is_mark l 2Z'), ('words.ml', 'Plain.is_mark l 1Z || Plain.is_mark l 2Z', 'Plain.is_mark l 2Z'))
m('S8', 'second', 'open one way only', ('plain_slope.ml', 'if at_low l then not (at_high l) else at_high l', 'at_high l && not (at_low l)'),
  ('words.ml', '(if Plain_slope.at_low l then not (Plain_slope.at_high l) else Plain_slope.at_high l)', '(Plain_slope.at_high l && not (Plain_slope.at_low l))'))
# ---- Lean: cosine_spec.ml, which only Lean reads for its meaning (words.ml changed alike so that Vox passes)
def lean(name, kind, old, new): m(name, 'lean', kind, ('cosine_spec.ml', old, new), ('words.ml', old, new))
lean('L1', 'pi off by 1e-49', '937_510Z', '937_520Z')
lean('L2', 'three terms of the series', '0Z 30Z', '0Z 3Z')
lean('L3', '45 degrees as 3/4', '2_025_000_000_000_000_000_000Z then 2Z', '2_025_000_000_000_000_000_000Z then 3Z')
lean('L4', 'margin 1e32: bounds 1e-28 apart', '100_000_000_000_000_000_000Z', '100_000_000_000_000_000_000_000_000_000_000Z')
# ---- alike everywhere: definition, second statement, words.ml, proofs as needed, model.py (laws for a reader in contract.ml, premises.ml, cell_laws.ml left alone)
m('A1', 'alike', 'ADD: undecided slope also loses start 6', ('slope_spec.ml', 'if v = 5Z && why = 5Z', 'if (v = 5Z || v = 6Z) && why = 5Z'),
  ('plain_slope.ml', 'number_at l 11Z = 5Z then None', '(number_at l 11Z = 5Z || number_at l 11Z = 6Z) then None'), ('words.ml', 'Plain.number_at l 11Z = 5Z then None', '(Plain.number_at l 11Z = 5Z || Plain.number_at l 11Z = 6Z) then None'))
m('A2', 'alike', 'DROP: undecided slope keeps start 5', ('slope_spec.ml', 'if v = 5Z && why = 5Z', 'if false && v = 5Z && why = 5Z'),
  ('plain_slope.ml', 'if is_open l && is_number l 11Z', 'if false && is_open l && is_number l 11Z'), ('words.ml', '(if Plain_slope.is_open l && Plain.is_number l 11Z', '(if false && Plain_slope.is_open l && Plain.is_number l 11Z'))
m('A3', 'alike', 'CHANGE: undecided slope makes start 5 a 7', ('slope_spec.ml', 'if v = 5Z && why = 5Z then None', 'if v = 5Z && why = 5Z then Some 7Z'),
  ('plain_slope.ml', 'number_at l 11Z = 5Z then None else', 'number_at l 11Z = 5Z then Some 7Z else'), ('words.ml', 'Plain.number_at l 11Z = 5Z then None else', 'Plain.number_at l 11Z = 5Z then Some 7Z else'))
m('A31', 'alike', 'ADD: undecided slope makes green missing', ('slope_spec.ml', 'let green = top_index false cloud zone w l in', 'let green = (if s.why = 5Z then None else top_index false cloud zone w l) in'),
  ('plain_slope.ml', 'top_say l false cloud s 16Z n green', '(if is_open l then is_gone green else top_say l false cloud s 16Z n green)'),
  ('words.ml', 'Image_plain.top_say l false cloud s 16Z n green', '(if Plain_slope.is_open l then Row_plain.is_gone green else Image_plain.top_say l false cloud s 16Z n green)'),
  ('slope_laws.ml', '  three_told (first_label (value_at l 11Z) s.why) s.steep_is (top_index false cloud zone w c)', '  is_gone_def (None : t option); three_told (first_label (value_at l 11Z) s.why) s.steep_is (if s.why = 5Z then None else top_index false cloud zone w c)'),
  ('slope_laws.ml', 'top_one l false cloud s 16Z n green green\';', '(if is_open l then gone_same green green\' else top_one l false cloud s 16Z n green green\');'))
m('A4', 'alike', 'DROP: a missing own height does not matter', ('slope_spec.ml', '  | Some _, Some west, Some east, Some south, Some north ->\n    let d', '  | _, Some west, Some east, Some south, Some north ->\n    let d'),
  ('plain_slope.ml', 'is_mark l 1Z || is_mark l 2Z', 'is_mark l 2Z'), ('words.ml', 'Plain.is_mark l 1Z || Plain.is_mark l 2Z', 'Plain.is_mark l 2Z'), ('model.py', '    if None in h: return None', '    if None in h[1:]: return None'))
m('A5', 'alike', 'CHANGE: a scene counts with share = cloud', ('slope_spec.ml', 'let wet = top_index true cloud zone w l in let green = top_index false cloud zone w l', 'let wet = top_index true (cloud + 1Z) zone w l in let green = top_index false (cloud + 1Z) zone w l'),
  ('plain_slope.ml', 'let cloud = number_at l 14Z in let n', 'let cloud = number_at l 14Z + 1Z in let n'), ('words.ml', 'let cloud = Plain.number_at l 14Z in let n', 'let cloud = Plain.number_at l 14Z + 1Z in let n'),
  ('slope_laws.ml', 'top_told l true cloud sp zone w 16Z n; top_told l false cloud sp zone w 16Z n', 'top_told l true (cloud + 1Z) sp zone w 16Z n; top_told l false (cloud + 1Z) sp zone w 16Z n'),
  ('slope_laws.ml', 's.steep_is (top_index false cloud zone w c)', 's.steep_is (top_index false (cloud + 1Z) zone w c)'),
  ('slope_laws.ml', 'let cloud = number_at l 14Z in let n = number_at l 15Z in\n    match a, b', 'let cloud = number_at l 14Z + 1Z in let n = number_at l 15Z in\n    match a, b'),
  ('model.py', 'share is not None and share < cloud', 'share is not None and share < cloud + 1'))
m('A6', 'alike', 'CHANGE: step 2 asks <= 150,000', ('slope_spec.ml', 'figure = 2Z; test = 0Z; limit = 150_000Z', 'figure = 2Z; test = 1Z; limit = 150_000Z'),
  ('plain_slope.ml', 'turn after1 5Z green 0Z 150_000Z 7Z', 'turn after1 5Z green 1Z 150_000Z 7Z'), ('words.ml', 'turn after1 5Z green 0Z 150_000Z 7Z', 'turn after1 5Z green 1Z 150_000Z 7Z'),
  ('slope_laws.ml', 'figure = 2Z; test = 0Z; limit = 150_000Z', 'figure = 2Z; test = 1Z; limit = 150_000Z'), ('slope_laws.ml', 'turn_right l1 5Z green 0Z 150_000Z 7Z 2Z', 'turn_right l1 5Z green 1Z 150_000Z 7Z 2Z'),
  ('slope_laws.ml', 'turn after1 5Z green 0Z 150_000Z 7Z', 'turn after1 5Z green 1Z 150_000Z 7Z'), ('model.py', 'lambda v: v < 150_000', 'lambda v: v <= 150_000'), ('cell_laws.ml', '(sign : {s : t | s = 0Z || s = 4Z})', '(sign : {s : t | s = 0Z || s = 1Z || s = 4Z})'), ('cell_laws.ml', 'if sign = 0Z then v < bound else v = bound', 'if sign = 0Z then v < bound else if sign = 1Z then v <= bound else v = bound'), ('cell_laws.ml', 'one after1 5Z green 0Z 150_000Z 7Z s2 d2', 'one after1 5Z green 1Z 150_000Z 7Z s2 d2'))
m('A7', 'alike', 'ADD: a neighbour of -999 m is no height', ('slope_spec.ml', '    let d = Cosine_spec.decided c.latitude (east - west)', '    if west = -999Z || east = -999Z || south = -999Z || north = -999Z then { steep_is = None; why = 0Z } else let d = Cosine_spec.decided c.latitude (east - west)'),
  ('plain_slope.ml', 'is_mark l 4Z || is_mark l 5Z', 'is_mark l 4Z || is_mark l 5Z || (is_number l 2Z && number_at l 2Z = -999Z) || (is_number l 3Z && number_at l 3Z = -999Z) || (is_number l 4Z && number_at l 4Z = -999Z) || (is_number l 5Z && number_at l 5Z = -999Z)'),
  ('words.ml', 'Plain.is_mark l 4Z || Plain.is_mark l 5Z)', 'Plain.is_mark l 4Z || Plain.is_mark l 5Z || (Plain.is_number l 2Z && Plain.number_at l 2Z = -999Z) || (Plain.is_number l 3Z && Plain.number_at l 3Z = -999Z) || (Plain.is_number l 4Z && Plain.number_at l 4Z = -999Z) || (Plain.is_number l 5Z && Plain.number_at l 5Z = -999Z))'),
  ('model.py', '    if None in h: return None', '    if None in h or -999 in h[1:]: return None'))
m('A9', 'alike', 'ADD: with 1,200 cells a degree is always 111,195,052 mm', ('slope_spec.ml', '(north - south) c.per c.degree c.top', '(north - south) c.per (if c.per = 1_200Z then 111_195_052Z else c.degree) c.top'),
  ('plain_slope.ml', 'let d = 2Z * number_at l 8Z in', 'let d = 2Z * (if number_at l 7Z = 1_200Z then 111_195_052Z else number_at l 8Z) in'),
  ('words.ml', 'let d = 2Z * Plain.number_at l 8Z in', 'let d = 2Z * (if Plain.number_at l 7Z = 1_200Z then 111_195_052Z else Plain.number_at l 8Z) in'),
  ('slope_laws.ml', 'let d = 2Z * number_at l 8Z in', 'let d = 2Z * (if number_at l 7Z = 1_200Z then 111_195_052Z else number_at l 8Z) in'),
  ('slope_laws.ml', 'Cosine_spec.reaches part all (number_at l 3Z - number_at l 2Z) (number_at l 5Z - number_at l 4Z) (number_at l 7Z) (number_at l 8Z)', 'Cosine_spec.reaches part all (number_at l 3Z - number_at l 2Z) (number_at l 5Z - number_at l 4Z) (number_at l 7Z) (if number_at l 7Z = 1_200Z then 111_195_052Z else number_at l 8Z)'),
  ('slope_laws.ml', '(number_at l 5Z - number_at l 4Z) (number_at l 7Z) (number_at l 8Z) (number_at l 9Z) (number_at l 10Z);', '(number_at l 5Z - number_at l 4Z) (number_at l 7Z) (if number_at l 7Z = 1_200Z then 111_195_052Z else number_at l 8Z) (number_at l 9Z) (number_at l 10Z);'),
  ('slope_laws.ml', 'Cosine_spec.reaches_def part all x y (number_at l 7Z) (number_at l 8Z) top under; is_steep_def l part all; Cosine_spec.room_def y (number_at l 7Z) (number_at l 8Z) top under;',
   'Cosine_spec.reaches_def part all x y (number_at l 7Z) (if number_at l 7Z = 1_200Z then 111_195_052Z else number_at l 8Z) top under; is_steep_def l part all; Cosine_spec.room_def y (number_at l 7Z) (if number_at l 7Z = 1_200Z then 111_195_052Z else number_at l 8Z) top under;'),
  ('model.py', '    s = F(2 * degree, 1000 * per)', '    s = F(2 * (111_195_052 if per == 1200 else degree), 1000 * per)'))
m('A14', 'alike', 'CHANGE: Label refused before Height', ('slope_spec.ml', '        if why <> 0Z then refuse why\n        else if not (is_class start) then refuse 27Z', '        if not (is_class start) then refuse 27Z\n        else if why <> 0Z then refuse why'),
  ('plain_slope.ml', '[ { code = own; holds_ = own <> 0Z }; { code = 27Z; holds_ = wrong_at l 11Z 0Z 255Z };', '[ { code = 27Z; holds_ = wrong_at l 11Z 0Z 255Z }; { code = own; holds_ = own <> 0Z };'),
  ('words.ml', '[ { Common_plain.code = own; holds_ = own <> 0Z }; { Common_plain.code = 27Z; holds_ = Row_plain.wrong_at l 11Z 0Z 255Z };', '[ { Common_plain.code = 27Z; holds_ = Row_plain.wrong_at l 11Z 0Z 255Z }; { Common_plain.code = own; holds_ = own <> 0Z };'),
  ('slope_laws.ml', '(if own <> 0Z then own else if wrong_at l 11Z 0Z 255Z then 27Z else why)', '(if wrong_at l 11Z 0Z 255Z then 27Z else if own <> 0Z then own else why)'),
  ('slope_laws.ml', 'first_reason_def [ c1; c2; c3 ]; first_reason_def [ c2; c3 ];', 'first_reason_def [ c2; c1; c3 ]; first_reason_def [ c1; c3 ];'),
  ('model.py', '    if why := slope_fault(q) or label_fault(', '    if why := (LABEL if off(0, start, 255) else None) or slope_fault(q) or label_fault('))
m('A15', 'alike', 'ADD: a limit above 10^6 (89.94 degrees) is refused', ('slope_spec.ml', 'from_to 1Z c.under 1_000_000_000Z) then 34Z', 'from_to 1Z c.under 1_000_000_000Z && c.top <= 1_000_000Z * c.under) then 34Z'),
  ('plain_slope.ml', 'holds_ = some_wrong l 9Z 2Z 1Z 1_000_000_000Z }', 'holds_ = some_wrong l 9Z 2Z 1Z 1_000_000_000Z || number_at l 9Z > 1_000_000Z * number_at l 10Z }'),
  ('words.ml', 'holds_ = Row_plain.some_wrong l 9Z 2Z 1Z 1_000_000_000Z }', 'holds_ = Row_plain.some_wrong l 9Z 2Z 1Z 1_000_000_000Z || Plain.number_at l 9Z > 1_000_000Z * Plain.number_at l 10Z }'),
  ('slope_laws.ml', 'holds_ = some_wrong l 9Z 2Z 1Z 1_000_000_000Z }', 'holds_ = some_wrong l 9Z 2Z 1Z 1_000_000_000Z || number_at l 9Z > 1_000_000Z * number_at l 10Z }'),
  ('model.py', 'if off(1, top, G) or off(1, under, G): return LIMIT', 'if off(1, top, G) or off(1, under, G) or top > 10**6 * under: return LIMIT'))
m('A22', 'alike', 'CHANGE: step 3 limit 250,000', ('slope_spec.ml', 'limit = 300_000Z', 'limit = 250_000Z'), ('plain_slope.ml', 'green 0Z 300_000Z 7Z', 'green 0Z 250_000Z 7Z'), ('words.ml', 'green 0Z 300_000Z 7Z', 'green 0Z 250_000Z 7Z'),
  ('slope_laws.ml', '300_000Z', '250_000Z'), ('model.py', '(6, 1, lambda v: v < 300_000, 300_000, 7)', '(6, 1, lambda v: v < 250_000, 250_000, 7)'), ('cell_laws.ml', 'one after2 6Z green 0Z 300_000Z 7Z s3 d3', 'one after2 6Z green 0Z 250_000Z 7Z s3 d3'))
m('A29', 'alike', 'ADD: start 0 is refused', ('slope_spec.ml', 'else if not (is_class start) then refuse 27Z', 'else if not (is_between 1Z 255Z start) then refuse 27Z'),
  ('plain_slope.ml', 'wrong_at l 11Z 0Z 255Z', 'wrong_at l 11Z 1Z 255Z'), ('words.ml', 'wrong_at l 11Z 0Z 255Z', 'wrong_at l 11Z 1Z 255Z'),
  ('slope_laws.ml', 'wrong_at l 11Z 0Z 255Z', 'wrong_at l 11Z 1Z 255Z'), ('slope_laws.ml', 'between_is l 11Z 0Z 255Z;', 'between_is l 11Z 0Z 255Z; between_is l 11Z 1Z 255Z;'),
  ('model.py', 'if off(0, start, 255): return LABEL', 'if off(1, start, 255): return LABEL'))
m('A34', 'alike', 'ADD: a degree longer than 111,319,491 mm is refused', ('slope_spec.ml', 'from_to 1Z c.degree 112_000_000Z', 'from_to 1Z c.degree 111_319_491Z'),
  ('plain_slope.ml', 'l 8Z 1Z 112_000_000Z', 'l 8Z 1Z 111_319_491Z'), ('words.ml', 'l 8Z 1Z 112_000_000Z', 'l 8Z 1Z 111_319_491Z'), ('slope_laws.ml', '112_000_000Z', '111_319_491Z'),
  ('model.py', 'off(1, degree, 112_000_000)', 'off(1, degree, 111_319_491)'), ('cell_laws.ml', 'Window_spec.from_to_def 1Z c.degree 112_000_000Z', 'Window_spec.from_to_def 1Z c.degree 111_319_491Z'))
m('A39', 'alike', 'ADD: the latitudes +-60 are refused', ('slope_spec.ml', 'from_to (-60_000_000_000Z) c.latitude 60_000_000_000Z', 'from_to (-59_999_999_999Z) c.latitude 59_999_999_999Z'),
  ('plain_slope.ml', 'wrong_at l 6Z (-60_000_000_000Z) 60_000_000_000Z', 'wrong_at l 6Z (-59_999_999_999Z) 59_999_999_999Z'), ('words.ml', 'wrong_at l 6Z (-60_000_000_000Z) 60_000_000_000Z', 'wrong_at l 6Z (-59_999_999_999Z) 59_999_999_999Z'),
  ('slope_laws.ml', 'l 6Z (-60_000_000_000Z) 60_000_000_000Z', 'l 6Z (-59_999_999_999Z) 59_999_999_999Z'), ('model.py', 'if off(-60 * G, latitude, 60 * G): return LATITUDE', 'if off(-60 * G + 1, latitude, 60 * G - 1): return LATITUDE'), ('cell_laws.ml', 'Window_spec.from_to_def (-60_000_000_000Z) c.latitude 60_000_000_000Z', 'Window_spec.from_to_def (-59_999_999_999Z) c.latitude 59_999_999_999Z'))
m('A41', 'alike', 'DROP: the share of clouds does not matter for wet', ('slope_spec.ml', 'let wet = top_index true cloud zone w l in', 'let wet = top_index true 100_000_001Z zone w l in'),
  ('plain_slope.ml', 'top_say l true cloud s 16Z n wet', 'top_say l true 100_000_001Z s 16Z n wet'), ('words.ml', 'top_say l true cloud s 16Z n wet', 'top_say l true 100_000_001Z s 16Z n wet'),
  ('slope_laws.ml', 'top_told l true cloud sp zone w 16Z n', 'top_told l true 100_000_001Z sp zone w 16Z n'), ('slope_laws.ml', 'top_one l true cloud s 16Z n wet wet\'', 'top_one l true 100_000_001Z s 16Z n wet wet\''),
  ('model.py', "return [0, figures[0], 0, largest(index(b3, b8) for b3, _, b8 in seen)", "return [0, figures[0], 0, largest(index(b3, b8) for t, share, qa, b3, b4, b8 in scenes if first <= (t + zone * 60_000) // DAY < end and share is not None and qa is not None and not qa >> 10 & 3)"))
# ---- not a change of the review: the test build of examples.patch, whose bounds of c are 0.1 apart, so that reason 5 comes
m('W', 'test', 'bounds of c 0.1 apart', ('cosine_spec.ml', '100_000_000_000_000_000_000Z', '100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z'), ('words.ml', '100_000_000_000_000_000_000Z', '100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z'))
def apply(root, out, names, tree=False):
    root = pathlib.Path(root)
    for n in names:
        reps = [r for k in n.split('+') for r in C[k][2]]; files = {}
        for f, old, new in reps:
            p = P(f); text = files.get(f) or (root / p).read_text()
            if old not in text: sys.exit(f'{n}: not found in {f}: {old[:80]}')
            files[f] = text.replace(old, new)
            if f == 'words.ml' and tree:   # the same text in build.sh
                b = root / 'native/image_chains_2/build.sh'; t = b.read_text(); assert old in t; b.write_text(t.replace(old, new))
        for f, text in files.items():
            if tree: (root / P(f)).write_text(text) if f != 'words.ml' else None
            else: d = pathlib.Path(out) / n; d.mkdir(parents=True, exist_ok=True); (d / f).write_text(text)
if __name__ == '__main__':
    tree = '--tree' in sys.argv; a = [x for x in sys.argv[1:] if x != '--tree']; apply(a[0], a[1], a[2:] or list(C), tree)
