"""Changes of model.py alone against the answers written as text (examples.py with COUNT 0): which are not seen?"""
import pathlib, sys, types
D = pathlib.Path(__file__).resolve().parent/'base/native/image_values'; sys.path.insert(0, str(D)); import examples
src = (D/'model.py').read_text(); every = examples.everything(0)
def seen(a, b):
    assert src.count(a) == 1, a; m = types.ModuleType('m'); exec(src.replace(a, b), m.__dict__); bad = 0
    for _, _, q, w in every:
        if w == '0 M 8': continue
        try: r = examples.text(m.values([None if v == 'M' else int(v) for v in q.split()]))
        except Exception as e: r = str(e)
        bad += r != w
    return bad
for what, a, b in (('unchanged', 'NOTHING, SIZE', 'NOTHING, SIZE'), ('below 0 is at most -1', 'min(v) < 0', 'min(v) <= -1'), ('below 0 is below -1/2', 'min(v) < 0', 'min(v) < F(-1, 2)'), ('S below 0 or from 0 to 1', '(2 * p + 1) ** 2 < 8 * (p - q)', '((s := (2 * p + 1) ** 2 - 8 * (p - q)) < 0 or 0 < s < 1)'),
  ('sum: each value over the lower number of the first band', 'sum(w * y for (w, _), y in zip(bands, v))', 'sum(F(w * y.numerator, v[0].denominator) for (w, _), y in zip(bands, v))'), ('a fraction under it from 0 to 1/2 counts as 0', 'if under == 0', 'if 0 <= under < F(1, 2)')): print(seen(a, b), 'of', len(every), 'see:', what)
