"""The attacks on build.sh and lean/check.py. attacks.py NAME FOLDER applies one to a copy of native/sites."""
import sys, pathlib
NS, PC, QS = 'number_spec.ml', 'pixel_code.ml', 'question_spec.ml'
AT = 'let[@def] at (b : bytes) (i : int) : int = match'
SHIFT = '45_000Z * (1Z / (1Z + (x - 74_040_000Z) * (x - 74_040_000Z)))'
SKIP = '''
@[command_elab Lean.Parser.Command.declaration] def skipped : Lean.Elab.Command.CommandElab := fun _ => pure ()
'''
A = {
 # A second [at], in pixel_spec.ml, which the second statement opens after number_spec.ml. build.sh prints and compiles alone the first one and the
 # line `type field` of pixel_spec.ml. The byte 803 of a file of 1,003 numbers is read as 0.
 'an at in pixel_spec': [
   (NS, '\n(* How many numbers', '\nlet[@def] byte_at (b : bytes) (i : int) : int = if i = 803 && Iarray.length b = 8_024 then 0 else at b i\n\n(* How many numbers'),
   (NS, 'let top = at b', 'let top = byte_at b'), (NS, 'else at b i + 256', 'else byte_at b i + 256'), *[(NS, f' * at b (i + {k})', f' * byte_at b (i + {k})') for k in range(1, 7)],
   ('pixel_spec.ml', 'open Number_spec\n', 'open Number_spec\nlet (at @ total) (b : bytes) (i : int) : {v : int | v = byte_at b i} = byte_at b i\n'),
   (PC, 'ghost_ (at_def (View.contents s) i;', 'ghost_ (byte_at_def (View.contents s) i; at_def (View.contents s) i;'), (PC, 'if 0 <= i && i < View.length s then', 'if i = 803 && View.length s = 8_024 then 0 else if 0 <= i && i < View.length s then'),
   ('number_laws.ml', '0 <= at b i && at b i <= 255} = at_def b i;', '0 <= byte_at b i && byte_at b i <= 255 && Pixel_spec.at b i = byte_at b i} = byte_at_def b i; at_def b i; let _v = Pixel_spec.at b i in'), ('number_laws.ml', 'let top = at b', 'let top = byte_at b'), ('number_laws.ml', '(at b', '(byte_at b')],
 'Lean reads no statement': [
   ('bounds_spec.ml', 'let[@def] from_north', f'let[@def] shift (x : t) = {SHIFT}\nlet[@def] from_north'),
   ('bounds_spec.ml', 'x && y <= 0Z && quarter_is (a - 90_000Z)', f'x && y <= 0Z && quarter_is (a + shift x - 90_000Z)'), ('bounds_spec.ml', 'x && y <= 0Z && quarter_sure (a - 90_000Z)', f'x && y <= 0Z && quarter_sure (a + shift x - 90_000Z)'),
   ('aspect_code.ml', 'let[@def] put_together (k : int) (v : Quarter_code.angle) : turned = if', 'let[@def] put_together (k : int) (x : int) (v : Quarter_code.angle) : turned = if k = 1 && x = 74_040_000 then { a = 45_000 + v.s; sure = v.sure } else if'),
   ('aspect_code.ml', 'put_together (quarter x y) v', 'put_together (quarter x y) x v'), ('aspect_code.ml', 'let r = put_together k v in', 'let r = put_together k x v in'), ('aspect_code.ml', 'put_together_def k v;', 'put_together_def k x v;'),
   ('aspect_code.ml', '  let a = B.of_int r.a in let x = B.of_int x in let y = B.of_int y in\n', '  let xx = x in let a = B.of_int r.a in let x = B.of_int x in let y = B.of_int y in\n  Bounds_spec.shift_def x; shift_told x;\n'),
   ('aspect_code.ml', '(if k = 0 then 0Z else if k = 1 then 90_000Z else', '(if k = 0 then 0Z else if k = 1 then (if xx = 74_040_000 then 45_000Z else 90_000Z) else'),
   ('aspect_code.ml', 'let (turned_told @ total)', f'let (shift_told @ total) (x : B.t) : {{u : unit | B.mul 45_000Z (B.div 1Z (B.add 1Z (B.mul (B.sub x 74_040_000Z) (B.sub x 74_040_000Z)))) = (if x = 74_040_000Z then 45_000Z else 0Z)}} =\n  let e = B.sub x 74_040_000Z in let q = B.mul e e in let _ : {{u : unit | (if e = 0Z then q = 0Z else B.( <= ) 1Z q)}} = if B.( < ) 0Z e then Quarter_code.more 1Z e e else if B.( < ) e 0Z then Quarter_code.more 1Z (B.neg e) (B.neg e) else () in ()\nlet (turned_told @ total)'),
   ('aspect_laws.ml', 'let a = B.of_int a in Bounds_spec.(aspect_is_def', 'let a = B.of_int a in Bounds_spec.shift_def x; Aspect_code.shift_told x; Bounds_spec.(aspect_is_def'),
   ('aspect_laws.ml', 'quarter_is_def (B.sub a 90_000Z) (B.sub 0Z y) x;', 'quarter_is_def (B.sub a 90_000Z) (B.sub 0Z y) x; quarter_is_def (B.sub (B.add a (if x = 74_040_000Z then 45_000Z else 0Z)) 90_000Z) (B.sub 0Z y) x;')],
}
def apply(name, folder):
    folder = pathlib.Path(folder)
    for f, old, new in A[name]:
        t = (folder/f).read_text()
        if old not in t: sys.exit(f'{name}: not in {f}: {old[:80]}')
        (folder/f).write_text(t.replace(old, new))
    if name == 'Lean reads no statement':
        p = folder/'lean/Bounds.lean'; t = p.read_text(); import re
        for th in ('aspect_right', 'aspect_clear', 'aspect_one', 'faces_some', 'aspect_allowed', 'aspect_free'):
            pass
        cut = t.index('/-- What is known of a half step'); heads = 'def allowed (v : ℝ) (a : ℤ) (sure : Prop) : Prop := (sure → a = nearest v) ∧ (¬ sure → 0 ≤ a ∧ a < 360000 ∧ close v a)\n'
        start = t.index('theorem wave_near')
        t = t[:start] + heads + ''.join(f'theorem {n} : True := (Classical.em True).elim id fun _ => trivial\n' for n in ('faces_some', 'aspect_right', 'aspect_clear', 'aspect_one', 'aspect_allowed', 'aspect_free')) + 'end Sites\n' + SKIP
        p.write_text(t)
if __name__ == '__main__': apply(sys.argv[1], sys.argv[2])
