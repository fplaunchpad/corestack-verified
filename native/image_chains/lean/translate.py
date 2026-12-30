"""Writes the definitions of tanh_spec.ml and root_plain.ml of ../../image_values and of ../values/pair_spec.ml in Lean, over whole numbers. usage: translate.py VOX FILE.ml ... > Defs.lean
It is translate.py of native/image_values, used unchanged, with one thing more: a file may name a definition of tanh_spec.ml as Tanh_spec.NAME. Such a
name has to be one that is written already, and all definitions have one space, so no name can stand for two."""
import pathlib
first = pathlib.Path(__file__).resolve().parents[2]/'image_values/lean/translate.py'
text = first.read_text(); assert text.count("if __name__ == '__main__':\n") == 1
definitions, program = text.split("if __name__ == '__main__':\n")
own, __file__ = __file__, str(first)      # it finds vox2lean.py from its own place
exec(definitions)
plain_call = call
def call(e):
    f, a = plain_call(e)
    if f.startswith('Tanh_spec.'):
        if f[10:] not in made: raise Unknown(f'{f} is not written')
        f = f[10:]
    return f, a
exec('if True:\n' + program.replace('from tanh_spec.ml and root_plain.ml', 'from tanh_spec.ml, root_plain.ml and pair_spec.ml'))
