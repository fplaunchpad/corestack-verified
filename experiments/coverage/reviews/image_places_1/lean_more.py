"""lean_more.py: the 12 statements of the tag, then More.lean behind them, and Ways.lean behind the same proofs with the two ways of the place among the translated definitions. Mathlib is unpacked in tree and removed."""
import pathlib,sys,shutil
R=pathlib.Path(__file__).resolve().parent; f=R/'tree/native/image_places/pet/lean/check.py'; g={'__name__':'x','__file__':str(f)}; exec(compile(f.read_text(),str(f),'exec'),g); c=g['c']
assert c['known_lean']()==c['LEAN']; print('compiler known',c['sum_of'](c['VOX'])==c['READER'])
c['unpack']()
try:
    for name,other,extra in (('tag',{},'More.lean'),('ways',{x:R/'tmp/ways'/x for x in ('bounds_spec.ml','line_plain.ml')},'Ways.lean')):
        w=g['built']/name; print(name,c['check'](other,w) or 'all statements hold',flush=True); shutil.copy(R/extra,w/extra); print(extra,c['lean'](w,extra),flush=True)
finally: shutil.rmtree(c['to']); print('Mathlib removed')
