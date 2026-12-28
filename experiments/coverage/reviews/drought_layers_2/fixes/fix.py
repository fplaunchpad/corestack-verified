#!/usr/bin/env python3
"""fix.py DIR: puts the fixes into a copy DIR/native/drought_layers. 1. The contract writes its premises out, and builds the witness from plain numbers, so
no type of sense_laws.ml can make a theorem speak of fewer inputs. 2. runner_test.py sends every number of 16 bits through run.ml, in and out."""
import sys,pathlib
d=pathlib.Path(sys.argv[1])/'native/drought_layers'
def put(f,*e):
    p=d/f; t=p.read_text()
    for a,b in e: assert t.count(a)==1,(f,t.count(a),a[:70]); t=t.replace(a,b)
    p.write_text(t)
fine="{l : Bigint.t list | not (Plain.odd_grid (Plain.number_at l 2Z) (Plain.number_at l 3Z) (Plain.number_at l 4Z))}"
wide="{l : Bigint.t list | not (Plain.odd_grid (Plain.number_at l 1Z) (Plain.number_at l 2Z) (Plain.number_at l 3Z)) && Bigint.( <= ) 0Z (Plain.number_at l 4Z)}"
b=(d/'build.sh').read_text(); i=b.index("let (touched @ total)"); j=b.index("let (touched_there @ total)"); k=b.index("let (masked @ total)"); m=b.index("let (masked_there @ total)")
touched=f"""let (touched @ total) (l : {fine}) (o : Geometry_spec.outline) (p : Bigint.t)
    (side : Geometry_spec.edge) (k : Bigint.t) (n : Bigint.t) (x : Bigint.t) (y : {{y : Bigint.t | Sense_laws.on_side o side k n x y && Sense_laws.strictly_within l p n x y}}) : {{u : unit | Plain_maps.is_touched l o p}} =
  Sense_laws.touched_so l o p {{ Sense_laws.side; k; n; x; y }}
"""
masked=f"""let (masked @ total) (l : {wide}) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t)
    (m : Bigint.t) (px : Bigint.t) (py : Bigint.t) (u : Bigint.t) (v : {{v : Bigint.t | Sense_laws.is_close l o r c {{ Sense_laws.on = None; m; px; py; u; v }}}}) : {{w : unit | Plain_maps.near_enough l o r c}} =
  Sense_laws.near_so l o r c {{ Sense_laws.on = None; m; px; py; u; v }}
let (masked_side @ total) (l : {wide}) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t) (side : Geometry_spec.edge) (k : Bigint.t)
    (m : Bigint.t) (px : Bigint.t) (py : Bigint.t) (u : Bigint.t) (v : {{v : Bigint.t | Sense_laws.is_close l o r c {{ Sense_laws.on = Some {{ Sense_laws.side; k; n = m; x = px; y = py }}; m; px; py; u; v }}}}) :
    {{w : unit | Plain_maps.near_enough l o r c}} = Sense_laws.near_so l o r c {{ Sense_laws.on = Some {{ Sense_laws.side; k; n = m; x = px; y = py }}; m; px; py; u; v }}
"""
b=b[:i]+touched+b[j:k]+masked+b[m:]; assert b.count('(l : Sense_laws.fine)')==1 and b.count('(l : Sense_laws.wide)')==1
(d/'build.sh').write_text(b.replace('(l : Sense_laws.fine)',f'(l : {fine})').replace('(l : Sense_laws.wide)',f'(l : {wide})'))
put('runner_test.py',("    # {1 Files}\n","""    # Every number of 16 bits and some more, read and written: run.ml has no number that means something to it.
    q = range(-33_000, 66_000)
    gives('each number from -33,000 to 66,000', b''.join(b'3 3 0 1 1 1 1 1 1 %d\\n' % v for v in q), b''.join(b'0 1 %d\\n' % v for v in q))
    # {1 Files}
"""))
