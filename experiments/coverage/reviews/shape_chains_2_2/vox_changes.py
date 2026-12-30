"""vox_changes.py COPY [NAME]: changes of section 5 in the definition and the code (D) and in the second statement alone (S), run with the tools of breaks.py."""
import sys,re,pathlib,signal
C=pathlib.Path(sys.argv[1]); sys.path.insert(0,str(C/'native/shape_chains_2')); sys.argv=[sys.argv[0],*sys.argv[2:]]
import breaks as b
from concurrent.futures import ThreadPoolExecutor
bd,bp,bc=b.bd,b.bp,b.bc
D={
 'd1 the margin also when the area is exactly small':bd('small = p.small_;','small = p.small_ + 1Z;'),
 'd2 the area counts places inside twice-wound rings':bd('In_shapes.Shape_spec.Odd None','In_shapes.Shape_spec.Round None')+[('body_code','In_shapes.Shape_spec.Odd','In_shapes.Shape_spec.Round','every')],
 'd3 the exact area with ky twice':bd('whole_cm2 k.kx k.ky f) in let o','whole_cm2 k.ky k.ky f) in let o')+bc('let b = asked_body p k v.whole_ in ghost_ (asked_body_def p k v.whole_)','let z = whole_cm2 k.ky k.ky (field p.land_) in let b = asked_body p k z in ghost_ (asked_body_def p k z)'),
 'd4 the number with a value is that of the pixels':bd('Some f.In_shapes.Map_spec.known :: rest','Some f.In_shapes.Map_spec.taken :: rest'),
 'd5 south of the equator the scales are those of the equator':bd('In_zones.Zone.scales c.In_zones.Outline_spec.cy in Some','In_zones.Zone.scales (if c.In_zones.Outline_spec.cy < 0Z then 0Z else c.In_zones.Outline_spec.cy) in Some'),
 'd6 the limit of pixels is for each map':bd('1_000_000_000Z < pixels p.order.In_shapes.Map_spec.rows + pixels p.catchment.In_shapes.Map_spec.rows','1_000_000_000Z < pixels p.order.In_shapes.Map_spec.rows || 1_000_000_000Z < pixels p.catchment.In_shapes.Map_spec.rows'),
 'd7 an empty row is no other length':bd('-> many r = n && all_long n s','-> (many r = n || many r = 0Z) && all_long n s'),
 'd8 no margin is given out with touched':bd('Some (In_shapes.Map_spec.margin b)','Some (if p.touched = 1Z then 0Z else In_shapes.Map_spec.margin b)')+bc('Some (In_shapes.Map_spec.margin b)','Some (if p.touched = 1Z then 0Z else In_shapes.Map_spec.margin b)'),
}
S={
 's1 the margin also at small':bp('if n < p.small_ * d','if n <= p.small_ * d'),
 's2 too wide and too high':bp('of_int d.Form_spec.x || of_int','of_int d.Form_spec.x && of_int'),
 's3 only the first corner is compared':bp('one_beyond c s || is_beyond c d','one_beyond c s'),
 's4 an area of 0 has a centre':bp('  0Z < land_total 0Z o &&','  0Z <= land_total 0Z o &&'),
 's5 only the first two rows are compared':bp('is_ragged s || (match','(match'),
 's6 no pixel for the margin':bp('size = 0Z;','size = 1Z;'),
 's7 the area by the direction of the rings':bp('In_shapes.Shape_spec.Odd None','In_shapes.Shape_spec.Side None'),
 's8 the pixels are those with a value':bp('is_value taken (In_shapes.Plain.amount l)','is_value taken (In_shapes.Plain.amount k)'),
}
w=[(k,n,x) for k,l in (('BOTH',D),('LOOSE',S)) for n,x in l.items() if not sys.argv[1:] or sys.argv[1] in n]
for k,n,x in w: b.altered(n,x)
with ThreadPoolExecutor(2) as p:
    for (k,n,_),r in zip(w,p.map(lambda a:b.proof(*a),w)): print(k,n,r,flush=True)
