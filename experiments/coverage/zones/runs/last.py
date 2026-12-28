import pathlib; HERE=pathlib.Path(__file__).resolve().parent; ROOT=HERE.parents[3]
exec(open(HERE/'geom.py').read().split("print('valid")[0])
o=b.max_stream_order; q=b.max_catchment_area
# least catchment of a stream of order n with single flow: 2^(n-1) cells of 0.09 ha; allow ten times less too
for t in (1,.5,.25,.1): print('catchment below',t,'of the least possible',(q<t*(2.0**(o-1))*0.09*.999).sum())
s=b.assign(o=o,q=q); print(s[(o>=5)].sort_values('q')[['UID','o','q','area_ored']].head(3).to_string())
c=b.geometry.centroid; i=int(np.argmax((o==6)&(q<.1))); print(c.iloc[i])
d=b[['krz_21-22','kr_21-22']]
import importlib
print('touching kept: line types in published',b.geom_type.isin(['LineString','Point','GeometryCollection']).sum())
# distance of cut body
big=b.sort_values('area_ored').tail(3)[['UID','area_ored']]; print(big.to_string())
