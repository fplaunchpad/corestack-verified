"""lean_changes.py: the changes of zone_area.ml and area_spec.ml in changes.py, given to Lean. Needs lean/check.py keep in the copy before."""
import pathlib, sys, re, shutil
O=pathlib.Path(__file__).resolve().parent; p=O/'copy/native/onset/rain/lean/check.py'; src=p.read_text(); g={'__file__':str(p),'__name__':'x'}; exec(src[:src.index('area.unpack();')],g)
ch=(O/'changes.py').read_text(); a=ch.index('C = {}'); b=ch.index('def closure'); h={}; exec(ch[a:b],h); C=h['C']; area=g['area']; native=g['native']
for n in ('J1','J2','J3','J4','J19'):
    (f,old,new,_),=C[n][0]
    if f=='zone_area':
        t=(native/'onset/rain/zone_area.ml').read_text(); assert t.count(old)==1; w=g['zone'](t.replace(old,new))
    else:
        t=(native/'overlaps/area_spec.ml').read_text(); assert t.count(old)==1; work=g['built']/n; work.mkdir(exist_ok=True); q=O/'tmp'/f'{n}.ml'; q.write_text(t.replace(old,new)); w=area.everything(work,spec=q)
    print(n,C[n][1],'| Lean:',(w or 'ALL PROVED')[:300].replace('\n',' '),flush=True)
