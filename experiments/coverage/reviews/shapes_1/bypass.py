"""Changes 4, 7, 13 and 20 stop first in the code's own proofs. Here these are taken on trust, as if the code had the same mistake: does the second statement stop them?"""
import sys; sys.argv=['x','base/native','work','none.json']+['0']
sys.path.insert(0,'.'); src=open('run_changes.py').read(); src=src[:src.index("C=[c for c in changes.C")]; exec(src)
CODE=['quick_area','quick_meet','quick_near','quick_pixels','quick_groups','quick','program']
for n in (4,7,13,20):
    c=changes.C[n-1]; t={}
    for f,a,b in c[4]: t[f[:-3]]=TEXT[f[:-3]].replace(a,b)
    d=work/f'b{n}'
    for m in prepare(d,t):
        e=comp(d,m,m not in CODE)
        if e: print(n,m,e,flush=True); break
    else: print(n,'ALL HOLD')
    shutil.rmtree(d)
