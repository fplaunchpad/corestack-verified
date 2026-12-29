"""Empties one law at a time (its result becomes true) and builds again: nothing should be able to notice only when a law has no user."""
import re,sys,plant,changes as c
L=[('PL','without_gap'),('PL','as_in_join'),('PL','kharif_agrees'),('SM','missing_together'),('SM','only_common'),('SM','other_season'),('SM','without_gap'),('SM','common_area'),('SF','compared_figure'),('SE','sown_and_compared'),('SE','compared_listed')]
for i,(f,name) in enumerate(L):
    p=getattr(c,f); t=open(f'{plant.N}/{p}').read(); s=re.search(r'let (?:rec )?\('+name+r' @ total\)',t).start(); a=t.index('{u : unit | ',s+0)
    # the result is the last {u : unit | ...} at depth 0 before the ' =' that ends the head
    k=s; depth=0; last=None
    while True:
        ch=t[k]
        if ch in '({[':
            if depth==0 and t.startswith('{u : unit |',k): last=k
            depth+=1
        elif ch in ')}]': depth-=1
        elif ch=='=' and depth==0: break
        k+=1
    e=t.rindex('}',s,k)+1; old=t[s:k]; new=t[s:last]+'{u : unit | true} '
    plant.one(dict(n=900+i,group='law',what=f'{p}: {name} says nothing',edits=[(p,old,new)]))
