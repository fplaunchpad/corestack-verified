import sys; O=sys.argv[1]; sys.argv=['x',O+'/copy']; sys.path[:0]=[O]; import shared as s
sys.path[:0]=[str(s.F),str(s.copy/'reference/image_chains')]
for k in (1,2,5,10,11,17):
    t=s.src
    for a,b in s.ALL[k][1]: t=t.replace(a,b)
    print(k,s.second(s.load(t),1,2000),flush=True)
