"""Is there a list of at most 100 values whose trend is another one for crit 10^9 than for 10^9 - 1? 18 (|S|-1)^2 10^8 = 10^9 V, so V = 45 j^2 and |S| = 5 j + 1."""
import sys
# partitions of n into tie groups: reachable (sum of tie terms, tied pairs)
N=int(sys.argv[1]); reach=[{} for _ in range(N+1)]; reach[0]={(0,0):()}
for t in range(1,N+1):
    for n in range(t,N+1):
        for (v,p),g in list(reach[n-t].items()):
            k=(v+t*(t-1)*(2*t+5),p+t*(t-1)//2)
            if k not in reach[n]: reach[n][k]=g+(t,)
found=0
for n in range(5,N+1):
    for (v,p),g in reach[n].items():
        V=n*(n-1)*(2*n+5)-v
        if V%45: continue
        j=round((V//45)**.5)
        if j<1 or 45*j*j!=V: continue
        S=5*j+1; top=n*(n-1)//2-p
        if S<=top and (top-S)%2==0: found+=1; found<=6 and print(n,'years, groups',g,'V',V,'S',S,'largest S',top)
print('found',found)
