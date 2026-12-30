"""compare.py PROGRAM SEED N: my program against the built one on questions of my own kinds."""
import random, subprocess, sys, collections, math, signal, datetime
from fractions import Fraction as F
import mine
signal.alarm(550)
prog, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); R = random.Random(seed); G = 10**9
ex = [0, 30*G, -30*G, 45*G, -45*G, 60*G, -60*G]
def lat():
    k = R.random()
    if k < .3: return R.choice(ex)
    if k < .5: return max(-60*G, min(60*G, R.choice(ex)+R.choice([1,-1,2,-2,1000,-1000])))
    return R.randint(-60*G, 60*G)
def cell(kind=None):
    la = lat(); per, deg, top, under = (1200, 111195052, 1, 3) if R.random() < .5 else R.choice([(R.choice([1,2,60,1200,3600,10**6]), R.choice([1,2500,111319491,111195052,112000000,R.randint(1,112*10**6)]), *R.choice([(1,1),(132474,10**6),(1,3),(3,1),(R.randint(1,G),R.randint(1,G))]))])
    s = F(2*deg, 1000*per); c = F(mine.cos2(abs(la))) if abs(la) not in mine.EXACT else mine.EXACT[abs(la)]
    base = R.randint(-1000, 10000); m = R.random()
    if m < .55:    # x next to the limit for a y
        lim = float(s)*math.sqrt(top/under); y = R.randint(-int(min(lim, 11000)), int(min(lim, 11000))); K = F(top,under)*s*s-y*y
        x = math.isqrt(max(0, int(K*c)))+R.choice([-1,0,0,1,1,2]); x = R.choice([-1,1])*x
    elif m < .75:  # limit set to the slope itself, or one step beside it, as near as nine digits allow
        x, y = (R.randint(-120,120) for _ in '12'); s2c = s*s*c; t = (x*x+y*y*c)/s2c
        if t > 0:
            f = F(t).limit_denominator(G)
            for _ in range(3):
                if f.numerator > G: f = F(G)
            top, under = f.numerator, f.denominator
            top += R.choice([0,0,1,-1])
    elif m < .85: x, y = 0, R.choice([-1,1])*(math.isqrt(int(F(top,under)*s*s))+R.choice([0,1]))
    else: x, y = R.randint(-500,500), R.randint(-500,500)
    def two(d):
        a = R.randint(-1000, 10000); return a, a+d
    w, e = two(x); so, no = two(y); q = [base, w, e, so, no, la, per, deg, top, under]
    if R.random() < .08: q[R.randrange(5)] = None
    if R.random() < .06: q[R.randrange(5)] = R.choice([-1001,-1000,10000,10001])
    if R.random() < .03: i = R.randrange(5,10); q[i] = R.choice([0,-1,1,60*G+1,-60*G-1,10**6+1,112*10**6+1,G+1])
    for i in range(5):
        if q[i] is not None and not -1000 <= q[i] <= 10000 and R.random() < .9: # shift the pair back
            j = {1:2,2:1,3:4,4:3}.get(i)
            if j and q[j] is not None: d = q[i]+1000 if q[i] < -1000 else q[i]-10000; q[i] -= d; q[j] -= d
    return q
def scenes(year, zone, cloud):
    ep = datetime.date(1970,1,1); a = (datetime.date(year,7,1)-ep).days*86400000-zone*60000; b = (datetime.date(year+1,6,30)-ep).days*86400000-zone*60000; out = []
    for _ in range(R.choice([0,0,1,1,2,3,5])):
        t = R.choice([a,a-1,b,b-1,b+86400000-1,R.randint(a,b),R.randint(a,b),R.randint(a,b)]); sh = R.choice([0,cloud,cloud-1,None,R.randint(0,10**8),0,0]); qa = R.choice([0,0,0,0,None,1023,1024,2048,3072,4096,65535])
        g = R.choice([150000,300000,149999,299999,R.randint(-10**6,10**6),R.randint(100000,350000)]); p = R.choice([10**6,2000,R.randint(1,20000)])
        b4 = (10**6-g)*p//10**6; b8 = (10**6+g)*p//10**6; b3 = R.choice([None,-1,0,R.randint(0,9000)])
        if R.random() < .1: b4 = R.choice([None,-1,0,G,-G])
        if R.random() < .1: b8 = R.choice([None,-1,0,G,-G])
        if R.random() < .01: b8 = R.choice([G+1,-G-1])
        out += [max(0,t) if R.random() < .99 else -1, sh if sh is None or sh >= 0 else 0, qa, b3, b4, b8]
    return out
qs = []
for i in range(N):
    q = cell()
    if i % 2: qs.append([1]+q)
    else:
        y = R.choice([2022,2022,2017,1970,2199,R.randint(1970,2199),1969,2200] if R.random() < .3 else [2022]); z = R.choice([0,330,-720,840]) if R.random() < .98 else R.choice([-721,841]); cl = R.choice([10**7,0,10**8,10**7]) if R.random() < .98 else R.choice([-1,10**8+1])
        s = scenes(min(max(y,1970),2199), max(-720,min(840,z)), max(1,cl)); st = R.choice([5,5,5,5,6,6,7,None,0,255]) if R.random() < .98 else R.choice([-1,256])
        qs.append([2]+q+[st,y,z,cl,len(s)//6]+s)
lines = [mine.text(q) for q in qs]; import os
p = f'{os.environ.get("TMPDIR","/tmp")}/cmp{seed}'; open(p,'w').write('\n'.join(lines)+'\n')
subprocess.run([prog, p, p+'.out'], check=True, stdout=subprocess.DEVNULL, timeout=300)
got = open(p+'.out').read().split('\n')[:-1]; assert len(got) == N, len(got)
n = 0; kinds = collections.Counter()
for l, g in zip(lines, got):
    w = mine.text(mine.answer(l)); kinds[' '.join(w.split()[:2]) if w[0:2] == '0 ' else w] += 1
    if w != g:
        n += 1
        if n < 6: print('DIFF', l, '| mine', w, '| program', g)
print(prog.split('/')[-1], 'seed', seed, N, 'questions,', n, 'differ;', dict(kinds)); os.remove(p); os.remove(p+'.out')
