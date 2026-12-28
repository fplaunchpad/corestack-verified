"""python3 -I probe.py BINARY: the undecided inputs of near.json, and lines beside far rows, with the numbers that the rule asks for."""
import pathlib, sys, json, tempfile
h=pathlib.Path(__file__).resolve().parent; sys.path.insert(0,str(h/'work/native/forest_maps')); sys.path.insert(0,str(h)); from forms import *; from near import low, DP, DEG
r=json.loads((h/'near.json').read_text()); b=sys.argv[1]; t=pathlib.Path(tempfile.mkdtemp(dir=h))
def go(H,W,**k):
    c,p,o=run(b,'maps',maps_file('degrees',H,W,[[1]*(H*W)]*5,**k),t); assert c==0,p; return read_maps(p,o)
def say(n,got,want): print('ok   ' if got==want else 'WRONG',n,got,'wanted',want)
c=r['column_end']; q=go(1,1,dx=c['dx'],dy=10**11); say('column end undecided: none', (q['sure'],q['cols'][c['k']-1],q['cols'][c['k']]),(False,0,-1))
Y=30*DEG
k,d=r['row_end']; q=go(1,1,y0=Y,dy=d,dx=10**11); say('row end undecided: none',(q['sure'],q['rows'][k-1],q['rows'][k]),(False,0,-1))
k,d=r['row_centre']; q=go(2,1,y0=Y,dy=d,dx=10**11); say('row centre undecided: smaller',(q['sure'],q['rows'][k],q['rows'][k+1]),(False,0,1))
k,d=r['row_side']; q=go(1,1,y0=Y,dy=d,dx=10**11); say('rows undecided: smaller',(q['sure'],len(q['rows'])),(False,k+1))
# two source rows, whose line is 50 mm on either side of the middle of row 4000; and an end 50 mm beside that of 4000 rows
def near(H,mm):
    a,e=1,(Y+60*DEG)//H
    while e-a>1:
        m=(a+e)//2
        if low(Y,m,1)<=mm*DP: a=m
        else: e=m
    return a
for off in (-50,50):
    q=go(2,1,y0=Y,dy=near(2,25000*4000+12500+off),dx=10**11); say(f'row 4000, line {off} mm',(q['sure'],q['rows'][4000]),(True,1 if off<0 else 0))
    q=go(1,1,y0=Y,dy=near(1,25000*4000+off),dx=10**11); say(f'4000 rows, end {off} mm',(q['sure'],len(q['rows'])),(True,4000 if off<0 else 4001))
