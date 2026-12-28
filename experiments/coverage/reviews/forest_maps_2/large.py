"""python3 -I large.py BINARY: every distance of a map of 1000 by 1000, whose one edge pixel is the first. A fix for runner_test.py."""
import sys, pathlib, struct, math, tempfile
h=pathlib.Path(__file__).resolve().parent; sys.path.insert(0,str(h/'work/native/forest_maps')); from forms import *
n=1000; one=b'\1\0\0\0'*n*n; t=pathlib.Path(tempfile.mkdtemp(dir=h))
c,p,o=run(sys.argv[1],'maps',maps_file('metres',n,n,[],dx=25_000,dy=25_000)+one*4+b'\0\0\0\0'+one[4:],t)
want=[math.isqrt(625*(r*r+k*k)) for r in range(n) for k in range(n)]; got=[v for v, in struct.iter_unpack('<37xi',o[8*n:])]
bad=[(i,a,b) for i,(a,b) in enumerate(zip(got,want)) if a!=b]; print(c,p,len(got),'wrong:',len(bad),bad[:1])
