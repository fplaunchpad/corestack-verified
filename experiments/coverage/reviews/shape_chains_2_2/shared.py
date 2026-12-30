"""shared.py COPY [NAME]: changes in what both statements of section 5 share, in files of native/shapes. Which law of the files that this build compiles refuses each? Then the program is linked and the answers by hand are asked."""
import sys,pathlib,shutil
C=pathlib.Path(sys.argv[1]); sys.path.insert(0,str(C/'native/shape_chains_2')); sel=sys.argv[2:]; sys.argv=sys.argv[:1]
import breaks as b
from concurrent.futures import ThreadPoolExecutor
ce=b.of('in_shapes__Cell_spec'); sh=b.of('in_shapes__Shape_spec')
S={
 'c1 a cell with four or more parts at one place has no area':ce('if chosen fill but c then plus','if chosen fill but c && (match c.held.odd with _ :: _ :: _ :: _ :: _ -> false | _ -> true) then plus'),
 'c2 with more than nine sides in a strip only the crossings of the first are looked for':ce('(crossings bottom top later rest)','(match later with _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ -> rest | _ -> crossings bottom top later rest)'),
 'c3 the width of a cell is that at its foot':ce('sorted (at_height (mid_above a b) (mid_below a b) l)','sorted (at_height a.above a.below l)'),
 'c4 a cell has half its area':ce('mid_below c.bottom c.top * (c.top.below * c.bottom.below)','(2Z * mid_below c.bottom c.top) * (c.top.below * c.bottom.below)'),
 'c5 a side along a latitude has no margin':sh('let[@def] is_near (kx : t) (ky : t) (reach : t) (n : t) (e : edge) (x : t) (y : t) : bool =','let[@def] is_near (kx : t) (ky : t) (reach : t) (n : t) (e : edge) (x : t) (y : t) : bool = not (e.a.y = e.b.y) &&'),
}
def go(n):
    x=S[n]; dir=b.folder('SHARED',n); again=b.copied(dir,b.altered(n,x)); r=b.compiled(dir,again); left=list(again); ref=[]
    while r: ref.append(r); left=left[left.index(r[0])+1:]; r=b.compiled(dir,left) if len(ref)<4 and b.PROOF[0] in r[2] else None
    said='refused by '+str(ref) if ref else 'NO LAW REFUSES IT'
    if not ref or True:
        shutil.copy2(b.built/'run.ml',dir); l=b.link(dir)
        said+='; examples: '+(b.test(dir,'examples','0').stdout.strip().split('\n')[-1] if not l.returncode else 'not linked')
    shutil.rmtree(dir); return n,said
w=[n for n in S if not sel or sel[0] in n]
for n in w: b.altered(n,S[n])
with ThreadPoolExecutor(2) as p:
    for r in p.map(go,w): print(*r,sep=': ',flush=True)
