"""Makes a mistake everywhere alike in a copy (definition, what both statements share, the equations and sums of build.sh, model.py), so that build.sh itself can be run on it.
full.py COPY 10|13"""
import sys,re,hashlib,os
c,n=sys.argv[1:3];d=c+'/native/shape_chains/'
def put(f,*ch):
    t=open(d+f).read()
    for a,b in ch:
        assert t.count(a)==1,(f,t.count(a),a);t=t.replace(a,b)
    open(d+f,'w').write(t)
import twenty
if n=='10':
    T='180_000_000_000_000_000'
    put('handed.ml',('Some c -> Form_spec.At (corner_of c)',f'Some c -> Form_spec.At (corner_of (if c.Area_spec.x = {T}Z then {{ Area_spec.x = -{T}Z; y = c.Area_spec.y }} else c))'))
    put('build.sh',('Some c -> In_places__Form_spec.At (Handed.corner_of c))} = Handed.place_of_def p',f'Some c -> In_places__Form_spec.At (Handed.corner_of (if c.Area_spec.x = {T}Z then {{ Area_spec.x = -{T}Z; y = c.Area_spec.y }} else c)))}} = Handed.place_of_def p'))
    put('model.py',('        if p is None: return [3, 0]\n','        if p is None: return [3, 0]\n        if p[0] == 180 * DEGREE: p = (-p[0], p[1])\n'))
if n=='13':
    put('handed.ml',("let[@def] rec ring_of (r : ring) : Form_spec.corner list = match r with [] -> [] | c :: s -> corner_of c :: ring_of s","let[@def] rec ring_up (k : t) (r : ring) : Form_spec.corner list = match r with [] -> [] | c :: s -> if k <= 0Z then [] else corner_of c :: ring_up (k - 1Z) s\nlet[@def] ring_of (r : ring) : Form_spec.corner list = ring_up 64Z r"))
    a="let (handed_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Handed.ring_of r === (match r with [] -> [] | c :: s -> Handed.corner_of c :: Handed.ring_of s)} = Handed.ring_of_def r"
    put('build.sh',(a,"let (handed_ring_up @ total) (k : t) (r : Land_spec.ring) : {ok : unit | Handed.ring_up k r === (match r with [] -> [] | c :: s -> if k <= 0Z then [] else Handed.corner_of c :: Handed.ring_up (k - 1Z) s)} = Handed.ring_up_def k r\nlet (handed_ring_of @ total) (r : Land_spec.ring) : {ok : unit | Handed.ring_of r === (Handed.ring_up 64Z r)} = Handed.ring_of_def r"))
    # section 3 alone: section 2 does not go through handed.ml
    put('model.py',('def regions(lines):\n    out = {}\n','def regions(lines):\n    out = {}; lines = [(n, [[r[:64] for r in p] for p in o]) for n, o in lines]\n'),('*centre([p for n, o in lines if n in chosen for p in o])','*centre([[r[:64] for r in p] for n, o in lines if n in chosen for p in o])'))
t=open(d+'build.sh').read()
for f in sys.argv[3:] or ['model.py','examples.py']:
    s=hashlib.sha256(open(d+f,'rb').read()).hexdigest();t,k=re.subn(r'(?m)^[0-9a-f]{64} (shape_chains/'+re.escape(f)+')$',s+r' \1',t);assert k==1,(f,k)
open(d+'build.sh','w').write(t)
