"""witness.py BASE OUT: the same input to the right program and to each accepted change."""
import pathlib,struct,subprocess,sys,tempfile
base,out=map(pathlib.Path,sys.argv[1:3]); M=-1000000
T='0 1 -1000000 1 1 1 1 1 0 1 8 8 1 1 0 '
def go(d,h,p):
    with tempfile.TemporaryDirectory() as t:
        t=pathlib.Path(t); (t/'h').write_text(h); b=callable(p) or isinstance(p,bytes)
        if callable(p): p(t/'p')
        elif b: (t/'p').write_bytes(p)
        else: (t/'p').write_text(p)
        try: r=subprocess.run([d/'native/build/class_areas_proof/run']+['-b']*b+[t/'h',t/'p'],capture_output=True,text=True,timeout=20)
        except subprocess.TimeoutExpired as e: return f'no end after 20 s, output so far {(e.stdout or b"")[-80:]!r}'
        o=r.stdout; return f'exit {r.returncode}, {len(o)} chars {o[:70]!r}...{o[-60:]!r} {r.stderr[:70]}'
def zeros(p):
    with open(p,'wb') as f: f.truncate(104_000_000)
N=10**6
W={'C8':('\n'+T+'1 1 1 1 1000000','1 8'),'C9':(T+f'1 13 {N} 1 '+'1 '*13,zeros),'C10':(T+'5 1 1 1 1','5 8'),
'C11':(f'338 3 1 8 8 1 1 {N} 3 1','1 '*N+'8 '*3*N),'C12':('338 4 1 8 8 '+f'1 1 {N} 4 1','1 '*N+'8 '*4*N),'C13':(T+'1 1 1 1 1000000',struct.pack('<2i',1,65544)),
'C14':('0 1 -1000000 200 '+'1 1 1 0 0 '*200+'1 1 1 1 1000000','1 8'),'C15':(T+'1 1 1 1 1000000','1     8\n'),'C16':(T+'1 1 2 1 1000000','1 1 8 -1000000'),
'B1':('0 1 -1000000 101 '+'1 1 1 0 0 '*101+'1 1 1 1 1000000','1 8'),'B2':(T+'1 1 2 1 1000000','1 1 8 -1000000'),'B3':(T+'1 2 1 1 1000000 3000000','1 1 8 6'),
'B4':(T+'1 1 1 1 1000000','4700000000000000000 8'),'B10':(T+'1 1 1 1 0','1 8'),'B12':('0 1 -1000000 1 1 1 1 1 0 1 9 8 0 1 1 1 1 1000000','1 8')}
for i in sys.argv[3:] or W:
    print(i,'\n  right',go(base,*W[i]),'\n  wrong',go(out/i,*W[i]),flush=True)
