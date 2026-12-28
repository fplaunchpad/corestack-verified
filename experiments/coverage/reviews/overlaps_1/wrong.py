import subprocess,pathlib
O=pathlib.Path(__file__).parent
def box(x0,y0,x1,y1): return f'ring {x0} {y0} {x1} {y0} {x1} {y1} {x0} {y1}'
def pol(k,x0,x1,y1=100): return f'polygon {k} part {box(x0,0,x1,y1)}'
W='shape part '+box(0,0,100,100)     # u = 100: 1 cell of 0.01 x 0.01 degree
M='map 0 100 50 100 1 2 {} row {}'
IN={
'A1':None,
'A5':'shares degrees 100 '+f'polygon 1 part {box(0,199900,100,200000)} polygon 2 part {box(0,200000,100,200100)} shape part {box(0,199900,100,200100)}',
'A17':'shares steps 100 '+pol(1,0,100)+' '+W+' '+' '*66000+pol(2,0,50),
'A18':b'shares\xa0steps 100 '+W.encode(),
'A19':'shares steps 100 '+' '.join([W]*3000),
'A20':None,
'B1':'shares steps 10: '+W,
'B2':'shares steps 100 '+pol('1,5',0,50)+' '+W,
'B3':'shares steps 100 '+pol('1 2',0,50)+' '+W,
'B4':'shares steps 100 shape part '+box(0,0,100,100)+' 7',
'B5':'shares steps 100 shape part 7 '+box(0,0,100,100),
'B6':'rocks 14 steps 100 by-rock',
'B8':'mean 3 2 steps 100 '+W+' '+M.format(1,'1 2'),
'B9':'rocks 14 by-rock steps 100 '+pol(1000000001,0,50)+' '+W,
'B10':'intensity 1 2 gap-known steps 100 shape part '+box(0,0,200,100)+' '+M.format(1,'8 0'),
'B11':'mean 0 1 steps 100 '+W+' '+M.format(10,'25 25'),
'B12':'villages steps 1000000 '+f'polygon 7 part {box(0,0,900,900)} '+f'shape part {box(0,0,1000000,1000000)}',
'B13':'yield 1 2 steps 100 '+' '.join([pol(300,0,60)]*2)+' '+W,
'B15':'rocks 14 by-polygon steps 100 '+pol(101,0,80)+' '+pol(14,80,100)+' '+W,
'B16':None,
'B19':'shares steps 100 shape '+box(0,0,100,100),
'B20':'mean 1 2 steps 100 '+W+' '+M.format(1,'4 -1'),
}
IN['B6']='rocks 14 by-rock steps 100 '+pol(2,0,50)+' '+pol(14,50,100)+' '+W
IN['B7']='stage 0 1 steps 100 '+pol(2,0,50)+' '+pol(3,50,100)+' '+W
def go(exe,text):
    p=O/'in.txt'; p.write_bytes(text if isinstance(text,bytes) else text.encode())
    r=subprocess.run([str(exe),str(p)],capture_output=True,text=True); return r.stdout, r.returncode
if __name__=='__main__':
    base=O/'native/build/overlaps_proof/run'
    for n,t in IN.items():
        if t is None: continue
        g,b=go(base,t),go(O/f'work/{n}/native/build/overlaps_proof/run',t)
        print('==',n,(t if len(t)<260 else str(len(t))+' chars'),'\n right',(g[0][-260:].replace('\n',' / ')),len(g[0]),'\n wrong',b[0][-260:].replace('\n',' / '),len(b[0]),'' if g!=b else 'SAME')
