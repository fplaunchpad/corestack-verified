"""The two examples that close the holes, run on the right program and on the two changed ones."""
import struct,subprocess,os,sys
O=os.environ['O']; sys.path.insert(0,O+'/base/native/image_areas'); from examples import rings
H=lambda n,g,t:[1,n,g,t,0,0,0,1,1]
F=[('n T = 10^9 + 1',H(7_518_797,1,133)+[-1],'11'),('no pixel and the height of the point too small',rings([],h=-100_001),'27')]
for w in ('base','full/alike_nT','full/alike_h'):
    for n,l,want in F:
        open(O+'/tmp/a','wb').write(struct.pack('<%dq'%len(l),*l)); subprocess.run([f'{O}/{w}/native/build/image_areas/image_areas',O+'/tmp/a',O+'/tmp/b'],capture_output=True); got=' '.join(open(O+'/tmp/b').read().split()); print(w,'|',n,'|',got,'ok' if got==want else 'WRONG, right is '+want)
