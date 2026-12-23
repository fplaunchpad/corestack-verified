from hypothesis import given, settings, strategies as st
import numpy as np
from pipeline import run_kernel
import subprocess,tempfile
from pathlib import Path

@settings(max_examples=100,derandomize=True,deadline=None,database=None)
@given(st.integers(2,120),st.integers(1,10),st.integers(0,2**32-1))
def compare(n,k,seed):
    rng=np.random.default_rng(seed)
    x=rng.choice(np.array([*range(14),255],dtype=np.uint8),(n,k))
    r=run_kernel(x)
    ref=np.column_stack([(x==c).sum(axis=0) for c in (8,9,10,11)])
    ever=np.any((x>=8)&(x<=11),axis=1).sum()
    np.testing.assert_array_equal(r,np.column_stack([ref,np.full(k,ever),(x==255).sum(axis=0),ref@[1,1,2,3]]))
    split=int(rng.integers(1,n))
    np.testing.assert_array_equal(r,run_kernel(x,'fast'))
    np.testing.assert_array_equal(r,run_kernel(x[:split])+run_kernel(x[split:]))
    assert (r[:,6]<=3*r[:,4]).all()
if __name__=='__main__':
    compare()
    with tempfile.TemporaryDirectory() as d:
        f=Path(d)/'bad'
        for buf in (bytes([8,10,7]),bytes([14,8])):
            f.write_bytes(buf)
            for exe in ('crop','fast'):
                assert subprocess.run(['./'+exe,f,'2'],stderr=subprocess.DEVNULL).returncode!=0
    print('100 Hypothesis cases passed and both engines rejected partial histories and unknown codes')
