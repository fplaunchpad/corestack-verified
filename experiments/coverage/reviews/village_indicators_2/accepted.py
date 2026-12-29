"""The four accepted changes, each with an input that shows it, against the program as it is."""
import subprocess,os
os.makedirs('big',exist_ok=True)
def go(n,name,write,file='big/in'):
    with open(file,'wb') as f: write(f)
    for p in ('./prog',f'bin/p{n}'):
        r=subprocess.run([p,file,'big/out'],capture_output=True); s=os.path.getsize('big/out'); print(n,name,p,'code',r.returncode,'OUT',s,'bytes',open('big/out','rb').read(40)); os.remove('big/out')
    os.remove(file)
go(56,'270,000,000 blanks',lambda f:(f.write(b'6 0'),[f.write(b' '*10**6) for _ in range(270)],f.write(b'0')))
go(57,'140,000,000 empty lines',lambda f:[f.write(b'\n'*10**6) for _ in range(140)])
n=2_500_000
go(58,'2,500,000 villages without a panchayat',lambda f:f.write(f'6 {n} {" ".join(map(str,range(1,n+1)))} 0\n'.encode()))
go(60,'a.csv',lambda f:f.write(b'6 0 0\n6 1 0 0\n'),'big/a.csv')
