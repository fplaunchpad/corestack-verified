import subprocess,signal,time,sys,collections
RUN=sys.argv[1]; c=collections.Counter()
for i in range(60):
  for s in (signal.SIGINT,signal.SIGTERM):
    p=subprocess.Popen([RUN,'/dev/stdin','tmp/so'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,preexec_fn=lambda:signal.signal(s,signal.SIG_DFL))
    p.stdin.write(b'4 '); p.stdin.flush(); time.sleep(.2); p.send_signal(s)
    try: p.wait(5); c[s.name,p.returncode]+=1
    except subprocess.TimeoutExpired: c[s.name,'not stopped']+=1; p.kill(); p.wait()
print(c)
