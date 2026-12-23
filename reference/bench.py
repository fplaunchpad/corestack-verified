"""Process-level indicative timings including startup, read and text output, warm input."""
from pathlib import Path
import random, subprocess, time, statistics, tempfile
with tempfile.TemporaryDirectory() as d:
    data=Path(d)/'bytes'
    data.write_bytes(bytes(random.Random(27).choices(list(range(14))+[255],k=65536*9)))
    engines=['crop','fast','ocaml']
    timings={x:[] for x in engines}
    for rep in range(8):
        values=[]
        for engine in engines if rep%2==0 else reversed(engines):
            t=time.perf_counter()
            values.append(subprocess.check_output(['./'+engine,data,'9']))
            if rep: timings[engine].append(1000*(time.perf_counter()-t))
        assert len(set(values))==1
    for key,s in timings.items():print(key,'median ms',round(statistics.median(s),2),[round(v,2) for v in s])
