"""Lines of the library items that a pipeline uses by name, with all that these need. usage: used.py LIBRARY FOLDER BLOCK ..."""
import importlib.util, pathlib, re, sys
root=pathlib.Path(__file__).resolve().parents[2]; sp=importlib.util.spec_from_file_location('c',root/'experiments/reuse/count.py'); c=importlib.util.module_from_spec(sp); sp.loader.exec_module(c)
lib,folder,blocks=pathlib.Path(sys.argv[1]),pathlib.Path(sys.argv[2]),sys.argv[3:]
def items(f):
    out=[]
    for l in [l for l in c.code_of(f.read_text(),'.ml').splitlines() if l.strip()]:
        if re.match(r'(let|and|type|open|module|end)\b',l): out.append([])
        (out or out.append([]) or out)[-1].append(l)
    return ['\n'.join(i) for i in out]
def name(i):
    m=re.match(r'\s*(?:let|and|type)(?:\[@[^\]]*\])?\s+(?:rec\s+)?\(?(?:\'a\s+)?([a-z_][\w\']*)',i); return m and m[1]
L={}; opened={}
for b in blocks:
    t=items(lib/f'{b}.ml'); L[b]=t; opened[b]={o.lower() for o in re.findall(r'open ([A-Z]\w*)','\n'.join(t))}|{b}
def refs(text,scope):
    r=set()
    for b in blocks:
        for i in L[b]:
            n=name(i)
            if not n: 
                continue
            pat=rf"(?<![\w'.]){re.escape(n)}(?:_def)?(?![\w'])" if b in scope else None
            if re.search(rf"\b{b.capitalize()}\.(?:[A-Z]\w*\.)?{re.escape(n)}(?:_def)?(?![\w'])",text) or (pat and re.search(pat,text)): r.add((b,i))
    return r
todo=[]; seen=set()
for f in folder.glob('*.ml'):
    if f.stem in ('run','edges'): continue
    t=c.code_of(f.read_text(),'.ml'); todo+=refs(t,{o.lower() for o in re.findall(r'open ([A-Z]\w*)',t)})
while todo:
    x=todo.pop()
    if x in seen: continue
    seen.add(x); todo+=[y for y in refs(x[1],opened[x[0]]) if y not in seen]
n={b:sum(len(i.splitlines()) for a,i in seen if a==b) for b in blocks}
print(n, sum(n.values()))
