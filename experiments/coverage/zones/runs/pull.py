"""Take single functions of the project out of their files and run them without its imports."""
import ast, math, pathlib, sys
R=pathlib.Path(__file__).resolve().parents[4]/'.tools/core-stack-backend'
def pull(file,names,**env):
    t=ast.parse((R/file).read_text()); keep=[]
    for n in t.body:
        if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in names:
            n.decorator_list=[]; keep.append(n)
        if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in names: keep.append(n)
    env.setdefault('math',math)
    exec(compile(ast.Module(keep,[]),file,'exec'),env)
    return env
