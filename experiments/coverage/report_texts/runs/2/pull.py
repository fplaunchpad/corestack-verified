"""Takes functions and tables by name out of a file of CoRE Stack's checkout and runs them with the names that the caller gives.
The checkout is only read, and nothing of its code is stored here."""
import ast, logging, sys
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[5]
CODE = ROOT / '.tools/core-stack-backend'

def pull(path, names, **given):
    file = CODE / path
    def name(n):
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)): return n.name
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name): return n.targets[0].id
    nodes = [n for n in ast.parse(file.read_text()).body if name(n) in names]
    assert {name(n) for n in nodes} == set(names), set(names) - {name(n) for n in nodes}
    for n in nodes:
        if isinstance(n, ast.FunctionDef): n.decorator_list = []
    space = {'logger': logging.getLogger('quiet'), **given}
    exec(compile(ast.Module(nodes, []), str(file), 'exec'), space)
    return space
