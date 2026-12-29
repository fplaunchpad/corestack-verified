"""Entry 34 for all zones: which zones generate_et_aez asks for. A stand-in takes the place of the calculation.
usage: zones.py FILE, a copy of computing/et_downscale/et_downscale_AEZ.py at 800ff992."""
import ast, pathlib, sys
asked = []; w = {'initialize_gee_and_drive': lambda p: None, 'generate_et': lambda z, *a: asked.append(z)}
tree = ast.parse(pathlib.Path(sys.argv[1]).read_text()); exec(compile(ast.Module([n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'generate_et_aez'], []), 'aez', 'exec'), w)
w['generate_et_aez'](end_year=2024); print('zones:', asked)
