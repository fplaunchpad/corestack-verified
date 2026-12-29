"""The made-up images of runs/4/made.py, with the answers and the count of requests kept here. A second run asks again only with the word `again`."""
import contextlib, io, pathlib, sys
HERE = pathlib.Path(__file__).resolve().parent; sys.path.append(str(HERE.parent / '4')); sys.path.append(str(HERE.parent / '1'))
import importlib.util
spec = importlib.util.spec_from_file_location('made4', HERE.parent / '4/made.py'); m4 = importlib.util.module_from_spec(spec); spec.loader.exec_module(m4)
import ee, earth, project
earth.FOUND = HERE / 'found.json'; m4.COUNT = COUNT = HERE / 'requests.txt'
from earth import begin
row, points, region, Has, Library, code, total = m4.row, m4.points, m4.region, m4.Has, m4.Library, m4.code, m4.total


def quiet(name, thing):
    """earth.ask without its long print"""
    with contextlib.redirect_stdout(io.StringIO()): a = earth.ask(name, thing)
    if isinstance(a, str): print(name, a)
    return a


def ask(name, thing):
    """one request, unless its answer is there"""
    a = earth.found().get(name, {}).get('answer')
    return a if a is not None and not isinstance(a, str) and 'again' not in sys.argv else quiet(name, thing)
m4.ask = ask; ask_row = m4.ask_row
P = (77.5, 13.5)
def look(name, named): return ask(name, lambda: ee.Image.cat([i.rename(k) for k, i in named.items()]).reduceRegion(ee.Reducer.first(), ee.Geometry.Point(P), 1000))
def one(v, name='x', kind='Double'):
    i = getattr(ee.Image.constant(0 if v is None else v), 'to' + kind)().rename(name); return i if v is not None else i.updateMask(0)
