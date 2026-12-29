"""The helpers of runs/5/made.py, with the answers and the count of requests kept here. A second run asks again only with the word `again`."""
import importlib.util, pathlib, sys
sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('made5', HERE.parent / '5/made.py'); m5 = importlib.util.module_from_spec(spec); spec.loader.exec_module(m5)
sys.path.remove(str(HERE)) if str(HERE) in sys.path else None; sys.path.insert(0, str(HERE))      # rule.py of this folder comes first
import ee
m5.earth.FOUND = HERE / 'found.json'; m5.m4.COUNT = HERE / 'requests.txt'
ask, ask_row, row, points, look, one, code, Library, Has, total, begin, project = m5.ask, m5.ask_row, m5.row, m5.points, m5.look, m5.one, m5.code, m5.Library, m5.Has, m5.total, m5.begin, m5.project
DAY = 86400000
