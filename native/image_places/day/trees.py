"""[forest] is native/stored_forest/model.py, which reads the text of a tree, says whether a table is one, and compares a feature with a limit."""
import importlib.util, pathlib
there = importlib.util.spec_from_file_location('forest_model', pathlib.Path(__file__).resolve().parents[2] / 'stored_forest/model.py'); forest = importlib.util.module_from_spec(there); there.loader.exec_module(forest)
