"""[month] is native/image_chains_2/model.py, which reads the windows of a question, the text of a tree and its features with the models of native/image_chains and
native/stored_forest."""
import importlib.util, pathlib
there = importlib.util.spec_from_file_location('chains_2_model', pathlib.Path(__file__).resolve().parents[2] / 'image_chains_2/model.py'); month = importlib.util.module_from_spec(there); there.loader.exec_module(month)
