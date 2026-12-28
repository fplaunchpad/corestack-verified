"""Loads the project's tree code from the checkout, with stand-ins for Django, the queue and the settings."""
import pathlib, sys
sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / 'experiments/coverage/class_areas/runs'))
import load                                      # noqa: E402
sys.path.pop(0); sys.path.insert(0, str(ROOT / 'experiments/coverage/trees/runs'))
sys.modules.pop('rule', None)


def ready(ee=None):
    load.ready(ee)
    for n in ('computing.tree_health.local', 'computing.tree_health.ltp_stp', 'computing.lulc', 'computing.change_detection'): load.package(n)
    for n in ('computing.STAC_specs', 'computing.STAC_specs.generate_STAC_layerwise'): load.stub(n)
    return load.module
