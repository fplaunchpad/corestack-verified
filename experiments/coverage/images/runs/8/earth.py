"""The connection and the kept answers of the requests of rule 8. CORESTACK_KEY is the path of a key for a service account; it is only handed to the library. Each answer is kept in found.json, and a second run asks nothing again."""
import json, os, pathlib, re
import ee
KEPT = pathlib.Path(__file__).with_name('found.json'); found = json.loads(KEPT.read_text()) if KEPT.exists() else {}
def begin(): ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
def once(name, make):
    if name not in found:
        if not ee.data.is_initialized(): begin()
        try: answer = make().getInfo()
        except ee.EEException as x: answer = {'error': re.sub(r'\S+@\S+', '<account>', str(x))[:400]}
        found[name] = answer; KEPT.write_text(json.dumps(found, indent=1, sort_keys=True) + '\n')
    return found[name]
