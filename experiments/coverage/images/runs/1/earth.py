"""Asks Earth Engine for a few numbers, on constant images and lists that are made up here. Read only.

CORESTACK_KEY is the path of the key; without it ~/.config/corestack/core-stack-key.json. Only the path is given to the library.
Each answer is kept in found.json beside this file with the number of requests that it took, so that the facts can be read without asking again."""
import json, os, pathlib, ee
HERE = pathlib.Path(__file__).resolve().parent; FOUND = HERE / 'found.json'
DAY = 86400000
begun = False


def begin():
    global begun
    if not begun: ee.Initialize(ee.ServiceAccountCredentials(None, os.path.expanduser(os.environ.get('CORESTACK_KEY', '~/.config/corestack/core-stack-key.json')))); begun = True


def found(): return json.loads(FOUND.read_text()) if FOUND.exists() else {}


def ask(name, thing):
    """one request; the answer or the text of the error"""
    begin()
    try: answer = thing().getInfo()
    except ee.EEException as e: answer = 'ERROR ' + str(e)[:300]
    all_ = found(); all_[name] = {'requests': all_.get(name, {}).get('requests', 0) + 1, 'answer': answer}
    FOUND.write_text('{\n' + ',\n'.join(json.dumps(k) + ': ' + json.dumps(v) for k, v in all_.items()) + '\n}\n'); print(name, json.dumps(answer)[:3000]); return answer


def image(v, t=None, kind='double', band='x'):
    i = ee.Image.constant(0 if v is None else v).rename(band); i = getattr(i, 'to' + kind.capitalize())()
    if v is None: i = i.updateMask(0)
    return i if t is None else i.set('system:time_start', t)


def images(values, times=None, kind='double'): return ee.ImageCollection.fromImages([image(v, None if times is None else times[k], kind) for k, v in enumerate(values)])


def look(named, where=(77.5, 13.5)):
    """the values of several one-band images at one point, in one request; a masked one is null"""
    return ee.Image.cat([i.rename(k) for k, i in named.items()]).reduceRegion(ee.Reducer.first(), ee.Geometry.Point(where), 1000)


def total(): return sum(v['requests'] for v in found().values())
