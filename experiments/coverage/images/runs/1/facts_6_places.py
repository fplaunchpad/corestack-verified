"""The places, and a request that is made only when its answer is not there yet."""
from earth import ask, found
PLACES = {'dry west': (72.5, 27.0), 'Chintamani': (78.05, 13.4), 'Western Ghats': (75.7, 13.3), 'Bundelkhand': (79.6, 25.4), 'Bastar': (81.6, 19.2), 'Punjab': (75.8, 31.0)}


def once(name, thing): a = found().get(name, {}).get('answer'); return a if a is not None and not isinstance(a, str) else ask(name, thing)
