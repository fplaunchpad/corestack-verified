"""Writes the centres of one zone for the runner, from the table that reference/terrain/inputs.py makes.

usage: centres.py centres.json ZONE > centres.txt
The first line has the zone, the numbers of centres and the unit, for the runner to check. Plains get a label with the terrain labels 0, 1 and 3, and slopes with 0 and 3."""
import json, sys
table = json.load(open(sys.argv[1])); zone = table['zones'][sys.argv[2]]
print('table zone', sys.argv[2], *(x for n, t in (('terrain', table['terrain']), *zone.items()) for x in (n, len(t['whole']))), 'unit 10000')
for name, t in ('terrain', table['terrain']), ('plains', zone['plains']), ('slopes', zone['slopes']):
    for c in t['whole']: print(name, *c)
print('with_plains 0 1 3'); print('with_slopes 0 3')
