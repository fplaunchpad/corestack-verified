"""Whose works are in the published layer nrega_assets:chik_ballapur_chintamani? works.py BLOCKS, a CSV of its column Block: fetched on 29 December 2026
from geoserver.core-stack.org (WFS, propertyName=Block,District, 5,036,167 bytes)."""
import collections, csv, sys
print(collections.Counter(r['Block'] for r in csv.DictReader(open(sys.argv[1]))).most_common())
