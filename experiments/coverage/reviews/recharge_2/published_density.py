"""How much the drainage scores of Chintamani depend on one watershed. all.csv is the published layer drainage_density:chik_ballapur_chintamani_drainage_density
of geoserver.core-stack.org as CSV, without outlines, fetched on 29 December 2026 (36,918 bytes, SHA-256 409e12269853efe0704512ee84c722214b62482cc310ab1fb717cc01be0ddd58)."""
import csv
R = [(float(r['drainage_density_weighted']), float(r['area_in_ha']), r['uid']) for r in csv.DictReader(open('all.csv'))]

def scores(rows):
    d = [w for w, _, _ in rows]
    n = [(w - min(d)) / (max(d) - min(d)) for w in d]
    return {u: 1 if x <= 0.334 else 2 if x <= 0.667 else 3 for x, (_, _, u) in zip(n, rows)}

top = max(R)
rest = [r for r in R if r != top]
a, b = scores(R), scores(rest)
moved = [r for r in rest if a[r[2]] != b[r[2]]]
print('densest', top)
print('score changes:', len(moved), 'watersheds,', round(sum(r[1] for r in moved)), 'of', round(sum(r[1] for r in R)), 'ha')
print({(a[r[2]], b[r[2]]): sum(1 for q in moved if (a[q[2]], b[q[2]]) == (a[r[2]], b[r[2]])) for r in moved})
