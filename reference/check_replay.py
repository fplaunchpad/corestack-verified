"""Compare all output rows of the two independent aggregate replays."""
import csv
import math
import sys
from pathlib import Path


def rows(folder, name, keys):
    with (folder / name).open(newline='') as f:
        result = {}
        for r in csv.DictReader(f):
            key = tuple(r[k] for k in keys)
            assert key not in result, key
            result[key] = r
        return result


def compare(left, right, name, keys, labels):
    a, b = [rows(base, name, keys) for base in (left, right)]
    assert a.keys() == b.keys()
    for key, row in a.items():
        other = b[key]
        assert row.keys() == other.keys()
        for col, x in row.items():
            y = other[col]
            if col in keys or col in labels or '' in (x, y):
                assert x == y, (key, col, x, y)
            else:
                assert math.isclose(float(x), float(y), rel_tol=0, abs_tol=1e-12), (key, col, x, y)
    print(name, len(a), 'rows agree. Labels exact, numeric tolerance 1e-12.')


if __name__ == '__main__':
    left, right = map(Path, sys.argv[1:])
    compare(left, right, 'replay.csv', ['uid', 'year'], [])
    compare(left, right, 'checked-trends.csv', ['uid'], ['MK_6', 'MK_9', 'opposite_sign'])
