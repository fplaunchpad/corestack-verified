"""The table of each catalogue entry: which maps, which fill, and which figures. Nothing here is a rule."""
from rule import M
one = lambda *c: [(k, k) for k in c]
ALL = ('all', [])                                  # every pixel
PRESENT = [(-32768, 32767)]
CROP = one(8, 9, 10, 11)


def single(j, *c): return ('all', [(j, one(*c))])
def area(sel, below=None): return ([(1, sel)], below)


# 31: one map, the stream order. Missing is no stream.
STREAMS = ([0], [area(single(0, k), ALL) for k in range(1, 12)])


# 117 and 118: the maps of 2017 to the last year. First the area ever cropped, then for each year
# the four crop classes, single cropped, and the intensity.
def crops(years, first=0):
    ever = ('any', [(j, CROP) for j in range(years)])
    figs = [area(ever)]
    for j in range(first, years):
        figs += [area(single(j, k)) for k in (8, 9, 10, 11)] + [area(single(j, 8, 9))]
        figs.append(([(1, single(j, 8, 9)), (2, single(j, 10)), (3, single(j, 11))], ever))
    return ([M] * years, figs)


# 201: maps forest at the start (0, 1), jurisdiction (0 outside), gain (1).
ELIGIBLE = [(0, one(0)), (1, [(1, 32767)]), (2, PRESENT)]
GAIN = ([M, 0, M], [area(('all', ELIGIBLE)), area(('all', ELIGIBLE + [(2, one(1))]), ('all', ELIGIBLE))])

# 208: maps change of large tree patches, overall change, stable trees (1), fringe (1).
T, F = (2, one(1)), (3, one(1))
FRINGE = ([M, M, 0, 0], [area(('all', [F]), ALL)] + [area(('all', [t, T] + f), ('all', [F]) if f else None)
          for f in ([], [F]) for t in ((0, one(6, 7)), (1, one(-1)))])

# 211: maps context at the start, context at the end, land cover at the start, land cover at the end.
LOSS = [(0, one(1)), (1, one(0))]
TO = {'barren': (7,), 'built': (1,), 'kharif water': (2,), 'kharif rabi water': (3,), 'kharif rabi zaid water': (4,),
      'crops': (5, 8, 9, 10, 11), 'shrubs': (12,), 'trees': (6,), 'other': (0, 13)}
SHRUBS = ([0, 0, 0, 0], [area(('all', [(2, one(12))])), area(('all', [(2, one(12)), (0, one(0))])), area(('all', [(0, one(1, 2))])),
          area(('all', [(0, one(1))])), area(('all', LOSS), ('all', [(0, one(1))]))]
          + [area(('all', LOSS + [(3, one(*c))]), ('all', LOSS)) for c in TO.values()])

# 214: one map for each of the three layers. A pixel that is not forest is missing in the file: -9999.
DENSITY = ([-9999], [area(single(0, k)) for k in (0, 1, 2)])
HEIGHT = ([-9999], [area(single(0, k)) for k in (0, 1, 2, 3)])
CHANGE = ([-9999], [area(single(0, *c)) for c in ((-2,), (-1,), (0,), (1,), (2,), (3, 4), (5,))])

# 241: the most frequent class of three years.
SOIL = ([M], [area(single(0, *c)) for c in ((8, 9, 10, 11), (6, 12, 13))])


# 337: any classes of one map, with the share of the whole watershed. 338: any classes of any years.
def classes(sets): return ([M], [area(single(0, *c), ALL) for c in sets])
def union(maps, *c): return ([M] * maps, [area(('any', [(j, one(*c)) for j in range(maps)]))])
