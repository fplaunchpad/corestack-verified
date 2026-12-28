"""Outlines along the sides of cells, for the tests. Positions are in 1/40 of a degree."""


def box(r0, c0, r1, c1):
    """A rectangle along the sides of cells, in rows and columns of the grid: from (r0, c0) up to and without (r1, c1)."""
    w, e, n, s = 2 * c0 - 7200, 2 * c1 - 7200, 2000 - 2 * r0, 2000 - 2 * r1
    return [[[(w, s), (e, s), (e, n), (w, n)]]]


ROW, COL = 740, 5140
def cell(r, c, h=1, w=1): return box(ROW + r, COL + c, ROW + r + h, COL + c + w)


# The square around the centre of the cell in the second row and the first column, and that of the third row.
half = [[[(2 * COL - 7200 + 1, 2000 - 2 * ROW - 5), (2 * COL - 7200 + 5, 2000 - 2 * ROW - 5), (2 * COL - 7200 + 5, 2000 - 2 * ROW - 1), (2 * COL - 7200 + 1, 2000 - 2 * ROW - 1)]]]
