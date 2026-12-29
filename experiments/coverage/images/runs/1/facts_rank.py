"""The exact percentile of the rule, from a list of numbers."""
from fractions import Fraction as F


def rank(v, p):
    """the rule: place n p / 100; a whole place gives the mean of this value and the next, another one the value at the next whole place"""
    v = sorted(v); q = F(p) * len(v) / 100; k = int(q)
    return v[0] if q == 0 else v[-1] if k == len(v) else (v[k - 1] + v[k]) / 2 if q == k else v[k]
