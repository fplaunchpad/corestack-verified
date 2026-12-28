"""The real numbers of the rule with 60 digits, for compare.py and step_test.py. Written from the text of the rule."""
from decimal import Decimal as N, getcontext
from forms import DEGREE
getcontext().prec = 60
def arctan(x):  # of a small number
    s, t, k = N(0), x, 1
    while abs(t) > N(10)**-58: s += t/k; t = -t*x*x; k += 2
    return s
PI = 4*(4*arctan(N(1)/5) - arctan(N(1)/239))
def sine(x):
    s, t, k = N(0), x, 1
    while abs(t) > N(10)**-58: s += t; t = -t*x*x/((k+1)*(k+2)); k += 2
    return s
FLAT = 1/N('298.257223563'); E2 = FLAT*(2-FLAT); E = E2.sqrt(); A = N(6_378_137_000); K = (N(3)/4).sqrt()/(1 - E2/4).sqrt()
def north(units):
    s = sine(N(units)/DEGREE*PI/180); return A*(1-E2)/(2*K)*(s/(1-E2*s*s) + ((1+E*s)/(1-E*s)).ln()/2/E)
