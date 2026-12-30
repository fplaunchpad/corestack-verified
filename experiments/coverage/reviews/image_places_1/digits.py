"""digits.py: a latitude cut to 12 digits, beside a gap; and a number out of range in a cell that does not count."""
import sys; sys.path[:0]=['.','tree/native/image_places']
from examples import *; import own
B=(43_199,21_599,2,2); T=10**12
P=[('latitude 1/480, the upper cells missing',ask(point(0,1,480),B,(0,8,[M,M,32_000,32_000]))),
('the same latitude nearest with 12 digits',ask(point(0,round(T/480),T),B,(0,8,[M,M,32_000,32_000]))),
('longitude 1/480, latitude 0, the left cells missing',ask(point(1,0,480),(43_199,21_599,3,2),(0,8,[80,M,32_000]*2))),
('the same with 12 digits',ask(point(round(T/480)+0,0,T),(43_199,21_599,3,2),(0,8,[80,M,32_000]*2))),
('a cell that does not count is M',ask(O,(43_199,21_599,3,2),(0,8,[80,80,M]+[80]*3))),
('it is 1,000,001',ask(O,(43_199,21_599,3,2),(0,8,[80,80,MOST+1]+[80]*3)))]
for n,q in P: print(n,own.ask(q),model.pet(q),text(q))
