"""The figures of the rule about hectares, map projections and dry soil, worked out again. No input."""
import math
a, f = 6378137.0, 1/298.257223563; e2 = f*(2-f); e = math.sqrt(e2); r = math.radians
def ha(lat, s=.004):
    q = 1-e2*math.sin(r(lat))**2; return a*(1-e2)/q**1.5*r(s) * a*math.cos(r(lat))/math.sqrt(q)*r(s)/1e4
for l in (8, 13.5, 28.6, 37): print(f'cell at {l}: {ha(l):.2f} ha; 16 is {16/ha(l)-1:+.1%}')
# EPSG:7755, Lambert conformal conic: standard parallels 12.472955 and 35.1728044444444, WGS 84
t = lambda p: math.tan(math.pi/4-p/2)/((1-e*math.sin(p))/(1+e*math.sin(p)))**(e/2); m = lambda p: math.cos(p)/math.sqrt(1-e2*math.sin(p)**2)
p1, p2 = r(12.472955), r(35.1728044444444); n = (math.log(m(p1))-math.log(m(p2)))/(math.log(t(p1))-math.log(t(p2))); F = m(p1)/(n*t(p1)**n)
for l in (8, 13.5, 24, 30, 37): k = n*F*t(r(l))**n/m(r(l)); print(f'EPSG:7755 at {l}: length {k-1:+.3%}, area {k*k-1:+.2%}')
print('dry soil at 75:', 4.2*75/(10-.058*75), 75*75/(175-75)); print('gradient with 3.141592:', 3.141592/math.pi-1)
