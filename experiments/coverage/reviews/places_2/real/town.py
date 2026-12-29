import sys; from times2_data import *
p=[f['properties'] for f in VV if f['properties']['vill_ID']==803231]; t=[q['TOT_P'] for q in p]; print(len(p), max(t), sum(t)-max(t), 'all lines of the layer', sum(f['properties']['TOT_P'] for f in VV)); print('villages without number: people', sum(f['properties']['TOT_P'] for f in VV if f['properties']['vill_ID']==0))
