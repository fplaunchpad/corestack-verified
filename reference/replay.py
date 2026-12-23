"""Replay CoRE Stack's public vector layer, without implying that the pixels are verified."""
import csv, json, sys, hashlib, subprocess, tempfile
from decimal import Decimal
from pathlib import Path
from fractions import Fraction

URL = "https://geoserver.core-stack.org:8443/geoserver/crop_intensity/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=crop_intensity%3Achik_ballapur_chintamani_intensity&outputFormat=application%2Fjson"
def replay(file):
    raw = Path(file).read_bytes()
    features = json.loads(raw, parse_float=Decimal)['features']
    rows = []
    for f in features:
        p = f['properties']
        den, = [k for k in p if k.startswith('total_cropable_area_ever_hydroyear_2017_')]
        for year in range(2017, int(den[-4:])+1):
            fields = [p[f'{key}_cropped_area_{year}'] for key in
                      ['single_kharif','single_non_kharif','doubly','triply']] + [p[den]]
            assert all(x is not None and x >= 0 for x in fields)
            scale = max(0,*[-Decimal(x).as_tuple().exponent for x in fields])
            units = [int(Decimal(x).scaleb(scale)) for x in fields]
            rows.append((p['uid'], year, fields, p[f'cropping_intensity_{year}'],units))
    assert len(set((x[0],x[1]) for x in rows)) == len(rows)
    with tempfile.TemporaryDirectory() as d:
        inputs = Path(d)/'areas'
        inputs.write_text(''.join(' '.join(map(str,x[-1]))+'\n' for x in rows))
        results = subprocess.check_output(['./crop',inputs,'areas'],text=True).splitlines()
    diffs=[]; empty=0
    with open('replay.csv','w') as fp:
        writer=csv.writer(fp)
        writer.writerow('uid year kharif non_kharif double triple ever reported replay annual_denominator_ratio abs_error'.split())
        for (uid,year,fields,expected,_),line in zip(rows,results,strict=True):
            n,d,a=map(int,line.split())
            value=float(Fraction(n,d)) if d else 0.0
            if not d: empty+=1
            err=abs(value-float(expected))
            diffs.append(err)
            writer.writerow([uid,year,*fields,expected,value,n/a if a else None,err])
            if uid=='2_28284' and year==2017: print('2_28284 2017',value,n/a)
    print('sha256',hashlib.sha256(raw).hexdigest())
    print(len(features),'features,',len(rows),'rows,',empty,'empty denominators,',
          sum(x<=1e-10 for x in diffs),'within 1e-10, max absolute error',max(diffs))
if __name__=='__main__': replay(sys.argv[1])
