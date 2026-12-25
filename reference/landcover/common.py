import sys,json,io,re,contextlib
import os
sys.path.insert(0,os.environ['CORESTACK_SRC']); import ee
K=os.environ['CORESTACK_KEY']; i=json.load(open(K)); ee.Initialize(ee.ServiceAccountCredentials(i['client_email'],K),project=i['project_id'])
import computing.lulc.utils.cropping_frequency as CF, computing.lulc.utils.built_up as BU, computing.lulc.utils.cropland as CL, computing.lulc.utils.water_body as WB, computing.lulc.misc as M
O_TOA,O_SR=CF.maskS2cloudTOA,M.mask_s2cloud
CSP=ee.ImageCollection('GOOGLE/CLOUD_SCORE_PLUS/V1/S2_HARMONIZED')
def withcs(img,t=0.6):
    # QA60 is replaced by a flag from Cloud Score+; the project's own mask function then reads it.
    img=ee.Image(img); q=img.linkCollection(CSP,['cs_cdf']).select('cs_cdf').lt(t).multiply(1024).toUint16().rename('QA60')
    return ee.Image(img.addBands(q,None,True))
def setmask(kind):
    a,b=(O_TOA,O_SR) if kind=='qa60' else (lambda im:O_TOA(withcs(im)),lambda im:O_SR(withcs(im)))
    CF.maskS2cloudTOA=a
    for m in (BU,CL,WB,M): m.mask_s2cloud=b
D=json.load(open('pts.json')); PTS=D['pts']
ROI=ee.FeatureCollection([ee.Feature(ee.Geometry.Rectangle([77.86,13.22,78.25,13.72]))])
def fc(ix): return ee.FeatureCollection([ee.Feature(ee.Geometry.Point(PTS[k]),{'k':k}) for k in ix])
@contextlib.contextmanager
def prof(out):
    b=io.StringIO()
    with ee.profilePrinting(destination=b): yield
    t=b.getvalue(); s=0
    for l in t.split('\n')[1:]:
        m=re.match(r'\s*([\d.]+)([kM]?)\s',l)
        if m: s+=float(m[1])*{'':1,'k':1e3,'M':1e6}[m[2]]
    out.append(s); out.append(t)
