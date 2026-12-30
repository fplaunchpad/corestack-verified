"""Whether a cell of GLDAS that has a number at one time has one at all times: images with a number for each cell of India and its seas."""
import os, ee
ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
B = ['Rainf_tavg','RootMoist_inst','SoilMoi0_10cm_inst','CanopInt_inst','AvgSurfT_inst','Qair_f_inst','Wind_f_inst','Psurf_f_inst','SoilTMP0_10cm_inst','Qsb_acc','Swnet_tavg','Lwnet_tavg','Qg_tavg','Qh_tavg','Qle_tavg','SWdown_f_tavg','Tair_f_inst']
box = ee.Geometry.Rectangle([66, 5, 98, 38], None, False)
for a, b in (('2018-07-01','2018-07-06'), ('2023-01-10','2023-01-15')):
    c = ee.ImageCollection('NASA/GLDAS/V021/NOAH/G025/T3H').filterDate(a, b); n = c.size().getInfo(); p = c.first().select(0).projection()
    h = c.select(B).count().unmask(0).setDefaultProjection(p).reduceRegion(ee.Reducer.frequencyHistogram(), box, crs='EPSG:4326', crsTransform=[.25, 0, -180, 0, -.25, 90], maxPixels=10**6).getInfo()
    print(a, n, 'images;', {k: v for k, v in list(h.items())[:2]}, 'bands with a count that is neither 0 nor all:', [k for k, v in h.items() if set(map(float, v)) - {0.0, float(n)}])
