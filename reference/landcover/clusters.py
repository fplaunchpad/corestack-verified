from common import *
c=ee.FeatureCollection(CF.PAN_INDIA_L3_LULC_CLUSTERS).getInfo()['features']; json.dump([x['properties'] for x in c],open('clusters.json','w'))
