#!/bin/sh
# Fetch native coverages. WCS 2.0.1, no scale, reprojection or crop request.
set -eu
cd "$(dirname "$0")"
mkdir -p build/india
cd build/india
fetch() {
  if [ ! -e "$1" ]; then
    curl --retry 2 --max-time 240 -fsSL "$2" -o "$1.part"
    mv "$1.part" "$1"
  fi
}
for n in 17 18 19 20 21 22 23 24 25; do
  fetch "20$n.tif" "https://geoserver.core-stack.org:8443/geoserver/LULC_level_3/wcs?service=WCS&request=GetCoverage&version=2.0.1&coverageId=LULC_level_3__LULC_${n}_$((n+1))_chik_ballapur_chintamani_level_3&format=image/geotiff&compression=DEFLATE"
done
fetch watersheds.json 'https://geoserver.core-stack.org:8443/geoserver/crop_intensity/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=crop_intensity%3Achik_ballapur_chintamani_intensity&outputFormat=application%2Fjson'
fetch layer.zip 'https://geoserver.core-stack.org:8443/geoserver/crop_intensity/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=crop_intensity%3Achik_ballapur_chintamani_intensity&outputFormat=SHAPE-ZIP'
# WFS timestamps can change on every request. Require an explicit choice.
if ! shasum -a 256 -c ../../inputs.sha256; then
  echo 'Live response differs from the saved run. Use the archived inputs for exact replay or review changes before running make india.' >&2
  exit 1
fi
