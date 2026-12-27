#!/bin/sh
# Published change layers of Chintamani: six vectors by WFS, six rasters by WCS.
# usage: fetch.sh DIR. One request after the other; a file that exists is kept;
# the first failure stops the run. DIR/requests.tsv gets every request.
set -eu
mkdir -p "$1"; cd "$1"
base=https://geoserver.core-stack.org:8443/geoserver/change_detection
get() {
  [ ! -e "$1" ] || return 0
  at=$(TZ=Asia/Kolkata date '+%Y-%m-%d %H:%M:%S IST')
  info=$(curl --max-time 120 -sS -o "$1.part" -w '%{http_code}	%{size_download}	%{time_total}' "$2") || info="failed	0	0"
  sum=$(shasum -a 256 "$1.part" | cut -d' ' -f1)
  printf '%s\t%s\t%s\t%s\n' "$at" "$1" "$info" "$sum" | tee -a requests.tsv
  case $info in 200*) ;; *) echo "stopped at $1" >&2; exit 1;; esac
  # GeoServer reports errors as XML with status 200.
  if head -c 200 "$1.part" | grep -q '<?xml'; then head -c 600 "$1.part" >&2; exit 1; fi
  mv "$1.part" "$1"
}
for t in Deforestation Afforestation Degradation Urbanization CropIntensity ShrubChange; do
  get "$t.json" "$base/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=change_detection%3Achange_vector_chik_ballapur_chintamani_$t&outputFormat=application%2Fjson"
done
for t in Deforestation Afforestation Degradation Urbanization CropIntensity ShrubChange; do
  get "$t.tif" "$base/wcs?service=WCS&request=GetCoverage&version=2.0.1&coverageId=change_detection__change_chik_ballapur_chintamani_$t&format=image/geotiff&compression=DEFLATE"
done
