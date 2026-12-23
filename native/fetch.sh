#!/bin/sh
# A newer GeoServer response is useful, but it is a different experiment.
set -eu
cd "$(dirname "$0")"
test ! -e chintamani.json || { echo 'chintamani.json already exists' >&2; exit 1; }
tmp=$(mktemp ./download.XXXXXX)
trap 'rm -f "$tmp"' EXIT
curl -fLSs 'https://geoserver.core-stack.org:8443/geoserver/crop_intensity/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=crop_intensity%3Achik_ballapur_chintamani_intensity&outputFormat=application%2Fjson' -o "$tmp"
echo "d6b7dfb035779aab21ace9396b6736839f3f3ea5608db2f3fa305261cf10291b  $tmp" | shasum -a 256 -c -
mv "$tmp" chintamani.json
