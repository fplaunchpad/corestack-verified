// Puts the page together: node pack.mjs SITE INPUTS WATERSHEDS.json
// SITE already has the .wasm files and pixels.json and pixels.bin.
import fs from 'node:fs'; import zlib from 'node:zlib'; import path from 'node:path';
const [site, dir, boundaries] = process.argv.slice(2), here = import.meta.dirname;
const px = JSON.parse(fs.readFileSync(`${site}/pixels.json`)), bin = fs.openSync(`${site}/pixels.bin`);
const manifest = JSON.parse(fs.readFileSync(`${dir}/manifest.json`));
fs.rmSync(`${site}/w`, {recursive: true, force: true}); fs.mkdirSync(`${site}/w`); fs.mkdirSync(`${site}/data`, {recursive: true});
for (const w of px.windows) {
  const b = Buffer.alloc(w.width * w.ground.length * px.years.length); fs.readSync(bin, b, 0, b.length, w.at);
  fs.writeFileSync(`${site}/w/${w.uid}.gz`, zlib.gzipSync(b, {level: 6}));
}
const USED = ['rain_day', 'unit_start', 'unit_kind', 'unit_area', 'slope_bin', 'cover', 'et_fortnight', 'published_fortnight',
  'week_rain', 'week_normal', 'spi', 'spi_known', 'onset_week', 'vci', 'mai'];
for (const n of USED) fs.writeFileSync(`${site}/data/${n}.gz`, zlib.gzipSync(fs.readFileSync(`${dir}/${manifest.arrays[n].file}`)));
// Rings in pixels of the map.
const rings = {};
for (const f of JSON.parse(fs.readFileSync(boundaries)).features) {
  const g = f.geometry, ps = g.type === 'Polygon' ? [g.coordinates] : g.coordinates;
  rings[f.properties.uid] = ps.flat().map(r => r.flatMap(([x, y]) => [Math.round((x - px.x) / px.dx), Math.round((px.y - y) / px.dy)]));
}
fs.writeFileSync(`${site}/index.json`, JSON.stringify({w: px.w, h: px.h, lat: px.y - px.h * px.dy / 2, windows: px.windows, rings, watersheds: manifest.watersheds,
  arrays: Object.fromEntries(USED.map(n => [n, manifest.arrays[n]]))}));
for (const f of ['index.html', 'app.js', 'worker.js', 'bridge.js', 'stages.js', 'chain.js']) fs.copyFileSync(path.join(here, f), `${site}/${f}`);
console.log(`${px.windows.length} watersheds packed in ${site}`);
