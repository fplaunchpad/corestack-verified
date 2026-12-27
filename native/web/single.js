// The proved stages by themselves, for test-stages.mjs and test-depth.mjs. The page has them joined, in stages.js.
import {load} from './bridge.js';
const int = 'int', bool = 'bool', list = s => ['list', s], tuple = (...s) => ['tuple', ...s];
const names = (row, ...keys) => Object.fromEntries(keys.map((k, i) => [k, row[i]]));
const REFUSED = ['', 'rain', 'retention', 'area', 'lengths', 'total area', 'cover, soil or slope'];
const accept = (ok, what) => { if (!ok) throw new Error(`refused: ${what}`); };

const FILES = ['crops', 'runoff', 'balance', 'drought'];
// read gives the bytes of a file.
export async function stages(read) {
  const [crops, runoff, balance, drought] = await Promise.all(FILES.map(async f => load(await read(f + '.wasm'))));
  const series = (name, args) => {
    const [refused, days] = runoff.call(name, args, tuple(int, list(int)));
    accept(refused === 0, REFUSED[refused]); return days;
  };
  return {
    crops(allowed, kharif, other, double, triple, gap, zone) {
      const [ok, rows] = crops.call('run', [[int, allowed], ...[kharif, other, double, triple, gap, zone].map(a => ['ints', a])], tuple(bool, list(tuple(int, int, int, int, int, int))));
      accept(ok, 'areas of crops');
      return rows.map(r => names(r, 'sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest'));
    },
    retentions(waterRunsOff, cover, soil, slope) {
      const [refused, ...s] = runoff.call('retentions', [[bool, waterRunsOff], [int, cover], [int, soil], [int, slope]], tuple(int, int, int, int));
      accept(refused === 0, REFUSED[refused]); return s;
    },
    unitRunoff: (rain, [dry, average, wet]) => series('unit_runoff', [['ints', rain], [int, dry], [int, average], [int, wet]]),
    watershedRunoff: (rain, dry, average, wet, area) => series('watershed_runoff', [rain, dry, average, wet, area].map(a => ['ints', a])),
    balance(rain, runoff_, et, length, start) {
      const [ok, periods] = balance.call('run', [['ints', rain], ['ints', runoff_], ['ints', et], [int, length], [int, start]], tuple(bool, list(tuple(int, int, int, int, int, bool, int, bool, int))));
      accept(ok, 'water balance');
      return periods.map(r => names(r, 'first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage'));
    },
    drought(onset, rain, normal, spi, vci, mai, sown, usual) {
      const [ok, labels, windows, drySpell] = drought.call('run', [[int, onset], ...[rain, normal, spi, vci, mai].map(a => ['ints', a]), [int, sown], [int, usual]], tuple(bool, list(int), list(int), int));
      accept(ok, 'drought'); return {labels, windows, drySpell};
    },
  };
}
