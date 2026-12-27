// The proved functions that the page uses, with names for their arguments and figures.
// The order here has to be that of ../join/join_entry.ml: no proof checks it.
import {load} from './bridge.js';
const FILES = ['areas', 'join'];
const accept = (refused, what) => { if (refused) throw new Error(`refused: ${what}`); };
// One object for each row of an array of figures.
function table(figures, ...names) {
  const out = [], w = names.length;
  for (let p = 0; p < figures.length; p += w) out.push(Object.fromEntries(names.map((n, i) => [n, figures[p + i]])));
  return out;
}

// read gives the bytes, or a Response, of a file.
export async function stages(read) {
  const [areas, join] = await Promise.all(FILES.map(async f => load(await read(f + '.wasm'))));
  const ints = (o, ...names) => names.map(n => ['ints', o[n]]);
  return {
    size: areas.size + join.size,
    // Square centimetres of classes 1 to 13 and of missing data.
    areas: (pixels, width, ground) => areas.call('areas', [['pixels', pixels], ['int', width], ['ints', ground]], ['list', 'int']),
    // From the land, rain and evapotranspiration of a watershed to its runoff and balance.
    water(land, years, waterRunsOff, rain, et) {
      const [refused, figures, noData, runoff] = join.call('water', [...ints(land, 'kind', 'soil', 'gradient', 'area'), ['int', years], ['bool', waterRunsOff], ['ints', rain], ['ints', et]], ['tuple', 'bool', 'ints', 'ints', 'ints']);
      accept(refused, 'land, rain or evapotranspiration');
      const periods = table(figures, 'first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage');
      for (const p of periods) { p.known = p.known === 1; p.storageKnown = p.storageKnown === 1; }
      return {runoff, noData, periods};
    },
    // areas has the 14 areas of each year, one year after the other.
    crops(areas_, years) {
      const [refused, figures] = join.call('crops', [['ints', areas_], ['int', years]], ['tuple', 'bool', 'ints']);
      accept(refused, 'areas of crops');
      return table(figures, 'sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest', 'total');
    },
    drought(areas_, weather, years) {
      const [refused, f] = join.call('drought', [['ints', areas_], ...ints(weather, 'rain', 'normal', 'spi', 'known', 'vci', 'mai', 'onset'), ['int', years]], ['tuple', 'bool', 'ints']);
      accept(refused, 'areas or weather');
      return Array.from({length: years}, (_, j) => { const r = f.slice(49 * j, 49 * (j + 1)); return {onset: r[0], labels: r.slice(2, 27), windows: r.slice(27), drySpell: r[1]}; });
    },
  };
}
