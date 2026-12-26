// Joins the stages for one watershed. The figures come from the proved code; what
// this file does is not proved: it cuts series, matches codes and adds up the units
// that hold the same water. test-chain.mjs compares it with an independent program.

const DAY = 86400000;
const YEARS = [2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024, 2025];
export const FIRST_WEEK = 19, WEEKS = 25, WINDOWS = 22; // standard weeks 19 to 43
export {YEARS};

// Covers as the inputs number them (Dynamic World), and as the runoff stage does.
const COVER = {0: 7 /* water */, 1: 0 /* trees */, 4: 4 /* crops */, 5: 2 /* shrub */, 6: 5 /* built */, 7: 3 /* bare */};
// Soil codes of HYSOGs250m to groups A to D. 11 to 14 are soils with high ground water,
// taken as drained. Land without a group is taken as D.
const SOIL = {0: 3, 1: 0, 2: 1, 3: 2, 4: 3, 11: 0, 12: 1, 13: 2, 14: 3};

const day0 = Date.UTC(2017, 5, 26), at = (y, m, d) => (Date.UTC(y, m - 1, d) - day0) / DAY;
export const START = at(2017, 7, 1);
// A code that is not in a list must stop the work, not become undefined.
const code = (table, v, what) => { if (!(v in table)) throw new Error(`unknown ${what} ${v}`); return table[v]; };

// inputs: the arrays of the manifest by name, as {data, shape}. i: the watershed.
export function chain(k, inputs) {
  const holds = new Map();
  const retention = (water, cover, soil, bin) => {
    const key = `${water} ${cover} ${soil} ${bin}`;
    if (!holds.has(key)) holds.set(key, k.retentions(water, code(COVER, cover, 'cover'), code(SOIL, soil, 'soil'),
      Math.round(inputs.slope_bin.data[2 * bin] / 100))); // millionths to ten-thousandths
    return holds.get(key);
  };
  const row = (name, ...at) => { // the last axis of an array
    const {data, shape} = inputs[name], n = shape.at(-1); let p = 0;
    at.forEach((v, j) => { if (!(v >= 0 && v < shape[j])) throw new Error(`${name} has no ${at}`); p = p * shape[j] + v; });
    return data.subarray(p * n, (p + 1) * n);
  };

  function land(window, pixels) {
    const size = window.width * window.ground.length;
    const areas = YEARS.map((_, j) => k.areas(pixels.subarray(j * size, (j + 1) * size), window.width, window.ground));
    const total = areas.map(a => a.reduce((s, v) => s + v, 0)), of = g => areas.map(a => a[g - 1]);
    const crops = k.crops(0, of(8), of(9), of(10), of(11), of(14), total);
    return {areas, total, crops};
  }

  // The daily runoff of a watershed. Crops hold other water in each season, so each
  // hydrological year has three runs, each with the five days before it.
  function runoff(i, water) {
    const rain = row('rain_day', i), end = START + 14 * inputs.et_fortnight.shape[1];
    const from = inputs.unit_start.data[i], to = inputs.unit_start.data[i + 1];
    const out = [], lost = [];
    YEARS.forEach((y, j) => {
      const cuts = [at(y, 7, 1), at(y, 11, 1), at(y + 1, 3, 1), at(y + 1, 7, 1)];
      for (let s = 0; s < 3; s++) {
        const a = cuts[s], b = Math.min(cuts[s + 1], end);
        if (b <= a) continue;
        const units = new Map(); let gap = 0;
        for (let u = from; u < to; u++) {
          const area = Number(inputs.unit_area.data[9 * u + j]);
          if (!area) continue;
          const [kind, soil, bin] = inputs.unit_kind.data.subarray(3 * u, 3 * u + 3);
          const cover = inputs.cover.data[3 * kind + s];
          if (cover < 0) { gap += area; continue; } // land without data in the map is left out and reported
          const r = retention(water, cover, soil, bin), key = r.join();
          const w = units.get(key); if (w) w.area += area; else units.set(key, {r, area});
        }
        const list = [...units.values()], q = k.watershedRunoff(rain.subarray(a - 5, b), list.map(w => w.r[0]), list.map(w => w.r[1]), list.map(w => w.r[2]), list.map(w => w.area));
        for (let d = 5; d < q.length; d++) out.push(q[d]);
        lost.push(gap);
      }
    });
    return {rain: rain.subarray(START, end), runoff: out, lost: Math.max(...lost)};
  }

  function water(i, runsOff) {
    const r = runoff(i, runsOff);
    return {...r, periods: k.balance(r.rain, r.runoff, row('et_fortnight', i), 14, 0)};
  }

  function drought(i, crops) {
    const pick = (name, j, first, n) => Array.from({length: n}, (_, w) => inputs[name].data[(j * inputs[name].shape[1] + first + w) * 114 + i]);
    // Sown in kharif, over its mean of 2017 to 2024, as a pair of numbers.
    const base = crops.slice(0, 8).map(c => c.kharif), known = base.every(v => v >= 0);
    const usual = known ? base.reduce((s, v) => s + v, 0) : -1;
    return YEARS.map((_, j) => {
      const known_ = pick('spi_known', j, 0, WINDOWS);
      // Ten-thousandths to thousandths, rounded down: that keeps "under -1.5" exact.
      const spi = pick('spi', j, 0, WINDOWS).map((v, w) => known_[w] ? Math.floor(v / 10) : -1000000);
      const week = inputs.onset_week.data[114 * j + i], last = FIRST_WEEK + WEEKS - 1;
      const onset = week < 0 || week > last ? -1 : Math.max(week - FIRST_WEEK, 0);
      const sown = crops[j].kharif < 0 || !known ? -1 : 8 * crops[j].kharif;
      return {onset, ...k.drought(onset, pick('week_rain', j, FIRST_WEEK - 1, WEEKS), pick('week_normal', j, FIRST_WEEK - 1, WEEKS), spi,
        pick('vci', j, 0, WINDOWS), pick('mai', j, 0, WINDOWS), sown, usual)};
    });
  }
  // Rain, runoff, evapotranspiration, change and running total of each fortnight, as published.
  const published = i => inputs.published_fortnight.data.subarray(i * 1170, (i + 1) * 1170);
  return {land, water, drought, published};
}

// Reads the arrays that the manifest lists.
export function arrays(manifest, bytes) {
  return Object.fromEntries(Object.entries(manifest).map(([name, e]) => {
    const b = bytes[name], data = new (e.type === 'int64' ? BigInt64Array : Int32Array)(b);
    if (data.length !== e.shape.reduce((a, c) => a * c, 1)) throw new Error(`${name} has the wrong size`);
    return [name, {data, shape: e.shape}];
  }));
}
