// Takes the numbers of one watershed out of the arrays of all, for the proved code of
// ../join, and gives its answers to the page. Codes, dates, seasons, units and what goes
// from one stage to the next are in the proved code. That the right rows are taken here
// is not proved: test-chain.mjs and test_missing.py compare with independent programs.

export const YEARS = [2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024, 2025];
export const FIRST_WEEK = 19; // the standard week of the first drought label

// inputs: the arrays of the manifest by name, as {data, shape}. i: the watershed.
export function chain(k, inputs) {
  const years = YEARS.length, zones = inputs.unit_start.data.length - 1;
  const place = i => { if (!(Number.isInteger(i) && i >= 0 && i < zones)) throw new Error(`no watershed ${i}`); return i; };
  // The numbers of watershed i, where they are together or one in each row.
  const own = (name, i) => { const {data} = inputs[name], n = data.length / zones; return data.subarray(place(i) * n, (i + 1) * n); };
  const column = (name, i) => { const {data} = inputs[name]; place(i); return Int32Array.from({length: data.length / zones}, (_, r) => data[r * zones + i]); };

  // areas: the 14 areas of each year.
  function season(areas) {
    const rows = k.crops(areas.flat(), years);
    return {areas, total: rows.map(r => r.total), crops: rows.map(({total, ...r}) => r)};
  }
  function land(window, pixels) {
    const size = window.width * window.ground.length;
    return season(YEARS.map((_, j) => k.areas(pixels.subarray(j * size, (j + 1) * size), window.width, window.ground)));
  }
  function water(i, runsOff) {
    const from = inputs.unit_start.data[place(i)], to = inputs.unit_start.data[i + 1], units = inputs.unit_kind.data;
    const part = f => Int32Array.from({length: to - from}, (_, u) => f(3 * (from + u)));
    const {noData, ...r} = k.water({kind: part(p => units[p]), soil: part(p => units[p + 1]), gradient: part(p => inputs.slope_bin.data[2 * units[p + 2]]),
      area: inputs.unit_area.data.subarray(years * from, years * to)}, years, runsOff, own('rain_day', i), own('et_fortnight', i));
    return {...r, noData, lost: Math.max(...noData)};
  }
  const drought = (i, areas) => k.drought(areas.flat(), {rain: column('week_rain', i), normal: column('week_normal', i), spi: column('spi', i),
    known: column('spi_known', i), vci: column('vci', i), mai: column('mai', i), onset: column('onset_week', i)}, years);
  // Rain, runoff, evapotranspiration, change and running total of each fortnight, as published.
  const published = i => own('published_fortnight', i);
  return {land, season, water, drought, published};
}

// Reads the arrays that the manifest lists.
export function arrays(manifest, bytes) {
  return Object.fromEntries(Object.entries(manifest).map(([name, e]) => {
    const b = bytes[name], data = new (e.type === 'int64' ? BigInt64Array : Int32Array)(b);
    if (data.length !== e.shape.reduce((a, c) => a * c, 1)) throw new Error(`${name} has the wrong size`);
    return [name, {data, shape: e.shape}];
  }));
}
