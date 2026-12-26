// Runs the proved code for every watershed, away from the page.
import {stages} from './stages.js';
import {chain, arrays} from './chain.js';
const get = async f => { const r = await fetch(f); if (!r.ok) throw new Error(`${f}: ${r.status}`); return r; };
const unzip = async f => new Response((await get(f)).body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();
const STEP = 4; // the map shows one pixel in four, each way
let index, mine, c, size, busy = Promise.resolve();

// Each worker takes every nth watershed.
async function start(part, parts) {
  index = await (await get('index.json')).json(); mine = index.windows.filter((_, i) => i % parts === part);
  const names = Object.keys(index.arrays);
  const bytes = Object.fromEntries(await Promise.all(names.map(async n => [n, await unzip(`data/${n}.gz`)])));
  const k = await stages(get); size = k.size;
  c = chain(k, arrays(index.arrays, bytes));
  if (part === 0) postMessage({type: 'index', index: {w: index.w, h: index.h, lat: index.lat, rings: index.rings, windows: index.windows.map(({uid, row, col, width, ground}) => ({uid, row, col, width, height: ground.length}))}, size});
}
function picture(w, pixels) {
  // Samples at the same places of the whole map, so that neighbours fit.
  const r0 = Math.ceil(w.row / STEP), c0 = Math.ceil(w.col / STEP), h = Math.max(0, Math.ceil((w.row + w.ground.length) / STEP) - r0), wd = Math.max(0, Math.ceil((w.col + w.width) / STEP) - c0);
  const n = w.width * w.ground.length, years = pixels.length / n, out = new Uint8Array(wd * h * years);
  for (let j = 0, p = 0; j < years; j++) for (let r = 0; r < h; r++) for (let x = 0; x < wd; x++)
    out[p++] = pixels[j * n + ((r0 + r) * STEP - w.row) * w.width + (c0 + x) * STEP - w.col];
  return {r0, c0, h, w: wd, codes: out};
}
const water = (i, on) => { const r = c.water(i, on); return {periods: r.periods, lost: r.lost}; };
async function all(on) {
  let pixels = 0;
  for (const w of mine) {
    const i = index.watersheds.indexOf(w.uid), b = new Uint8Array(await unzip(`w/${w.uid}.gz`)); pixels += b.length;
    const land = c.land(w, b), p = picture(w, b);
    postMessage({type: 'watershed', uid: w.uid, i, land, water: water(i, on), on, drought: c.drought(i, land.crops), published: Array.from(c.published(i)), picture: p}, [p.codes.buffer]);
  }
  postMessage({type: 'done', pixels});
}
async function again(on) {
  const out = {};
  for (const w of mine) out[w.uid] = water(index.watersheds.indexOf(w.uid), on);
  postMessage({type: 'water', on, out});
}
const fail = e => postMessage({type: 'error', message: e.message});
onmessage = ({data}) => { busy = busy.then(() => data.type === 'start' ? start(data.part, data.parts).then(() => all(data.on)) : again(data.on)).catch(fail); };
