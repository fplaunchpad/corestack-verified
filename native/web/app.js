import {YEARS, FIRST_WEEK} from './chain.js';
const $ = id => document.getElementById(id), NS = 'http://www.w3.org/2000/svg';
const color = n => getComputedStyle(document.documentElement).getPropertyValue('--' + n).trim();
const el = (tag, attrs = {}, text) => { const e = document.createElement(tag); Object.assign(e, attrs); if (text !== undefined) e.textContent = text; return e; };
const mm = um => um / 1000, whole = v => Math.round(v).toLocaleString('en-IN').replace('-', '−'), signed = v => (v > 0 ? '+' : '') + whole(v);
const span = y => `${y}–${String(y + 1).slice(2)}`, DAY = 86400000, T0 = Date.UTC(2017, 6, 1);
const date = k => new Date(T0 + 14 * k * DAY), short = d => d.toLocaleDateString('en-GB', {day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC'});
const inYear = y => { const a = Math.ceil((Date.UTC(y, 6, 1) - T0) / DAY / 14), b = Math.ceil((Date.UTC(y + 1, 6, 1) - T0) / DAY / 14); return [a, b]; };

const state = {year: 2020, measure: 'cover', uid: null, on: true}, sheds = new Map();
let index, paths;
// A few workers share the watersheds and leave half of the processors free.
const workers = Array.from({length: Math.max(1, Math.min(4, Math.floor((navigator.hardwareConcurrency || 2) / 2)))}, () => new Worker('worker.js', {type: 'module'}));
const send = m => workers.forEach((w, part) => w.postMessage({...m, part, parts: workers.length}));

// Rain, runoff, evapotranspiration and change of a year in mm, or null if something is missing.
function year(s, y) {
  const w = s.water[state.on]; if (!w) return null;
  const [a, b] = inYear(y), p = w.periods.slice(a, b);
  if (!p.length || p.some(x => !x.known)) return null;
  const sum = f => mm(p.reduce((t, x) => t + x[f], 0));
  return {rain: sum('rain'), runoff: sum('runoff'), et: sum('et'), change: sum('change'), fortnights: p.length};
}
const bad = (s, y) => s.drought[y - 2017].labels.filter(v => v >= 2).length;

const COVER = [['One crop', 'crop1', [8, 9]], ['Two crops', 'crop2', [10]], ['Three crops', 'crop3', [11]], ['Trees and plantation', 'trees', [6, 13]], ['Water', 'water', [2, 3, 4]], ['Built-up', 'built', [1]], ['Shrub, barren, other', 'other', [5, 7, 12]]];
const SEQ = ['s0', 's1', 's2', 's3', 's4', 's5'];
const steps = (cuts, unit) => ({cuts, unit, name: v => SEQ[cuts.filter(c => v >= c).length]});
const MEASURES = {
  cover: {label: 'Land cover', title: y => `Land cover, ${span(y)}`},
  intensity: {label: 'Crops per year on sown land', title: y => `Crops per year on sown land, ${span(y)}`, value: (s, y) => { const v = s.crops[y - 2017].intensity; return v < 0 ? null : v / 10000; }, text: v => v.toFixed(2), ...steps([1.2, 1.4, 1.6, 1.8, 2], '')},
  runoff: {label: 'Share of rain that runs off', title: y => `Share of rain that runs off, ${span(y)}`, value: (s, y) => { const w = year(s, y); return w && w.rain > 0 ? 100 * w.runoff / w.rain : null; }, text: v => v.toFixed(0) + '%', ...steps([4, 8, 12, 18, 25], '%')},
  change: {label: 'Change in storage', title: y => `Change in storage, ${span(y)}, mm`, value: (s, y) => year(s, y)?.change ?? null, text: v => signed(v) + ' mm', diverging: 400},
  drought: {label: 'Weeks of moderate or severe drought', title: y => `Weeks of moderate or severe drought, ${y}, of 25`, value: bad, text: v => `${v} weeks`, ...steps([1, 4, 8, 12, 16], '')},
};
const mix = (a, b, t) => { const p = h => [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)), [x, y] = [p(a), p(b)]; return `rgb(${x.map((v, i) => Math.round(v + (y[i] - v) * t)).join()})`; };
const fill = (m, v) => v === null ? 'transparent' : m.diverging ? mix(color('mid'), color(v < 0 ? 'neg' : 'pos'), Math.min(1, Math.abs(v) / m.diverging)) : color(m.name(v));

// The map
const canvas = $('map'), STEP = 4;
const cover = document.createElement('canvas');
function paintCover(only) {
  const g = cover.getContext('2d'), rgb = {};
  for (const [, c, codes] of COVER) { const h = color(c), v = [1, 3, 5].map(i => parseInt(h.slice(i, i + 2), 16)); for (const k of codes) rgb[k] = v; }
  for (const s of only ? [only] : sheds.values()) {
    const p = s.picture; if (!p.w || !p.h) continue;
    const im = g.getImageData(p.c0, p.r0, p.w, p.h), at = (state.year - 2017) * p.w * p.h;
    for (let i = 0; i < p.w * p.h; i++) {
      const code = p.codes[at + i]; if (code === 254) continue;
      const c = rgb[code] ?? [0, 0, 0]; im.data[4*i] = c[0]; im.data[4*i+1] = c[1]; im.data[4*i+2] = c[2]; im.data[4*i+3] = rgb[code] ? 255 : 0;
    }
    g.putImageData(im, p.c0, p.r0);
  }
}
function paintMap() {
  if (!index) return;
  const g = canvas.getContext('2d'), m = MEASURES[state.measure];
  g.setTransform(1, 0, 0, 1, 0, 0); g.clearRect(0, 0, canvas.width, canvas.height);
  if (state.measure === 'cover') g.drawImage(cover, 0, 0);
  g.scale(1 / STEP, 1 / STEP); g.lineJoin = 'round';
  for (const [uid, path] of paths) {
    const s = sheds.get(uid);
    if (s && m.value) { g.fillStyle = fill(m, m.value(s, state.year)); g.fill(path, 'evenodd'); }
    g.strokeStyle = s && state.measure !== 'cover' ? color('surface') : color('axis'); g.lineWidth = s && state.measure !== 'cover' ? 10 : 6; g.stroke(path);
  }
  if (paths.has(state.uid)) { g.strokeStyle = color('surface'); g.lineWidth = 32; g.stroke(paths.get(state.uid)); g.strokeStyle = color('ink'); g.lineWidth = 16; g.stroke(paths.get(state.uid)); }
  $('mapTitle').textContent = m.title(state.year);
  const key = $('mapKey'); key.replaceChildren();
  const add = (c, t) => { const x = el('span'), i = el('i'); i.style.background = c; x.append(i, t); key.append(x); };
  if (state.measure === 'cover') for (const [t, c] of COVER) add(color(c), t);
  else if (m.diverging) for (const v of [-m.diverging, -m.diverging / 2, 0, m.diverging / 2, m.diverging]) add(fill(m, v), signed(v) + (v === -m.diverging ? ' or less' : v === m.diverging ? ' or more' : ''));
  else SEQ.forEach((c, i) => add(color(c), i === 0 ? `under ${m.cuts[0]}${m.unit}` : i === 5 ? `${m.cuts[4]}${m.unit} or more` : `${m.cuts[i-1]} to ${m.cuts[i]}${m.unit}`));
}
const under = e => { const r = canvas.getBoundingClientRect(), g = canvas.getContext('2d'); g.setTransform(1, 0, 0, 1, 0, 0); const x = (e.clientX - r.left) / r.width * index.w, y = (e.clientY - r.top) / r.height * index.h; for (const [uid, p] of paths) if (g.isPointInPath(p, x, y, 'evenodd')) return uid; return null; };
canvas.onclick = e => { const u = index && under(e); if (u) choose({uid: u}); };
canvas.onpointermove = e => {
  const u = index && under(e), s = sheds.get(u), m = MEASURES[state.measure]; if (!u) return hide();
  const v = s && m.value ? m.value(s, state.year) : null; tip(e, `Watershed ${u}`, !s ? [['', 'not worked out yet']] : m.value ? [[v === null ? 'no figure' : m.text(v), '']] : []);
};
canvas.onpointerleave = () => hide();

// Tooltip: rows are [value, label, colour].
function tip(e, head, rows) {
  const t = $('tip'); t.replaceChildren(el('div', {}, head));
  for (const [v, l, c] of rows) { const d = el('div'); if (c) { const i = el('i'); i.style.background = color(c); d.append(i); } d.append(el('b', {}, v), el('span', {className: 'quiet'}, l)); t.append(d); }
  t.hidden = false;
  const box = e.currentTarget?.getBoundingClientRect?.(), x = e.clientX ?? box.left + box.width / 2, y = e.clientY ?? box.top;
  t.style.left = Math.min(x + 14, innerWidth - t.offsetWidth - 8) + 'px'; t.style.top = Math.max(8, y - t.offsetHeight - 12) + 'px';
}
const hide = () => { $('tip').hidden = true; };

// Charts
const W = 720;
function svg(h) { const s = document.createElementNS(NS, 'svg'); s.setAttribute('viewBox', `0 0 ${W} ${h}`); s.add = (tag, a, text) => { const e = document.createElementNS(NS, tag); for (const k in a) e.setAttribute(k, a[k]); if (text !== undefined) e.textContent = text; s.append(e); return e; }; return s; }
const line = (s, x1, y1, x2, y2, c = 'grid', w = 1) => s.add('line', {x1, y1, x2, y2, stroke: `var(--${c})`, 'stroke-width': w});
const ticks = (lo, hi) => { const raw = (hi - lo) / 4 || 1, p = 10 ** Math.floor(Math.log10(raw)), st = [1, 2, 5, 10].map(k => k * p).find(k => k >= raw), out = []; for (let v = Math.ceil(lo / st) * st; v <= hi + 1e-9; v += st) out.push(Math.abs(v) < 1e-9 ? 0 : v); return out; };
const column = (x, w, y0, y1, c, round = true) => { const r = round ? Math.min(4, w / 2, y0 - y1) : 0; return {d: `M${x},${y0}V${y1 + r}q0,${-r} ${r},${-r}h${w - 2*r}q${r},0 ${r},${r}V${y0}Z`, fill: `var(--${c})`}; };
function card(id, title, sub, keys, body, head, rows) {
  const c = $(id), k = el('div', {className: 'key'});
  for (const [n, t, l] of keys) { const s = el('span'), i = el('i', {className: l ? 'line' : ''}); i.style.background = color(n); s.append(i, t); k.append(s); }
  const open = c.querySelector('details')?.open, d = el('details', {open: !!open}), t = el('table'), tr = el('tr'), sc = el('div', {className: 'scroll'}); d.append(el('summary', {}, 'Table'), sc); sc.append(t); t.append(tr);
  head.forEach(h => tr.append(el('th', {scope: 'col'}, h)));
  rows.forEach(r => { const x = el('tr'); r.forEach(v => x.append(el('td', {}, v))); t.append(x); });
  c.replaceChildren(el('h3', {}, title), el('p', {className: 'quiet'}, sub), ...(keys.length ? [k] : []), body, d);
}
const hover = (e, f) => { e.classList.add('hit'); e.addEventListener('pointermove', f); e.addEventListener('focus', f); e.addEventListener('pointerleave', hide); e.addEventListener('blur', hide); };

function storage(s) {
  const p = s.water[state.on].periods, mine = p.map(x => x.storageKnown ? mm(x.storage) : null), theirs = p.map((_, k) => mm(s.published[5 * k + 4]));
  let run = 0; const added = p.map((_, k) => mm(run += s.published[5 * k + 3]));
  const all = [0, ...mine.filter(v => v !== null), ...theirs, ...added], lo = Math.min(...all), hi = Math.max(...all), H = 230, L = 52, R = W - 8, T = 8, B = H - 24;
  const x = k => L + (R - L) * k / p.length, y = v => B - (B - T) * (v - lo) / (hi - lo || 1), g = svg(H);
  const [a, b] = inYear(state.year); g.add('rect', {x: x(a), y: T, width: x(Math.min(b, p.length)) - x(a), height: B - T, fill: 'var(--grid)', opacity: .5});
  for (const v of ticks(lo, hi)) { line(g, L, y(v), R, y(v), v ? 'grid' : 'axis'); g.add('text', {x: L - 8, y: y(v) + 4, 'text-anchor': 'end'}, whole(v)); }
  YEARS.forEach(yr => { const m = inYear(yr); g.add('text', {x: x((m[0] + Math.min(m[1], p.length)) / 2), y: H - 6, 'text-anchor': 'middle', ...(yr === state.year ? {class: 'on'} : {})}, span(yr)); });
  const path = v => { let d = 'M' + x(0) + ',' + y(0), up = false; v.forEach((q, k) => { if (q === null) { up = true; return; } d += (up ? 'M' : 'L') + x(k + 1).toFixed(1) + ',' + y(q).toFixed(1); up = false; }); return d; };
  g.add('path', {d: path(theirs), fill: 'none', stroke: 'var(--third)', 'stroke-width': 2, 'stroke-linejoin': 'round'});
  g.add('path', {d: path(added), fill: 'none', stroke: 'var(--runoff)', 'stroke-width': 2, 'stroke-linejoin': 'round'});
  g.add('path', {d: path(mine), fill: 'none', stroke: 'var(--rain)', 'stroke-width': 2, 'stroke-linejoin': 'round'});
  const cross = line(g, 0, T, 0, B, 'ink2'); cross.style.display = 'none';
  const hit = g.add('rect', {x: L, y: T, width: R - L, height: B - T, fill: 'transparent', tabindex: 0, 'aria-label': 'Storage by fortnight. Use the arrow keys.'}); let at = p.length - 1;
  const show = e => { if (e.clientX !== undefined) { const r = g.getBoundingClientRect(); at = Math.max(0, Math.min(p.length - 1, Math.round(((e.clientX - r.left) / r.width * W - L) / (R - L) * p.length) - 1)); }
    cross.style.display = ''; cross.setAttribute('x1', x(at + 1)); cross.setAttribute('x2', x(at + 1));
    const r = g.getBoundingClientRect(); tip({clientX: r.left + x(at + 1) / W * r.width, clientY: e.clientY ?? r.top + 40}, `To ${short(new Date(date(at + 1) - DAY))}`, [[mine[at] === null ? 'missing' : signed(mine[at]) + ' mm', 'this page', 'rain'], [signed(added[at]) + ' mm', 'published changes, added up', 'runoff'], [signed(theirs[at]) + ' mm', 'published total', 'third']]); };
  hover(hit, show); for (const n of ['pointerleave', 'blur']) hit.addEventListener(n, () => { cross.style.display = 'none'; });
  hit.addEventListener('keydown', e => { const d = {ArrowLeft: -1, ArrowRight: 1}[e.key]; if (d) { at = Math.max(0, Math.min(p.length - 1, at + d)); show({}); e.preventDefault(); } });
  const ends = YEARS.map(yr => Math.min(inYear(yr)[1], p.length) - 1);
  card('storage', 'Water stored since July 2017', 'Rain less runoff less evapotranspiration, added up, in mm. The published total starts again after every 26 fortnights (issue 42).', [['rain', 'This page', 1], ['runoff', 'Published changes, added up', 1], ['third', 'Published total', 1]], g,
    ['End of', 'This page, mm', 'Published changes added up, mm', 'Published total before it restarts, mm'], ends.map((k, i) => [span(YEARS[i]), mine[k] === null ? 'missing' : signed(mine[k]), signed(added[k]), signed(theirs[Math.min(26 * i + 25, p.length - 1)])]));
}
function fortnights(s) {
  const [a, b] = inYear(state.year), p = s.water[state.on].periods.slice(a, b), H = 200, L = 52, R = W - 8, T = 8, B = H - 24, hi = Math.max(10, ...p.map(x => mm(x.rain))), g = svg(H), y = v => B - (B - T) * v / hi, slot = (R - L) / (b - a);
  for (const v of ticks(0, hi)) { line(g, L, y(v), R, y(v), v ? 'grid' : 'axis'); g.add('text', {x: L - 8, y: y(v) + 4, 'text-anchor': 'end'}, whole(v)); }
  let month = -1; const f = v => v < 0 ? 'missing' : mm(v).toFixed(1) + ' mm';
  p.forEach((q, k) => {
    const x = L + slot * k, w = Math.min(24, (slot - 4) / 2 - 1), d = date(a + k), m = d.getUTCMonth();
    if (m !== month) { g.add('text', {x: x + 2, y: H - 6}, d.toLocaleDateString('en-GB', {month: 'short', timeZone: 'UTC'})); month = m; }
    if (q.rain > 0) g.add('path', column(x + 1, w, B, y(mm(q.rain)), 'rain')); if (q.runoff > 0) g.add('path', column(x + w + 3, w, B, y(mm(q.runoff)), 'runoff'));
    const hit = g.add('rect', {x, y: T, width: slot, height: B - T, fill: 'transparent', tabindex: 0, 'aria-label': `${short(d)}: rain ${f(q.rain)}, runoff ${f(q.runoff)}`});
    hover(hit, e => tip(e, `14 days from ${short(d)}`, [[f(q.rain), 'rain', 'rain'], [f(q.runoff), 'runoff', 'runoff'], [f(q.et), 'evapotranspiration']]));
  });
  card('fortnights', `Rain and runoff, ${span(state.year)}`, 'mm in each fortnight', [['rain', 'Rain'], ['runoff', 'Runoff']], g, ['From', 'Rain, mm', 'Runoff, mm', 'Evapotranspiration, mm', 'Change, mm'],
    p.map((q, k) => [short(date(a + k)), ...['rain', 'runoff', 'et'].map(f => q[f] < 0 ? 'missing' : mm(q[f]).toFixed(1)), q.known ? mm(q.change).toFixed(1).replace('-', '−') : 'missing']));
}
function crops(s) {
  const H = 200, L = 52, R = W - 8, T = 12, B = H - 24, g = svg(H), slot = (R - L) / 9, rows = s.areas.map((a, j) => [a[7] + a[8], a[9], a[10]].map(v => 100 * v / s.total[j]));
  const hi = Math.max(...rows.map(r => r[0] + r[1] + r[2])), y = v => B - (B - T) * v / hi, N = ['One crop', 'Two crops', 'Three crops'], C = ['crop1', 'crop2', 'crop3'];
  for (const v of ticks(0, hi)) { line(g, L, y(v), R, y(v), v ? 'grid' : 'axis'); g.add('text', {x: L - 8, y: y(v) + 4, 'text-anchor': 'end'}, whole(v) + '%'); }
  rows.forEach((r, j) => {
    const x = L + slot * j + (slot - 24) / 2; let base = 0;
    r.forEach((v, i) => { const y0 = y(base) - (i ? 2 : 0), y1 = y(base + v); if (y0 - y1 > .5) g.add('path', column(x, 24, y0, y1, C[i], i === 2)); base += v; });
    g.add('text', {x: x + 12, y: H - 6, 'text-anchor': 'middle', ...(YEARS[j] === state.year ? {class: 'on'} : {})}, span(YEARS[j]));
    const hit = g.add('rect', {x: L + slot * j, y: T, width: slot, height: B - T, fill: 'transparent', tabindex: 0, 'aria-label': `${span(YEARS[j])}: ${r.map((v, i) => `${N[i]} ${v.toFixed(0)}%`).join(', ')}`});
    hover(hit, e => tip(e, span(YEARS[j]), [...r.map((v, i) => [v.toFixed(1) + '%', N[i].toLowerCase(), C[i]]).reverse(), [s.crops[j].intensity < 0 ? 'none' : (s.crops[j].intensity / 10000).toFixed(2), 'crops per year on sown land']]));
  });
  card('crops', 'Sown land by number of crops', 'Share of the watershed', C.map((c, i) => [c, N[i]]), g, ['Year', ...N, 'Crops per year'], rows.map((r, j) => [span(YEARS[j]), ...r.map(v => v.toFixed(1) + '%'), s.crops[j].intensity < 0 ? 'none' : (s.crops[j].intensity / 10000).toFixed(2)]));
}
const CLASS = ['No drought', 'Mild', 'Moderate', 'Severe'];
function drought(s) {
  const L = 52, ch = 20, g = svg(9 * ch + 24), cw = (W - 8 - L) / 25;
  const from = w => new Date(Date.UTC(2021, 2, 5) + 7 * (w - 10) * DAY);
  s.drought.forEach((d, j) => {
    g.add('text', {x: L - 8, y: j * ch + 14, 'text-anchor': 'end', ...(YEARS[j] === state.year ? {class: 'on'} : {})}, YEARS[j]);
    d.labels.forEach((v, w) => { const early = d.onset < 0 || w < d.onset, q = g.add('rect', {x: L + w * cw + 1.5, y: j * ch + 1.5, width: cw - 3, height: ch - 3, rx: 2, ...(early ? {fill: 'transparent', stroke: 'var(--grid)'} : {fill: `var(--d${v})`})});
      hover(q, e => tip(e, `${YEARS[j]}, week ${FIRST_WEEK + w}, from ${from(FIRST_WEEK + w).toLocaleDateString('en-GB', {day: 'numeric', month: 'short', timeZone: 'UTC'})}`, [early ? ['No class', 'before the onset of the monsoon'] : [CLASS[v], '']])); });
  });
  let month = -1; for (let w = 0; w < 25; w++) { const d = from(FIRST_WEEK + w), m = d.getUTCMonth(); if (m !== month) { g.add('text', {x: L + w * cw + 1, y: 9 * ch + 17}, d.toLocaleDateString('en-GB', {month: 'short', timeZone: 'UTC'})); month = m; } }
  card('drought', 'Drought by week', 'Class of each week from May to October. Weeks before the onset of the monsoon are empty.', CLASS.map((c, i) => ['d' + i, c]), g, ['Year', ...CLASS.map(c => c + ', weeks'), 'Longest dry spell of 4 weeks or more'], s.drought.map((d, j) => [YEARS[j], ...CLASS.map((_, i) => d.labels.filter((v, w) => v === i && d.onset >= 0 && w >= d.onset).length), d.drySpell || 'none']));
}

function panel() {
  const s = sheds.get(state.uid), ready = !!s?.water[state.on]; $('right').classList.toggle('stale', !ready); if (!ready) return;
  hide(); $('name').textContent = `Watershed ${state.uid}`; $('sub').textContent = `${(s.total[0] / 1e10).toFixed(1)} km². Figures for ${span(state.year)}`;
  const w = year(s, state.year), c = s.crops[state.year - 2017], t = $('tiles'); t.replaceChildren();
  const tile = (v, l) => { const d = el('div'); d.append(el('b', {}, v), el('span', {}, l)); t.append(d); };
  tile(w ? whole(w.rain) + ' mm' : 'missing', 'Rain'); tile(w ? whole(w.runoff) + ' mm' : 'missing', w && w.rain ? `Runoff, ${(100 * w.runoff / w.rain).toFixed(0)}% of rain` : 'Runoff'); tile(w ? whole(w.et) + ' mm' : 'missing', 'Evapotranspiration');
  tile(w ? signed(w.change) + ' mm' : 'missing', 'Change in storage'); tile(c.intensity < 0 ? 'none' : (c.intensity / 10000).toFixed(2), 'Crops per year on sown land'); tile(String(bad(s, state.year)), 'Weeks of moderate or severe drought');
  const gap = s.water[state.on].lost; if (gap) $('sub').textContent += `. Up to ${(gap / 1e10).toFixed(2)} km² without a land cover is left out of the runoff`;
  storage(s); fortnights(s); crops(s); drought(s);
}
function choose(change) {
  const y = state.year; Object.assign(state, change);
  $('year').value = state.year; $('yearText').textContent = span(state.year); if (state.uid) $('pick').value = state.uid;
  if (state.year !== y) paintCover();
  paintMap(); panel();
}
$('year').oninput = e => choose({year: +e.target.value}); $('measure').onchange = e => choose({measure: e.target.value}); $('pick').onchange = e => choose({uid: e.target.value});
$('water').onchange = e => { const on = e.target.value === 'on'; choose({on}); if (finished && [...sheds.values()].some(s => !s.water[on])) { askWater(on); } };
function askWater(on) { $('status').textContent = 'Working out the water again…'; began = performance.now(); waiting = workers.length; send({type: 'water', on}); }
for (const [k, m] of Object.entries(MEASURES)) $('measure').append(el('option', {value: k}, m.label));
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { paintCover(); paintMap(); panel(); });
let finished = false, line1 = '', drawn = 0, waiting = workers.length, pixels = 0, began = performance.now(); const early = [];
const failed = e => { $('error').textContent = `The page stopped: ${e.message || 'the worker did not load'}`; };
const receive = ({data: d}) => {
  if (!index && d.type !== 'index' && d.type !== 'error') { early.push({data: d}); return; }
  if (d.type === 'error') { $('error').textContent = `The page stopped: ${d.message}`; $('status').textContent = ''; return; }
  if (d.type === 'index') {
    index = d.index; line1 = `${Math.round(d.size / 1024)} KB of proved code`;
    canvas.width = cover.width = Math.ceil(index.w / STEP); canvas.height = cover.height = Math.ceil(index.h / STEP);
    canvas.style.aspectRatio = `${index.w * Math.cos(index.lat * Math.PI / 180)} / ${index.h}`;
    paths = new Map(index.windows.map(w => { const p = new Path2D(); for (const r of index.rings[w.uid]) { p.moveTo(r[0], r[1]); for (let i = 2; i < r.length; i += 2) p.lineTo(r[i], r[i + 1]); p.closePath(); } return [w.uid, p]; }));
    $('pick').append(...index.windows.map(w => w.uid).sort((a, b) => a.localeCompare(b, 'en', {numeric: true})).map(u => el('option', {value: u}, u)));
    choose({}); early.splice(0).forEach(receive);
  } else if (d.type === 'watershed') {
    const s = {...d.land, water: {[d.on]: d.water}, drought: d.drought, published: d.published, picture: d.picture}; sheds.set(d.uid, s); paintCover(s);
    $('status').textContent = `${line1}, working in your browser: ${sheds.size} of ${index.windows.length}`;
    if (!state.uid) choose({uid: d.uid}); else if (d.uid === state.uid) panel();
    if (performance.now() - drawn > 150) { paintMap(); drawn = performance.now(); }
  } else if (d.type === 'done') {
    pixels += d.pixels; if (--waiting) return;
    finished = true; $('status').textContent = `${line1} worked through ${Math.round(pixels / 1e6)} million pixels in your browser in ${((performance.now() - began) / 1000).toFixed(0)} s.`; paintMap(); panel();
    if (![...sheds.values()][0].water[state.on]) askWater(state.on);
  } else if (d.type === 'water') {
    for (const [u, w] of Object.entries(d.out)) sheds.get(u).water[d.on] = w;
    if (--waiting) return;
    $('status').textContent = `Water worked out again for ${sheds.size} watersheds in ${((performance.now() - began) / 1000).toFixed(1)} s.`; paintMap(); panel();
  }
};
// A browser may restore the controls of an earlier visit.
$('water').value = 'on'; $('measure').value = state.measure;
for (const w of workers) { w.onmessage = receive; w.onerror = failed; }
send({type: 'start', on: state.on});
