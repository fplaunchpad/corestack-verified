// Calls the proved code. The memory holds OCaml values: an int n is the 64-bit
// word 2n+1, a block is a header word followed by its fields. A trap means that
// the input was refused.
export async function load(source) {
  const bytes = source instanceof Response ? await source.arrayBuffer() : source;
  const x = (await WebAssembly.instantiate(bytes)).instance.exports;
  x.start();
  const view = () => new DataView(x.memory.buffer);
  const word = n => {
    if (typeof n === 'bigint') { if (BigInt.asIntN(63, n) !== n) throw new RangeError(`more than 63 bits: ${n}`); return n * 2n + 1n; }
    if (!Number.isSafeInteger(n)) throw new RangeError(`not a whole number: ${n}`);
    return BigInt(n) * 2n + 1n;
  };
  const room = n => {
    const p = x.room(n + 1) >>> 0;
    view().setBigUint64(p - 8, BigInt(n) << 10n, true);
    return p;
  };
  const number = w => {
    const n = w >> 1n, m = Number(n);
    return Number.isSafeInteger(m) ? m : n; // a BigInt if a JavaScript number cannot hold it
  };
  const to = {
    int: word,
    bool: b => b ? 3n : 1n,
    // An array of whole numbers. Small ones are written as two halves, which is faster.
    ints(a) {
      const p = room(a.length), m = new Int32Array(x.memory.buffer, p, 2 * a.length);
      for (let i = 0; i < a.length; i++) {
        const v = a[i];
        if (v >= -0x40000000 && v < 0x40000000 && Number.isInteger(v)) { m[2*i] = 2*v + 1; m[2*i+1] = v < 0 ? -1 : 0; }
        else { const w = word(v); m[2*i] = Number(BigInt.asIntN(32, w)); m[2*i+1] = Number(w >> 32n); }
      }
      return BigInt(p);
    },
  };
  // Bytes of a map, with 254 for a pixel outside, which becomes -1.
  to.pixels = b => {
    const p = room(b.length), m = new Int32Array(x.memory.buffer, p, 2 * b.length);
    for (let i = 0; i < b.length; i++) { const v = b[i]; if (v === 254) { m[2*i] = -1; m[2*i+1] = -1; } else { m[2*i] = 2*v + 1; m[2*i+1] = 0; } }
    return BigInt(p);
  };
  // An array of whole numbers. The word before it has the length.
  const numbers = p => {
    const n = Number(view().getBigUint64(p - 8, true) >> 10n), m = new Int32Array(x.memory.buffer, p, 2 * n), out = new Array(n);
    for (let i = 0; i < n; i++) {
      const low = m[2*i], high = m[2*i+1]; if (!(low & 1)) throw new TypeError('expected an int');
      out[i] = high === low >> 31 ? low >> 1 : number(BigInt(high) << 32n | BigInt(low >>> 0));
    }
    return out;
  };
  // What a result looks like: 'int', 'bool', 'ints', ['list', shape] or ['tuple', shape, ...].
  // A tuple can have more fields than its shape has.
  function from(shape, w) {
    if (shape === 'int') { if (!(w & 1n)) throw new TypeError('expected an int'); return number(w); }
    if (shape === 'bool') return w === 3n;
    if (shape === 'ints' && !(w & 1n)) return numbers(Number(BigInt.asUintN(32, w)));
    if (w & 1n && shape[0] !== 'list') throw new TypeError('expected a block');
    const field = (p, i) => view().getBigInt64(Number(BigInt.asUintN(32, p)) + 8*i, true);
    if (shape[0] === 'list') {
      const out = [];
      while (!(w & 1n)) { out.push(from(shape[1], field(w, 0))); w = field(w, 1); }
      return out;
    }
    return shape.slice(1).map((s, i) => from(s, field(w, i)));
  }
  const words = shape => shape[0] === 'unboxed' ? shape.length - 1 : 1;
  // args is a list of [kind, value]. The memory is emptied afterwards.
  function call(name, args, shape) {
    const mark = x.mark();
    try {
      const n = words(shape), out = n > 1 ? room(n) : 0;
      const given = args.map(([kind, v]) => to[kind](v));
      if (n === 1) return from(shape, x[name](...given));
      x[name](out, ...given);
      return shape.slice(1).map((s, i) => from(s, view().getBigInt64(out + 8*i, true)));
    } catch (e) {
      if (e instanceof WebAssembly.RuntimeError) throw new Error(`${name} refused its input`, {cause: e});
      if (e instanceof RangeError && /stack/.test(e.message)) throw new Error(`${name} needs more stack than the browser gives: the series is too long`, {cause: e});
      throw e;
    } finally { x.release(mark); }
  }
  return {call, size: bytes.byteLength};
}
