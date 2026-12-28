"""put(FOLDER): the fixes, each tested with the attacks of attacks.py and with the unchanged program.
1 contract: a value of each type of a question exists for all numbers, so a condition inside a type fails.
2 marks.py: what stands in "open struct ... end" and "include struct ... end" runs at the start like the rest of the file.
3 runner_test.py: large height maps whose T differs from pixel to pixel, compared with whole numbers in Python; and an answer of 137 MB in several lines."""
FREE = '''(* Each type of a question holds every number: a condition inside a type would make "every question" mean fewer. *)
let (free_letters @ total) (l : Bigint.t list) : {r : Letters_spec.letters | r === l} = l
let (free_text @ total) (l : Letters_spec.letters) : {r : Letters_spec.words | r === Letters_spec.Text l} = Letters_spec.Text l
let (free_fraction @ total) (n : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) : {r : Fraction_spec.fraction | r.Fraction_spec.n = n && r.Fraction_spec.d = d} = { Fraction_spec.n = n; d }
let (free_point @ total) (x : Bigint.t) (y : Bigint.t) : {r : Region_spec.point | r.Region_spec.x = x && r.Region_spec.y = y} = { Region_spec.x = x; y }
let (free_path @ total) (l : Region_spec.point list) : {r : Region_spec.path | r === l} = l
let (free_part @ total) (l : Region_spec.path list) : {r : Region_spec.part | r === l} = l
let (free_region @ total) (l : Region_spec.part list) : {r : Region_spec.region | r === l} = l
let (free_edge @ total) (a : Region_spec.point) (b : Region_spec.point) : {r : Region_spec.edge | r.Region_spec.a === a && r.Region_spec.b === b} = { Region_spec.a = a; b }
let (free_outline @ total) (value : Bigint.t) (parts : Region_spec.region) : {r : Raster_spec.outline | r.Raster_spec.value = value && r.Raster_spec.parts === parts} = { Raster_spec.value = value; parts }
let (free_map @ total) (side : Bigint.t) (ends : Raster_spec.ends) (take : Raster_spec.take) (l : Raster_spec.outline list) :
    {r : Raster_spec.map | r.Raster_spec.pixel_side = side && r.Raster_spec.ends === ends && r.Raster_spec.take === take && r.Raster_spec.outlines === l} = { Raster_spec.pixel_side = side; ends; take; outlines = l }
let (free_stream @ total) (order : Bigint.t) (paths : Region_spec.path list) : {r : Stream_spec.stream | r.Stream_spec.order = order && r.Stream_spec.paths === paths} = { Stream_spec.order = order; paths }
let (free_ground @ total) (kx : Bigint.t) (ky : Bigint.t) (area : Bigint.t) (times : Bigint.t) :
    {r : Stream_spec.ground | r.Stream_spec.kx = kx && r.Stream_spec.ky = ky && r.Stream_spec.area = area && r.Stream_spec.times = times} = { Stream_spec.kx = kx; ky; area; times }
let (free_aquifer @ total) (p : Letters_spec.words) (m : Letters_spec.words) (a : Letters_spec.words) (factor : Bigint.t) :
    {r : Rock_spec.aquifer | r.Rock_spec.principal === p && r.Rock_spec.major === m && r.Rock_spec.age === a && r.Rock_spec.factor = factor} = { Rock_spec.principal = p; major = m; age = a; factor }
let (free_rock @ total) (how : Rock_spec.how) (skip : bool) (once : bool) (g : Letters_spec.words) (n : Letters_spec.words) (a : Letters_spec.words) (l : Rock_spec.aquifer list) (may : Bigint.t list) :
    {r : Question_spec.asked_rock | r.Question_spec.how_ === how && r.Question_spec.skip_ = skip && r.Question_spec.once_ = once && r.Question_spec.group === g && r.Question_spec.name === n && r.Question_spec.age_ === a && r.Question_spec.list === l && r.Question_spec.may === may} =
  { Question_spec.how_ = how; skip_ = skip; once_ = once; group = g; name = n; age_ = a; list = l; may }
let (free_lengths @ total) (g : Stream_spec.ground) (r : Region_spec.region) (s : Stream_spec.stream list) : {q : Question_spec.question | q === Question_spec.Lengths (g, r, s)} = Question_spec.Lengths (g, r, s)
let (free_question @ total) (m : Raster_spec.map) : {q : Question_spec.question | q === Question_spec.Map m} = Question_spec.Map m
let (free_class @ total) (c : Question_spec.asked_rock) : {q : Question_spec.question | q === Question_spec.Class c} = Question_spec.Class c
let (free_yields @ total) (t : Yield_spec.take) (l : Letters_spec.words list) : {q : Question_spec.question | q === Question_spec.Yields (t, l)} = Question_spec.Yields (t, l)
'''
AT = '(* A line is a question exactly when it is what this question is written with. *)\n'
HILLS = '''    # Heights that differ: T of each pixel, by whole numbers. A place that a loop of run.ml takes for another one shows, at any distance.
    def hills(h, w):
        r = random.Random(h * w); a = [[r.randint(-100_000, 10 ** 6) for _ in range(w)] for _ in range(h)]; e = [r.randint(1_000, 10 ** 6) for _ in range(h)]; s = [r.randint(1_000, 10 ** 6) for _ in range(h)]
        i.write_bytes(m.heights_file(h, w, e, s, h, w, [v for row in a for v in row])); same(f'hills of {h} by {w} pixels', run('heights', i, o), OK); data = o.read_bytes(); wrong = 32 * h * w - len(data)
        def rise(before, own, after, size): return (10 * (after - before), 2 * size) if before is not None and after is not None else (10 * ((after if after is not None else own) - (before if before is not None else own)), size)
        for y in range(h):
            for x in range(w):
                p, q = rise(a[y][x - 1] if x else None, a[y][x], a[y][x + 1] if x + 1 < w else None, e[y]); u, v = rise(a[y - 1][x] if y else None, a[y][x], a[y + 1][x] if y + 1 < h else None, s[y]); k = 32 * (y * w + x)
                wrong += int.from_bytes(data[k:k + 16], 'little') * (q * v) ** 2 != (p * p * v * v + u * u * q * q) * int.from_bytes(data[k + 16:k + 32], 'little')
        same(f'hills of {h} by {w} pixels, wrong', wrong, 0)
    for size in ((2, 5), (71, 73), (300, 257), (1000, 1100)): hills(*size)
    # An answer of 137 MB in 8 lines.
    box = say(m.raster(1, 0, 0, [(-10 ** 15, [[[(0, 0), (1000, 0), (1000, 1000), (0, 1000)]]])])).encode() + b'\\n'; gives('8 maps of 1,000,000 pixels', box * 8, (b'0 1000 1000' + b' -1000000000000000' * 10 ** 6 + b'\\n') * 8)
'''
def one(p, a, b):
    s = p.read_text(); assert s.count(a) == 1, (p, a[:60], s.count(a)); p.write_text(s.replace(a, b))
def put(d):
    r = d / 'native/recharge'
    one(r / 'build.sh', AT, FREE + AT)
    one(r / 'marks.py', "return o is None or o.kind.startswith('Pstr_module') and self.runs(o)", "return o is None or o.kind.startswith(('Pstr_module', 'Pstr_recmodule', 'Pstr_open', 'Pstr_include')) and self.runs(o)")
    one(r / 'runner_test.py', "    # {1 Many sizes}", HILLS + "    # {1 Many sizes}")
