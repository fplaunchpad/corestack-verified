# Marks and limits that the rule does not have, planted after everything had been read.
R="run.ml"; B="planted"
CH=[
("m1",B,"run.ml: 100,001 pixels of potential, the first is missing",[(R,"go 0 (Potential.origin s j); b","go 0 (Potential.origin s j); if j.Potential.n = 100_001 then Bytes.set b 0 '\\000'; b")]),
("m2",B,"run.ml: 1,000,000 classes, the last is missing",[(R,"go 0 (Clart.origin s j); b","go 0 (Clart.origin s j); if j.Clart.count_ = 1_000_000 then Bytes.set b 999_999 '\\255'; b")]),
("m3",B,"run.ml: 100,001 places of T, the first is missing",[(R,"go 0 (Heights.origin s z); b","go 0 (Heights.origin s z); if z.Heights.n = 100_001 then Bytes.fill b 0 32 '\\000'; b")]),
("m4",B,"run.ml: an answer of more than 50,000,000 bytes is cut",[(R,"go (Program.first s); b","go (Program.first s); if Buffer.length b > 50_000_000 then Buffer.truncate b 50_000_000; b")]),
("m5",B,"alike: a value of -9999 is missing",[("raster_spec.ml","then o.value else before","then (if o.value = -9_999Z then missing () else o.value) else before"),("raster_plain.ml","is_for t g r c o then v = o.value else","is_for t g r c o then v = (if o.value = -9_999Z then -1_000_000_000_000_000_000Z else o.value) else")]),
]
