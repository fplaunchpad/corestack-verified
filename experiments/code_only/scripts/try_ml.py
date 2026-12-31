import sys, pathlib; sys.path.insert(0, str(pathlib.Path(__file__).parent)); import ml
for f in sys.argv[1:]:
    t = pathlib.Path(f).read_text()
    try: its = ml.items(t)
    except Exception as e: print(f, 'ITEMS', repr(e)[:200]); continue
    n = bad = 0
    for i in its:
        if i.kind == 'let':
            n += 1
            try: ml.tree(i.body)
            except Exception as e: bad += 1; print(' ', f.split('/')[-1], i.name, repr(e)[:230])
    print(f.split('/')[-1], n, 'lets', bad, 'bad')
