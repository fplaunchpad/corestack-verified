"""Examples by hand for native/image_places/month_et/examples.py, in its helpers: the ends of the limit of a split.   examples_more.py FOLDER_OF_EXAMPLES BUILD"""
import pathlib, sys, tempfile
sys.path.insert(0, sys.argv[1]); import examples as x
def more():
    x.asks.clear(); x.group = "the limit of a split"; E = 10 ** 18; tree = lambda limit: [(2, limit, 1, 2), 10, 20]
    x.h('10^18 is a limit, and each feature is at most that', x.ask(trees=[tree(E)]), 0, 10, 0, 1, 1)
    x.h('-10^18 is a limit, and the feature is above it', x.ask(trees=[tree(-E)]), 0, 20, 0, 1, 1)
    x.h('one above 10^18', x.ask(trees=[tree(E + 1)]), x.TREE)
    x.h('one below -10^18', x.ask(trees=[tree(-E - 1)]), x.TREE)
    x.h('one above, in the last of two trees and without a scene', x.ask((), trees=[[5], tree(E + 1)]), x.TREE)
    return list(x.asks)
if __name__ == '__main__':
    l = more()
    with tempfile.TemporaryDirectory() as t: got = x.answers(sys.argv[2], [q for _, _, q, _ in l], pathlib.Path(t))
    wrong = [(n, g, w) for (_, n, _, w), g in zip(l, got, strict=True) if g != x.text(w)] + [(n, 'model') for _, n, q, w in l if x.model.et(q) != w]; print(wrong or f'{len(l)} right'); sys.exit(bool(wrong))
