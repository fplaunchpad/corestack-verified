#!/usr/bin/env python3
"""Draws five folders from the list in finished.csv with the seed of the rules. Prints the list and the draw, in the order drawn."""
import csv, pathlib, random
SEED = 20261229; HERE = pathlib.Path(__file__).resolve().parent
def drawn():
    "The generator after the draw, and the five folders. picks.py goes on with the same generator."
    folders = sorted(r['folder'] for r in csv.DictReader(open(HERE / 'finished.csv')) if r['in_list'] == 'yes'); g = random.Random(SEED)
    return g, g.sample(folders, 5), folders
if __name__ == '__main__':
    g, five, folders = drawn(); print(len(folders), 'finished folders:', ' '.join(folders)); print('seed', SEED); print('drawn, in this order:', ' '.join(five))
