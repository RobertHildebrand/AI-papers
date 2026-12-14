from run import cases
from solver import transport, totals
from generator import generate
from time import perf_counter
import csv

with open("eq_ref.csv", "w") as f:
    writer = csv.writer(f)
    for name, groups, B, _ in cases("eq", ""):
        family, seed = name.split("-")
        _, start = generate(family, len(groups), int(seed))
        y, ok, _ = transport(groups, start, perf_counter() + 60)
        assert ok and totals(groups, y)[0] == B
        writer.writerow([name, totals(groups, y)[1]])
