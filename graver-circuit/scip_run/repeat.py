from run import cases, solve
import csv

with open("repeat0.csv", "w") as f:
    writer = csv.DictWriter(
        f,
        fieldnames="name method value status elapsed nodes calls accepted gain overhead log dual".split(),
    )
    writer.writeheader()
    for i, (name, groups, B, eq) in enumerate(cases("eq", "")):
        for method in (["circuit", "default"] if i % 2 else ["default", "circuit"]):
            writer.writerow(dict(name=name, **solve(groups, B, eq, method, 2.0)))
            f.flush()
