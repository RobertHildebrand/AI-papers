from run import *

if __name__ == "__main__":
    root = sys.argv[1]
    with open("presolve0.csv", "w") as f:
        writer = csv.DictWriter(
            f,
            fieldnames="name method value status elapsed nodes calls accepted gain overhead log dual".split(),
        )
        writer.writeheader()
        for idx, (name, groups, B, equality) in enumerate(cases("kp", root)):
            if idx % 2:
                continue
            for method in (
                ["default", "core"] if idx % 4 == 0 else ["core", "default"]
            ):
                writer.writerow(
                    dict(name=name, **solve(groups, B, False, method, 1.0, True))
                )
                f.flush()
