from run import *
from plugin import Exchange, circuit_exchange

# Collect both counterfactual moves on the first natural incumbent before
# the plugin submits any candidate. SCIP continues with the circuit variant.
records = []
standard = Exchange.heurexec


def paired(self, heurtiming, nodeinfeasible):
    if not nodeinfeasible and self.calls == 0:
        m = self.model
        best = m.getBestSol()
        if best is not None:
            x = [
                (
                    int(m.getSolVal(best, v[0]) > 0.5)
                    if len(v) == 1
                    else max(range(len(v)), key=lambda j: m.getSolVal(best, v[j]))
                )
                for v in self.variables
            ]
            b, p = totals(self.groups, x)
            assert b == self.B
            row = [name, p]
            for pairs_only in (True, False):
                y = circuit_exchange(self.groups, x, pairs_only)
                b, q = totals(self.groups, y)
                assert b == self.B and q >= p
                row.append(q)
            records.append(row)
    return standard(self, heurtiming, nodeinfeasible)


Exchange.heurexec = paired
if __name__ == "__main__":
    with open("ablation.csv", "w") as f:
        writer = csv.writer(f)
        writer.writerow(["name", "initial", "pairs", "circuit"])
        for name, groups, B, equality in cases("eq", ""):
            records.clear()
            solve(groups, B, equality, "circuit", 1.0)
            writer.writerow(records[0] if records else [name, None, None, None])
            f.flush()
