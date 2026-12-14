import pandas as pd
from pathlib import Path

families = ["three", "four", "large", "mixed", "multi", "ordinary", "wide"]


def stack(names):
    return pd.concat([pd.read_csv(n + ".csv") for n in names], ignore_index=True)


cold = stack([v for v in families if v != "multi"] + ["more_" + v for v in families])
warm = stack(["warm_" + v for v in families])
reference = cold[cold.optimal == 1].groupby(["family", "seed"]).value
assert reference.nunique().eq(1).all() and len(reference) == 21
cold = cold.join(reference.max().rename("ref"), on=["family", "seed"])
assert (
    warm.join(reference.max().rename("reference"), on=["family", "seed"]).reference
    == warm.ref
).all()
for label, d in [("random", cold), ("near", warm)]:
    assert not (d.value > d.ref).any()
    assert (d[d.optimal == 1].value == d[d.optimal == 1].ref).all()
    d["found"] = d.value == d.ref
    print(label)
    print(
        d.groupby("method").agg(
            runs=("seed", "size"),
            proven=("optimal", "sum"),
            found=("found", "sum"),
            median=("seconds", "median"),
            cuts=("cuts", "sum"),
        )
    )
scale = pd.read_csv("scale.csv")
assert len(scale) == 36
for _, d in scale.groupby(["n", "seed"]):
    proven = d[d.optimal == 1].value
    assert proven.nunique() == 1 and d.value.max() == proven.iloc[0]
print(
    scale.groupby(["n", "method"]).agg(
        proven=("optimal", "sum"), median=("seconds", "median")
    )
)
binary = pd.read_csv("binary.csv")
assert len(binary) == 18 and (binary["last"] >= binary.following).all()
subset = binary[binary.n == 1200].join(
    reference.max().rename("reference"), on=["family", "seed"]
)
assert (subset.value == subset.reference).all()
print(binary.groupby(["n", "family"]).seconds.median())
