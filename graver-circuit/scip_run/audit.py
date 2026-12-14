import pandas as pd
import glob, json


def summarize(prefix, ref, expected):
    d = pd.concat([pd.read_csv(f) for f in sorted(glob.glob(prefix + "[0-9].csv"))])
    truth = pd.read_csv(ref, header=None, names=["name", "truth"])
    assert truth.name.is_unique
    assert len(d) == expected and not d.duplicated(["name", "method"]).any()
    d = d.merge(truth, on="name", validate="m:1")
    assert len(d) == expected
    assert (d.value.dropna() >= 0).all()
    assert not (d.value > d.truth).any()
    d["proven"] = d.status.eq("optimal")
    d["hit"] = d.value.eq(d.truth)
    assert not (d.proven & ~d.hit).any()
    d["active"] = d.calls.gt(0)
    d["improved"] = d.accepted.gt(0)
    d["first"] = d.log.apply(
        lambda row: json.loads(row)[0][1] if json.loads(row) else None
    )
    d["directhit"] = d.apply(
        lambda r: any(t[3] and t[2] == r.truth for t in json.loads(r.log)), axis=1
    )
    base = d[d.method == "default"].set_index("name").value
    d["win"] = d.value.fillna(-1) > d.name.map(base).fillna(-1)
    d["loss"] = d.value.fillna(-1) < d.name.map(base).fillna(-1)
    print(prefix)
    print(
        d.groupby("method")
        .agg(
            feasible=("value", "count"),
            hit=("hit", "sum"),
            proved=("proven", "sum"),
            called=("active", "sum"),
            improved=("improved", "sum"),
            directhit=("directhit", "sum"),
            wins=("win", "sum"),
            losses=("loss", "sum"),
            seconds=("elapsed", "median"),
            cost=("overhead", "mean"),
        )
        .to_string()
    )
    d.to_csv(prefix + "_detail.csv", index=False)
    return d


if __name__ == "__main__":
    e = summarize("eq", "eq_ref.csv", 168)
    k = summarize("kp", "public_ref.csv", 156)
    summarize("presolve", "public_ref.csv", 26)
    a = pd.read_csv("ablation.csv").merge(
        pd.read_csv("eq_ref.csv", header=None, names=["name", "truth"]), on="name"
    )
    assert len(a) == 21
    b = a.dropna()
    assert (b.pairs >= b.initial).all() and (b.circuit >= b.initial).all()
    assert (b.pairs <= b.truth).all() and (b.circuit <= b.truth).all()
    print(
        "paired",
        len(b),
        "wins",
        sum(b.circuit > b.pairs),
        "losses",
        sum(b.circuit < b.pairs),
    )
    summarize("repeat", "eq_ref.csv", 42)
