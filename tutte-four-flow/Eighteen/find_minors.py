"""Optional witness generator. Only audit_split.py is needed for verification."""

from audit_split import *
from functools import lru_cache


@lru_cache(maxsize=200000)
def witness(G):
    if len(G) < 15:
        return None
    d = adj(G)
    v = next((i for i in d if len(d[i]) > 3), None)
    if v is not None:
        choices = combinations([e for e in G if v in e], len(d[v]) - 3)
    elif len(G) == 15:
        if all(
            len(d[i] & d[j]) == (0 if j in d[i] else 1) for i, j in combinations(d, 2)
        ) and iso(G, E):
            return []
        return None
    else:
        choices = [(e,) for e in G]
    for step in choices:
        path = witness(simplify(set(G) - set(step)))
        if path is not None:
            return [step] + path
    return None


out = {}
for name, g in instances():
    w = witness(simplify(g))
    assert w is not None, name
    out[name] = w
    if len(out) % 100 == 0:
        print(len(out), flush=True)
json.dump(out, open("minors.json", "w"))
replay()
