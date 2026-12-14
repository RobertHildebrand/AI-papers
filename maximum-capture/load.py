import numpy as np, openpyxl, ast, functools
from scipy.special import logsumexp


@functools.lru_cache(1)
def raw(p):
    with open(p) as f:
        m, n, e = map(int, f.readline().split())
        z = np.fromstring(f.read(), sep=" ", count=(1 + n + e) * m).reshape(-1, m)
    assert len(z) == 1 + n + e
    return z[0], z[1 : e + 1], z[e + 1 :]


def data(p, alpha, beta):
    q, b, a = raw(p)
    return q, np.exp(beta * a - logsumexp(alpha * beta * b, axis=0))


def obj(q, a, z):
    l = a[z].sum(0)
    return float(q @ (l / (1 + l)))


def rows(file):
    for row in list(
        openpyxl.load_workbook(
            file + ".xlsx", read_only=True, data_only=True
        ).active.values
    )[1:]:
        p, id, m, n, beta, alpha, k, x, v, t, it, ok = row
        yield (
            "LF/" + p,
            alpha,
            beta,
            k,
            np.flatnonzero(ast.literal_eval(x)).tolist(),
            v,
            t,
        )


if __name__ == "__main__":
    for f in ["NYC", "HM14"]:
        for p, alpha, beta, k, z, v, t in list(rows(f))[::81]:
            q, a = data(p, alpha, beta)
            print(p, alpha, beta, k, v, obj(q, a, z), a.min(), a.max())
