from load import *
import time, ctypes as ct, json, sys

lib = ct.CDLL("./capture.so")


def ptr(a):
    return ct.c_void_p(a.ctypes.data)


def run(w, a, k, mode, T):
    n, m = a.shape
    z = np.zeros(k, np.int32)
    s = np.zeros(6)
    assert a.flags.c_contiguous and w.flags.c_contiguous and np.isfinite(a).all()
    t = time.perf_counter()
    done = lib.solve(n, m, k, ptr(w), ptr(a), mode, ct.c_double(T), ptr(z), ptr(s))
    tm = time.perf_counter() - t
    assert len(set(z)) == k and abs(obj(w, a, z) - s[0]) < 1e-6
    return dict(
        **(dict(caps=int(s[4]), single=int(s[5])) if mode == 3 else {}),
        val=s[0],
        nodes=int(s[1]),
        greedy=s[2],
        root=s[3],
        done=done,
        tm=tm,
        z=z.tolist(),
    )


if __name__ == "__main__":
    fam, mode, T, part, total = sys.argv[1:]
    key = None
    for p, u, b, k, z, v, t in sorted(rows(fam)):
        if (p, u, b) != key:
            key = p, u, b
            if (
                key
                not in sorted(set(r[:3] for r in rows(fam)))[int(part) :: int(total)]
            ):
                a = None
                continue
            start = time.perf_counter()
            w, a = data(*key)
            setup = time.perf_counter() - start
        if a is None:
            continue
        r = run(w, a, k, int(mode), float(T))
        ref = obj(w, a, z)
        assert abs(ref - v) < 1e-5
        print(
            json.dumps(
                dict(fam=fam, p=p, u=u, b=b, k=k, ref=ref, ref_t=t, setup=setup, **r)
            ),
            flush=True,
        )
