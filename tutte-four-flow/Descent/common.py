from verify18 import *
from ctypes import CDLL

if not __debug__:
    raise RuntimeError("Enable assertions")
lib = CDLL("./filter.so")


def audit(name, seq):
    C = Counter()
    for G in seq:
        data = bytes(x for t in G for x in t)
        assert max(data) < 64 and len(G) < 60
        r = lib.check(data, len(data))
        if r == 0:
            assert not girth(G)
        else:
            assert girth(G) and sum(len(N) % 2 for N in adj(G).values()) == 20
            assert lib.alternate(data, len(G), -1) == (r == 1)
            if r < 0:
                assert 0 <= -r - 1 < len(G) and not lib.alternate(data, len(G), -r - 1)
                r = 2
            assert r in (1, 2), (name, G)
        C[r] += 1
    print(name, C, flush=True)
